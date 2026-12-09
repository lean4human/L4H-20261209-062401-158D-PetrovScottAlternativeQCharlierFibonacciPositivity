# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Petrov and Scott’s Conjecture 6.3 on Fibonacci Positivity of the Alternative q-Charlier Specialization

## Original statement

    Show that there exist real parameters $\rho,q$ for which the displayed sequences are defined for every integer $k\ge 1$ and form a Fibonacci-positive specialization.
    $$
    x_k=\frac{q^{k-1}(1+\rho q^{k-2}+\rho q^{k-1}-\rho q^{2k-2})}
    {(1+\rho q^{2k-3})(1+\rho q^{2k-1})},\qquad
    y_k=\frac{\rho q^{3k-2}(1-q^k)(1+\rho q^{k-1})}
    {(1+\rho q^{2k})(1+\rho q^{2k-1})^2(1+\rho q^{2k-2})}.
    $$
    Fibonacci positivity means that the biserial clone Schur function satisfies $s_w(x\mid y)>0$ for every finite word $w$ over $\{1,2\}$, including the empty word.

## Source or original work

    Leonid Petrov and Jeanne Scott, Random Fibonacci words via clone Schur functions. Conjecture 6.3 appears on p. 31 of arXiv:2412.21126v2 (14 August 2025). The journal article appeared in Forum of Mathematics, Sigma 14 (2026), e15.

## Definitions and assumptions

    The formulas use integer powers of $q$. Take $q\ne 0$ and require both displayed denominators to be nonzero for every $k\ge 1$.
    
    Let $A_n(x\mid y)$ be the $n\times n$ tridiagonal determinant with diagonal $x_1,\ldots,x_n$, entries $y_i$ at $(i,i+1)$, and ones on the subdiagonal. Put $A_0=1$. Let $B_n(x\mid y)$ be the $(n+1)\times(n+1)$ tridiagonal determinant with first diagonal entry $y_1$, entry $x_1y_2$ at $(1,2)$ when $n\ge 1$, diagonal entries $x_{i+1}$ at $(i,i)$ for $2\le i\le n+1$, entries $y_{i+1}$ at $(i,i+1)$ for $2\le i\le n$, and ones on the subdiagonal.
    
    The shift $x+r$ denotes the sequence $(x_{k+r})_{k\ge1}$, and likewise for $y+r$. Write $|u|$ for the sum of the letters of $u$. For $n\ge 0$, the recursion is
    $$
    s_{1^n}(x\mid y)=A_n(x\mid y),\qquad
    s_{1^n2u}(x\mid y)=B_n(x+|u|\mid y+|u|)\,s_u(x\mid y).
    $$
