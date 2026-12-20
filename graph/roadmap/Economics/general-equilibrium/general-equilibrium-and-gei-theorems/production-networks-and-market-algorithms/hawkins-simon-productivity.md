# Hawkins-Simon productivity condition

A nonnegative input-output matrix can meet every nonnegative final demand with nonnegative outputs exactly when all leading principal minors of the identity minus the matrix are positive; this is equivalent to productivity and to spectral radius below one.

**Setting.** Let $A=(a_{ij})\in\mathbb{R}^{n\times n}$, $n\ge 1$, with $a_{ij}\ge 0$, and let $B=I-A$. Inequalities between vectors are componentwise, with $x\gg 0$ meaning every entry is positive. For $k=1,\dots,n$, $\Delta_k$ is the determinant of the upper-left $k\times k$ submatrix of $B$.

**Theorem (Hawkins and Simon 1949).** The following are equivalent:

- $A$ is productive: $(I-A)x\gg 0$ for some $x\ge 0$;
- for every $d\ge 0$ there is $x\ge 0$ with $(I-A)x=d$;
- $I-A$ is invertible and $(I-A)^{-1}\ge 0$;
- $\Delta_k>0$ for every $k=1,\dots,n$;
- $\rho(A)<1$.

In that case $(I-A)^{-1}=\sum_{t\ge 0}A^t$ and the solution $x=(I-A)^{-1}d$ is unique.

**Proof sketch.** If $(I-A)x\gg 0$ with $x\ge 0$, then $x\gg 0$ and $Ax\le cx$ for some $c<1$, so $\rho(A)\le c<1$ by the Collatz-Wielandt bound. Then the Neumann series converges to a nonnegative inverse, giving solvability for every $d\ge 0$; taking $d\gg 0$ returns productivity. Positivity of leading minors is equivalent to $B$ being a nonsingular M-matrix, by induction on $n$ using Schur complements, which preserve the sign pattern of $B$.

## Depends on

- [Productive input-output matrix](productive-input-output-matrix.md)

## Proof depends on

None.

## Sources

- Hawkins, D. and Simon, H. A. (1949). [Note: some conditions of macroeconomic stability, *Econometrica* 17, 245-248](https://doi.org/10.2307/1905526).
