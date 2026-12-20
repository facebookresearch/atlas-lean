# Finite Cauchy data for a probability on an interval

Fix $a<b$, distinct $z_1,\ldots,z_n$ in the upper half-plane ($n\ge1$), and proposed values $w_1,\ldots,w_n\in\mathbb C$. We seek a positive Borel probability $\mu$ on $[a,b]$ with

$$
 w_j=\int_{[a,b]}\frac{d\mu(x)}{x-z_j}\quad (1\le j\le n).
$$

The following two real matrix tests are necessary and sufficient. Put $Q(x)=\prod_{j=1}^n (x-z_j)(x-\bar z_j)$. For a real polynomial $p$ of degree at most $2n$, let $c$ be the coefficient of $x^{2n}$ in $p$, put $d_j=p(z_j)/Q'(z_j)$ and

$$
 \ell(p)=c+2\operatorname{Re}\sum_{j=1}^n d_j w_j.
$$

Write $h_k=\ell(x^k)$ for $0\le k\le2n$. Form the Hankel matrix $H=(h_{i+j})_{i,j=0}^n$ and the localizing matrix

$$
 K=\big(-h_{i+j+2}+(a+b)h_{i+j+1}-ab h_{i+j}\big)_{i,j=0}^{n-1}.
$$

The data are feasible exactly when $H\succeq0$ and $K\succeq0$. Among **finitely supported** representing probabilities the minimum number of support points is then $\operatorname{rank}H$, and this minimum is attained. Among **all** representing probabilities, uniqueness holds exactly when at least one of $H,K$ is singular. When both are positive definite there are infinitely many representatives. The statements include masses at the endpoints of the interval.

## Depends on

- [Stieltjes transform of a probability measure](../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Finite Hankel matrix](../../../../LinearAlgebra/special-matrices/hankel-matrices/hankel-fin.md)

## Proof depends on

- [Partial fraction decomposition over $\mathbb{C}$](../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md)
- [Moments of a measure on the unit cube](../hausdorff-moment-problem/moment-of.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Positive elements are the squares of positive elements](../../../operator-algebras/banach-algebras-and-functional-calculus/powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md)
- [Spectral theorem for compact normal operators](../../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Adjoint preserves the operator norm](../../../operator-theory/bounded-operators/douglas-factorization-lemma/norm-adjoint.md)

## Expansion

A good expansion links:

- a page stating that for a monic real polynomial $Q$ of degree $2n$ with simple roots and a polynomial $p$ of degree at most $2n$, the partial fractions of $p/Q$ are unique, with constant term the coefficient of $x^{2n}$ in $p$ and coefficient $p(\zeta)/Q'(\zeta)$ at each root $\zeta$;
- a page stating that a linear map $T$ from a subspace $Y$ of a finite-dimensional real inner product space $X$ into $X$, with $\|T\|\le1$ and $\langle y,Ty'\rangle=\langle Ty,y'\rangle$ for $y,y'\in Y$, is the restriction of a self-adjoint operator on $X$ of norm at most $1$;
- a page on the truncated Hausdorff moment problem on $[a,b]$ for moments through order $2n$: feasibility exactly when $H\succeq0$ and $K\succeq0$, a representing measure with $\operatorname{rank}H$ atoms, and uniqueness exactly when $H$ or $K$ is singular.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=119), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.42)–(3.43), printed p. 107, for the Borel transform convention and its imaginary part. The main result is derived here.
