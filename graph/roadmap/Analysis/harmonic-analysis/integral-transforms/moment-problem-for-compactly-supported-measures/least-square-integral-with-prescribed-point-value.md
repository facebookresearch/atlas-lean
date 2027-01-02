# Least square integral of a polynomial with prescribed value one

Let $\mu$ be a finite positive Borel measure with infinite support contained in $[a,b]$, where $a<b$. For $n\ge0$ let $v(t)=(1,t,\ldots,t^n)^{\mathsf T}$ and $H=\int v(t)v(t)^{\mathsf T}\,d\mu(t)$, with the integral taken entry by entry. For any $x\in\mathbb R$ put $M=1/(v(x)^{\mathsf T}H^{-1}v(x))$. Then

$$
\min_{\substack{q\in\mathbb R[X],\ \deg q\le n\\q(x)=1}}\int q(t)^2\,d\mu(t)=M.
$$

The unique minimizer $p(t)=M v(t)^{\mathsf T}H^{-1}v(x)$ satisfies $\int p(t)h(t)\,d\mu(t)=M h(x)$ for every real polynomial $h$ of degree at most $n$.

## Depends on

- [Positive mass in every neighbourhood](../../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md) characterizes points of the support.
- [Finite Hankel matrix](../../../../LinearAlgebra/special-matrices/hankel-matrices/hankel-fin.md) of size $n+1$.

## Proof depends on

- [Positive definite Hankel matrices of interval moments](positive-definite-hankel-matrices-of-interval-moments.md)
- A positive definite real matrix is invertible and [its inverse is positive definite](../../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md).
- Real polynomials are continuous and bounded on a compact interval, hence integrable there for a finite measure. Integration commutes with finite linear combinations.

## Expansion

Check the normalization in the source. Multiply the coefficient vector by the moment matrix to obtain the integral identity. Apply it to the difference between a competitor and the proposed minimizer.

## Sources

- B. Simon, *The Christoffel–Darboux kernel*, arXiv:0806.1528v1, for the variational and quadrature setting.
