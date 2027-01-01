# Uniform unit-cell mass and logarithmic tail coordinates for Schrödinger forms

Let $q$ be a real locally integrable function on $\mathbb R$ with

$$
M=\sup_{j\in\mathbb Z}\int_j^{j+1}|q(x)|\,dx < \infty.
$$

Fix $R>0$ and $\sigma\in\{-1,1\}$. Write $I_\sigma=\{x:\sigma x>R\}$.
Use complex $H^1$ functions, with the function and its weak derivative
in $L^2$ for Lebesgue measure. Use the locally absolutely continuous
representative for endpoint values. The Dirichlet condition on this
tail is $u(\sigma R)=0$.

On the subspace of $H^1(I_\sigma)$ satisfying this boundary condition,
the form

$$
h_\sigma[u]=\int_{I_\sigma}\bigl(|u'(x)|^2+q(x)|u(x)|^2\bigr)\,dx
$$

is continuous in the $H^1$ norm. For $u$ with compact support in the closed tail, write
$u(\sigma r)=\sqrt r\,v(\log r)$ for $r\geq R$. This gives a bijection
with compactly supported $H^1$ functions on $[\log R,\infty)$ with
$v(\log R)=0$, and

$$
h_\sigma[u]=\int_{\log R}^{\infty}
\left(|v'(t)|^2+\left(\tfrac14+e^{2t}q(\sigma e^t)\right)|v(t)|^2\right)\,dt.
$$

In particular, if $x^2q(x)\geq-1/4$ on $I_\sigma$, then $h_\sigma[u]\geq0$
for every $H^1$ function on that tail with zero trace, without a compact
support requirement.

## Depends on

- [Sobolev space on Euclidean space](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order one and exponent two on real and imaginary parts.
- [Finite and infinite endpoint limits of Sobolev derivatives](../../../function-spaces/sobolev-embedding-theorem/endpoint-traces-of-interval-sobolev-derivatives/finite-and-infinite-endpoint-limits-of-sobolev-derivatives.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Absolute continuity on coordinate lines](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/sobolev-functions-on-coordinate-lines/nikodym-characterization-on-coordinate-lines.md): in dimension one, applied to the real and imaginary parts.
- [Whole-line multiplier estimate from unit-interval masses](../../../operator-theory/compact-and-fredholm/resolvent-differences-for-line-potentials/whole-line-cell-mass-multiplier-bound.md): apply to the zero extension.
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Cauchy–Schwarz inequality](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

Track the boundary term in the transformed kinetic energy at both ends
of the support. Use continuity of the form to pass from compactly
supported tests to the Dirichlet form domain.

## Sources

The tail transformation and its consequence are derived here.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=267), AMS Graduate Studies in Mathematics 157 (2014), §9.7, Lemma 9.33, (9.121), pp. 250–251 (not read; unverified), for the unit-cell form bound.
