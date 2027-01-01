# Finite versus infinite negative spectrum by Dirichlet tail splitting

Let $q:\mathbb R\to\mathbb R$ be locally integrable with uniformly
bounded absolute mass on unit intervals:

$$
\sup_{j\in\mathbb Z}\int_j^{j+1}|q(x)|\,dx < \infty.
$$

Let $H$ be the self-adjoint Schrödinger operator on complex
$L^2(\mathbb R,dx)$ associated with the form

$$
h[u]=\int_{\mathbb R}\bigl(|u'(x)|^2+q(x)|u(x)|^2\bigr)\,dx,
\qquad u\in H^1(\mathbb R).
$$

Assume that the bottom of the essential spectrum of $H$ is zero.
Here the essential spectrum is the spectrum with the isolated
eigenvalues of finite multiplicity removed. Count eigenvalues with
multiplicity.

- If $\displaystyle\liminf_{|x|\to\infty}x^2q(x)>-\tfrac14$, then $H$ has only finitely many negative eigenvalues.
- If $\displaystyle\limsup_{|x|\to\infty}x^2q(x) < -\tfrac14$, then $H$ has infinitely many negative eigenvalues.

Each limit condition concerns both ends of the line. Neither implication
decides the case $x^2q(x)\to-1/4$.

## Depends on

- [Sobolev space on Euclidean space](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): $H^1(\mathbb R)$ uses real and imaginary parts with first weak derivative in $L^2$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Spectrum and eigenvalues of a closed operator](../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Whole-line potential form from unit-interval masses](../../../operator-theory/compact-and-fredholm/resolvent-differences-for-line-potentials/whole-line-potential-form-from-unit-interval-masses.md)
- [Representation of a densely defined closed nonnegative form](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/closed-nonnegative-form-representation.md): apply after a scalar shift.

## Proof depends on

- [Uniform unit-cell mass and logarithmic tail coordinates for Schrödinger forms](uniform-unit-cell-mass-and-logarithmic-tail-coordinates-for-schrodinger-forms.md)
- [Whole-line multiplier estimate from unit-interval masses](../../../operator-theory/compact-and-fredholm/resolvent-differences-for-line-potentials/whole-line-cell-mass-multiplier-bound.md): control the bounded middle interval.
- [Finite and infinite endpoint limits of Sobolev derivatives](../../../function-spaces/sobolev-embedding-theorem/endpoint-traces-of-interval-sobolev-derivatives/finite-and-infinite-endpoint-limits-of-sobolev-derivatives.md)
- [Cauchy–Schwarz inequality](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Spectral form domain and quadratic form of a self-adjoint operator](../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectral-form-domain-of-a-self-adjoint-operator.md)
- [Trial-space bound for half-line spectral projections](../../../operator-theory/eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/trial-space-bound-for-half-line-spectral-projections.md)
- [The spectrum of a self-adjoint operator from its interval projections](../../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/the-spectrum-from-projections-of-open-intervals.md)

## Expansion

For the finite case, bound the number of trace conditions needed for
nonnegativity. For the infinite case, use disjoint trial functions on
long intervals in the logarithmic coordinate.

## Related topics

- [Comparison of zeros for ordered potentials](../../../asymptotic-analysis/oscillation-of-half-line-differential-equations/comparison-of-zeros-for-ordered-potentials.md)
- [Kneser’s oscillation criterion at infinity](../../../asymptotic-analysis/oscillation-of-half-line-differential-equations/kneser-criterion-for-oscillation-at-infinity.md)
- [Oscillation of the inverse-square model](../../../asymptotic-analysis/oscillation-of-half-line-differential-equations/oscillation-of-the-inverse-square-model.md)
- [Carathéodory solutions of linear systems with locally integrable inputs](../../linear-systems-and-fundamental-matrices/caratheodory-solutions-of-linear-systems-with-locally-integrable-inputs.md): the Euler comparison equation in logarithmic coordinates.
- [Zero count for a whole-line bound state](whole-line-eigenfunction-nodes-and-weyl-zeros/zero-count-for-a-whole-line-bound-state.md)
- [Spectral rank below the energy of a Weyl solution](whole-line-eigenfunction-nodes-and-weyl-zeros/spectral-rank-below-the-energy-of-a-weyl-solution.md)

## Sources

The two conclusions are derived here by a quadratic-form argument.

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=267), AMS Graduate Studies in Mathematics 157 (2014), §9.7, Corollary 9.43, (9.130)–(9.131), p. 255 (not read; unverified), for the inverse-square test. The zero-energy comparison approach provides context: Sturm's comparison theorem, Theorem 9.39, p. 253 (not read; unverified), the paragraph on oscillation at energy zero before Theorem 9.42, p. 254 (not read; unverified), and Kneser's criterion with its Euler comparison, Theorem 9.42, (9.128)–(9.129), pp. 254–255 (not read; unverified).
