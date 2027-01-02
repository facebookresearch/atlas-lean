# Weak gradient of an inverse radial power

Let $B=\{x\in\mathbb R^n:\lVert x\rVert<1\}$ for $n\ge2$, and suppose $0<\alpha<n-1$. Set $u(x)=\lVert x\rVert^{-\alpha}$ for $x\ne0$, disregarding the value at the origin in integrals. The weak gradient on the entire ball is represented away from zero by

$$
G(x)=-\alpha\,\frac{x}{\lVert x\rVert^{\alpha+2}}.
$$

In particular, for each coordinate $j$ and every real smooth test function $\varphi$ compactly supported in $B$,

$$
\int_B u\,\partial_j\varphi\,dx=-\int_B G_j\,\varphi\,dx.
$$

## Depends on

- [Real $n$-space with the Euclidean norm](../rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Real power of a real number](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-powers/rpow.md)
- [Weak partial derivative on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-weak-partial-deriv-on.md)
- [Smooth test functions](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/smooth-test-space.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Fréchet derivative of the norm at a nonzero point](../../../hilbert-spaces/derivatives-of-the-norm/has-fderiv-at-norm.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Integration by parts for an inverse radial power on an annulus](integration-by-parts-for-an-inverse-radial-power-on-an-annulus.md)
- [Shrinking-sphere boundary estimate for an inverse radial power](shrinking-sphere-boundary-estimate-for-an-inverse-radial-power.md)
- [Radial integral of the classical gradient of an inverse power](radial-integral-of-the-classical-gradient-of-an-inverse-power.md)
- [Convergence of annular volume terms for an inverse radial power](convergence-of-annular-volume-terms-for-an-inverse-radial-power.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.2, Example 1.10, (1.11) and its limit, pp. 6–7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=9) (weak derivative across the origin for the stated range); [§1.1, Definition 1.2, p. 2](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=5) (weak partial derivative).
