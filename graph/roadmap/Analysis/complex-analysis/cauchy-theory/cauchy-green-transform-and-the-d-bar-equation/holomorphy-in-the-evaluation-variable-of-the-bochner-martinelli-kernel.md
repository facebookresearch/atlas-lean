# Holomorphy in the evaluation variable of the Bochner–Martinelli kernel

Fix the integration point $\zeta\in\mathbb C^n$, $n\geq1$. On $\mathbb C^n\setminus\{\zeta\}$, the Bochner–Martinelli kernel is holomorphic in the evaluation point $z$ when $n=1$, but not when $n\geq2$.

Holomorphy here concerns the coefficients in a fixed basis of differential forms in $\zeta$. Up to their common nonzero normalization, the coefficients in the Bochner–Martinelli form are

$$\frac{\overline{\zeta_k-z_k}}{\|\zeta-z\|^{2n}},\qquad 1\leq k\leq n.$$

In one dimension the coefficient reduces to $1/(\zeta-z)$. In higher dimensions the kernel does not, just by integration against arbitrary boundary data, guarantee a holomorphic function of $z$. This does not preclude its reproduction of holomorphic data.

## Depends on

- [Coordinate Wedge](../../../../Geometry/differential-geometry/differentiable-manifolds/orientations-of-manifolds/coordinate-wedge.md): each displayed coefficient multiplies a distinct coordinate wedge in the integration variable, omitting $d\bar\zeta_k$ from the alternating list of barred and unbarred differentials.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): test complex differentiability of the coefficients with the integration point fixed.

## Proof depends on

- [Complex conjugation is nowhere complex-differentiable](../cauchy-riemann-equations/not-differentiable-at-conj.md): in dimension at least two, take an offset in the first coordinate and vary the second coordinate. At zero transverse displacement the second coefficient has a nonzero conjugate-linear first derivative, just as conjugation does.
- [Iterated Deriv comp line](../../several-complex-variables/holomorphic-functions-of-several-variables-are-a/iterated-deriv-comp-line.md): holomorphy of the coefficient would imply complex differentiability of its restriction to this coordinate line.

## Related topics

- [Cauchy Green Kernel](cauchy-green-kernel.md): the planar reciprocal kernel uses a different normalization and is valid as a holomorphic function away from its pole; its assigned value at the pole is irrelevant here.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=159), v4.5 (December 9, 2026), §5.1, paragraph after the proof of Theorem 5.1.1, printed pp. 159–160; [definition of the kernel and statement of the formula, p. 157](https://www.jirka.org/scv/scv.pdf#page=157). The dependence on the evaluation variable is stated in prose; the coordinate check is independent.
- Pinned Mathlib: [derivative of inversion off zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L56-L65).
