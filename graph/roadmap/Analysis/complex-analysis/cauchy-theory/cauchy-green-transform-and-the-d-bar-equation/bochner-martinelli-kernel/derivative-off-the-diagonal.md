# Exterior derivative of the weighted kernel away from its singularity

Fix $z\in\mathbb C^n$ and let $f$ be smooth on an open set in the integration variable. At every $\zeta\ne z$ in that set,

$$d_\zeta\bigl(f(\zeta)\omega(\zeta,z)\bigr)=\bar\partial f(\zeta)\wedge\omega(\zeta,z).$$

Here $\bar\partial f=\sum_j(\partial f/\partial\bar\zeta_j)\,d\bar\zeta_j$, and the equality is an equality of top-degree forms in $\zeta$.

## Depends on

- [The Bochner–Martinelli differential form](bochner-martinelli-form.md)
- [Exterior Derivative](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/exterior-derivative.md)
- [Bar Deriv Along](../../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Coordinate Wedge](../../../../../Geometry/differential-geometry/differentiable-manifolds/differential-forms-and-integration/differential-forms-up-to-a-smooth-boundary/coordinate-wedge.md): all the unbarred differentials already occur. In differentiating a coefficient only the barred coordinate omitted from that summand contributes.
- [Leibniz rule for Wirtinger derivatives](../../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md): apply the product rule to $f$ times each kernel coefficient; the sum of the differentiated kernel coefficients is $n/\|\zeta-z\|^{2n}-n\sum_k|\zeta_k-z_k|^2/\|\zeta-z\|^{2n+2}=0$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.1, proof of Theorem 5.1.1, p. 158 (wedge and coefficient calculation); Definition 4.4.1, p. 138.
