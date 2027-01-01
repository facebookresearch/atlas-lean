# Comparing the Faltings and Quillen metrics

For a compact connected Riemann surface $Y$ of genus $g \ge 1$ and an admissibly metrized
holomorphic line bundle $L$, the comparison concerns two norms on the same line
$\lambda(L) = \det H^0(Y,L) \otimes \det H^1(Y,L)^\vee$. With a Kähler metric chosen on $Y$,
the quantity to compute for $0 \ne v \in \lambda(L)$ is

$$
\log \|v\|_{\mathrm{Falt}} - \log \|v\|_Q,
$$

with the Hodge normalization for the Faltings norm and the Quillen norm convention of
[analytic torsion and Quillen metrics](../../../arakelov-geometry/arithmetic-intersection-theory/analytic-torsion-and-quillen-metrics.md).

## Expansion

Specify the metric on the tangent bundle and the range of line bundles for the comparison.
Separate the passage from the $L^2$ norm to the Quillen norm by Ray–Singer analytic torsion
from the comparison involving the Faltings invariant $\delta_{\mathrm{Fal}}(Y)$. Give the
precise constants, distinguishing a norm from its square and the determinant line from its
dual. Relate these conventions to the Quillen metric in arithmetic Riemann–Roch.

## Depends on

- [The Faltings metric on the determinant of cohomology](faltings-determinant-metric.md)
- [Analytic torsion and Quillen metrics](../../../arakelov-geometry/arithmetic-intersection-theory/analytic-torsion-and-quillen-metrics.md), for the Kähler metric, Laplacian and determinant norm conventions
- [Arithmetic Riemann–Roch theorem](../../../arakelov-geometry/arithmetic-intersection-theory/arithmetic-riemann-roch-theorem.md), for the Quillen form of the determinant formula being compared
- [Arakelov invariants of a curve](../../../algebraic-curves/arakelov-invariants-of-curves/arakelov-invariants-of-a-curve.md), for the complex invariant $\delta_{\mathrm{Fal}}(Y)$ rather than its average over embeddings

## Proof depends on

- [Analytic torsion and Quillen metrics](../../../arakelov-geometry/arithmetic-intersection-theory/analytic-torsion-and-quillen-metrics.md), for the Ray–Singer term

The remaining comparison inputs belong to the expansion above.

## Sources

- Gerd Faltings, *Calculus on arithmetic surfaces*, Annals of Mathematics (2) 119 (1984), no. 2,
  387–424, <https://doi.org/10.2307/2007043>, Theorem 1 (not read; unverified).
- Background for the comparison: Pierre Deligne, *Le déterminant de la cohomologie*, in
  *Current Trends in Arithmetical Algebraic Geometry*, Contemporary Mathematics 67, American
  Mathematical Society, 1987, <https://doi.org/10.1090/conm/067/902592>, pp. 93–177 (not read; unverified).
