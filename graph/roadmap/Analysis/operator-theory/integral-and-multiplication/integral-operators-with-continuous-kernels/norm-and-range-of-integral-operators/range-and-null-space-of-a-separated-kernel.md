# Range and null space for a sum of independent separated kernels

Let $a_1,\ldots,a_m$ and $b_1,\ldots,b_m$ be two linearly independent families in $C([0,1],\mathbb R)$, and set $k(x,y)=\sum_{j=1}^m a_j(x)b_j(y)$. For the operator $(Kf)(x)=\int_0^1 k(x,y)f(y)\,dy$, the range consists of all linear combinations of $a_1,\ldots,a_m$. Its null space $\ker K=\{f:Kf=0\}$ consists exactly of the functions $f\in C([0,1],\mathbb R)$ satisfying

$$
 \int_0^1 b_j(y)f(y)\,dy=0\qquad(1\le j\le m).
$$

Both subspaces are closed for the supremum norm.

## Depends on

- [Continuous kernels on the unit square](../kernel-type.md)
- [Continuous functions on the unit interval](../kernel-space.md)
- [Integral operator with a continuous kernel](../kernel-operator.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Range of a linear map as a subspace of its target](../../../../../Algebra/modules/range-linear-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

- [Independent continuous functions give independent integral functionals](independence-of-integral-functionals.md)
- [Prescribing the joint values of independent functionals](../../../../../LinearAlgebra/linear-maps-and-duality/dual-spaces-and-linear-functionals/evaluation-maps/linear-independent-iff-surjective-pi.md)
- [Evaluation formula for the integral operator](../kernel-operator-apply.md)
- [Interval integral of a finite sum](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/interval-integral-of-a-finite-sum.md)
- [Homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-smul.md)
- [Separable kernels give finite-rank integral operators](../finite-dimensional-range-kernel-operator.md)
- [Finite-dimensional subspaces are complete](../../../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [Completeness forces closedness](../../../../../Topology/uniform-spaces/complete-subsets-of-separated-uniform-spaces-are/completeness-forces-closedness.md)
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md)

## Expansion

Remaining results: the coefficient formula for $Kf$, the range and null-space characterizations, and closedness of both subspaces in the supremum norm.

## Sources

The result is derived here using the linked definitions and results. The following reference is retained for background only.

- John K. Hunter and Bruno Nachtergaele, *Applied Analysis*, World Scientific, 2001, §5.3, Example 5.27, printed p. 103 (not read; unverified).
