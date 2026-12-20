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

- [Separable kernels give finite-rank integral operators](../finite-dimensional-range-kernel-operator.md): the declaration gives finite-dimensional range without independence; its proof expands $Kf=\sum_j a_j\int_0^1 b_j f$ and obtains containment in the output span.
- [Finite-dimensional subspaces are complete](../../../../../Topology/topological-modules/complete-of-finite-dimensional.md): the finite-dimensional range is complete and hence closed in the ambient normed space.
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): The preimage-of-zero argument is equivalent to the sequence argument in Theorem 5.25, p. 102, which uses continuity to pass to the limit of kernel vectors.

## Expansion

Supply the converse range inclusion for independent input factors and the use of independence of the output factors to characterize the null space in Example 5.27, p. 103, which states the descriptions without proof.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=14), §5.3, Example 5.27, printed p. 103 (independence of each family, range, null space and closedness).
