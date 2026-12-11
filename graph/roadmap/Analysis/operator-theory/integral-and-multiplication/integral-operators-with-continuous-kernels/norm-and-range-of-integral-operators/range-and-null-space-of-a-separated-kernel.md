# Range and null space for a sum of independent separated kernels

Let $a_1,\ldots,a_m$ and $b_1,\ldots,b_m$ be two linearly independent families in $C([0,1],\mathbb R)$, and set $k(x,y)=\sum_{j=1}^m a_j(x)b_j(y)$. For the operator $(Kf)(x)=\int_0^1 k(x,y)f(y)\,dy$, the range consists of all linear combinations of $a_1,\ldots,a_m$. Its null space consists exactly of the functions $f\in C([0,1],\mathbb R)$ satisfying

$$
 \int_0^1 b_j(y)f(y)\,dy=0\qquad(1\le j\le m).
$$

Both subspaces are closed for the supremum norm.

## Depends on

- [Continuous functions on the unit interval](../kernel-space.md)
- [Integral operator with a continuous kernel](../kernel-operator.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Range of a linear map as a subspace of its target](../../../../../Algebra/modules/range-linear-map.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/oriented-interval-integral.md)
- [Closed set](../../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

- [Separable kernels give finite-rank integral operators](../finite-dimensional-range-kernel-operator.md): a separated expansion gives the inclusion into the span of the output factors.
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Expansion

Supply the converse range inclusion for independent input factors and the closedness argument in Example 5.27, p. 103, which states the descriptions without proof.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 5](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=14), §5.3, Example 5.27, printed p. 103 (independence of each family, range, null space and closedness).
