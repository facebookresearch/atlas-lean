# One neighbourhood for lifts of section products

Let $X$ be a connected compact complex manifold of positive dimension, $L$ a positive holomorphic line bundle with a smooth positive-curvature metric and $Y$ a nonempty closed reduced analytic subvariety. Suppose $s_1,\ldots,s_r$ are holomorphic sections of $L|_Y$ of sup norm at most one. For each $\eta>0$ there are an open neighbourhood $U$ of $Y$ and an integer $a\ge1$ such that for every multi-index $\alpha\in\mathbb N^r$ of degree $k=\sum_i\alpha_i\ge a$ there is a global holomorphic section $v_\alpha$ of $L^k$ with

$$v_\alpha|_Y=\prod_i s_i^{\alpha_i},\qquad \sup_U |v_\alpha|\le e^{\eta k}.$$

The neighbourhood does not depend on the multi-index. No bound outside $U$ is asserted.

## Depends on

- [Hermitian holomorphic line bundles in local frames](hermitian-lines.md)
- [Holomorphic section of a tensor product of line-bundle powers](section.md)
- [Pointwise norm in the tensor product metric](pointwise-norm.md)

## Proof depends on

- [Kodaira embedding theorem](../../hodge-theory/kahler-hodge-theory/kodaira-embedding-theorem.md), for projectivity and ampleness.
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md), item 2, for GAGA, Serre vanishing, global generation and finiteness.

## Expansion

Check the block convention against the source. Vanishing for the ideal of $Y$ twisted by $L^j$ gives surjectivity of restriction for all $j\ge a$. Lift the finitely many products of degrees $a$ through $2a-1$. Take a common neighbourhood using the strict slack $1<e^{\eta j}$. Group the factors into blocks of size $a$, appending any remainder to the last block.

## Sources

- Shouwu Zhang, *Positive Line Bundles on Arithmetic Varieties*, for the extension problem. This auxiliary statement uses the squared metric for curvature.
