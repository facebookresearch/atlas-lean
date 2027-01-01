# Nonvanishing of a product with summable deviations from one

Let $I$ be any index set and $R$ a complete commutative normed ring with $\|1\|=1$ and $\|xy\|=\|x\|\,\|y\|$ for all $x,y\in R$. Let $f:I\to R$ satisfy $1+f(i)\ne 0$ for every $i\in I$. If the family $(\|f(i)\|)_{i\in I}$ is summable, then

$$
\prod_{i\in I}(1+f(i))\ne 0.
$$

The sum and product use finite subsets of $I$ directed by inclusion. The product denotes the limit of the finite products when it exists and $1$ otherwise, with empty product $1$.

## Sources

- Mathlib, [`tprod_one_add_ne_zero_of_summable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Summable.lean#L213-L219), with the [infinite product convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/Defs.lean#L143-L147).
