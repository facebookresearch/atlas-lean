# Viner-Wong long-run cost envelope

Long-run total cost is the lower envelope of short-run total costs over fixed-plant sizes, touching each where that plant is optimal, and where both curves are differentiable there, short-run and long-run marginal costs agree. Tangency of average cost curves need not occur at short-run minima.

**Setting.** Let $K\subseteq\mathbb{R}$ be a set of plant sizes and $SC(y,k)$ the short-run total cost of output $y$ with plant $k\in K$, including the cost of $k$. Long-run cost is $LC(y)=\inf_{k\in K}SC(y,k)$ on an open output interval $I\subseteq(0,\infty)$, assumed attained at $k^*(y)$.

**Theorem (Viner 1932, with Wong's correction).**

1. $LC(y)\le SC(y,k)$ for all $y\in I$, $k\in K$, with equality at $k=k^*(y)$.
2. If $y_0\in I$, $k_0=k^*(y_0)$, and both $LC$ and $SC(\cdot,k_0)$ are differentiable at $y_0$, then

    $$
    LC'(y_0)=\frac{\partial SC}{\partial y}(y_0,k_0).
    $$

3. Under the conditions of item 2, differentiating $LC(y)/y$ and $SC(y,k_0)/y$ at $y_0$ shows that the short-run average cost curve for $k_0$ is tangent to long-run average cost at $y_0$; this point is a minimum of short-run average cost only if long-run average cost has zero slope there.

## Depends on

None.

## Proof depends on

- [Touching differentiable functions have equal derivatives](../../../consumer-theory/has-fderiv-at-eq-of-eventually-le-of-eq.md)

## Sources

- Viner (1932), Cost curves and supply curves, Zeitschrift fur Nationalokonomie 3(1), 23-46: [doi:10.1007/978-3-662-39842-5_1](https://doi.org/10.1007/978-3-662-39842-5_1)
