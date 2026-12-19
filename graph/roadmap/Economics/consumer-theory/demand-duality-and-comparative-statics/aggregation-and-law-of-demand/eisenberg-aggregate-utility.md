# Eisenberg aggregation of homothetic utilities

With concave utilities homogeneous of degree one and fixed income shares, aggregate demand maximizes one aggregate utility: the share-weighted geometric mean of individual utilities, maximized over all splits of the aggregate bundle.

**Setting.** Households $h=1,\dots,H$ have continuous, concave utilities $u^h:\mathbb{R}^n_+\to[0,\infty)$, homogeneous of degree one and positive somewhere. Income shares $\alpha_h>0$ with $\sum_h\alpha_h=1$ are fixed, so household $h$ has income $\alpha_hM$. Define

$$
U(X)=\max\Bigl\{\prod_{h=1}^{H}u^h(x^h)^{\alpha_h}:x^h\in\mathbb{R}^n_+,\ \sum_hx^h=X\Bigr\}.
$$

**Theorem (Eisenberg 1961).** $U$ is continuous, concave and homogeneous of degree one. For all $p\in\mathbb{R}^n_{++}$ and $M>0$, if each $x^h$ maximizes $u^h$ on $\{x:p\cdot x\le\alpha_hM\}$, then $\sum_hx^h$ maximizes $U$ on $\{X:p\cdot X\le M\}$. Equivalently, aggregate demand solves the problem of maximizing $\sum_h\alpha_h\log u^h(x^h)$ subject to $p\cdot\sum_hx^h\le M$.

## Depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Expansion

- Homogeneity and concavity of U follow from those of the u^h and of the weighted geometric mean.
- Write the individual problems and the aggregate problem as convex programs and compare their optimality conditions.
- Homogeneity of degree one makes each household spend its income share at prices proportional to the aggregate multipliers, which matches the first-order conditions of the log-weighted program.

## Sources

- [Eisenberg (1961), Aggregation of utility functions, Management Science 7](https://doi.org/10.1287/mnsc.7.4.337)
