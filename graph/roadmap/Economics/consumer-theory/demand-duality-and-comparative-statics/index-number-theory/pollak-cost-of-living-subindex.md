# Pollak subindex theorem

A partial cost-of-living index for a group of goods is free of the other prices and of the reference utility exactly when the expenditure function factors into a group price term times a remainder. The group is then homothetically separable and the subindex is a ratio of group price aggregates.

**Setting.** Partition the goods into a group $G$ and the rest $R$, writing $p=(p_G,p_R)\in\mathbb{R}^N_{++}$. Let $e(p,v)$ be the expenditure function of a continuous, nondecreasing, locally nonsatiated utility, on $\mathbb{R}^N_{++}\times U^\circ$ where $e>0$; $e$ is linearly homogeneous and nondecreasing in $p$. The partial index is

$$
P_G(p_G^0,p_G^1;p_R,v)=\frac{e(p_G^1,p_R,v)}{e(p_G^0,p_R,v)}.
$$

**Theorem (Pollak 1975).** $P_G$ is independent of $(p_R,v)$ for all arguments if and only if there are positive functions $a,b$ with

$$
e(p_G,p_R,v)=a(p_G)\,b(p_R,v).
$$

In that case $a$ is nondecreasing and homogeneous of some degree $k\in[0,1]$, $P_G=a(p_G^1)/a(p_G^0)$, and if $k>0$ the group is homothetically separable with linearly homogeneous group price aggregate $a^{1/k}$; if $k=0$ then $a$ is constant and $P_G\equiv 1$.

**Proof idea.** Fixing a reference $(p_G^*,p_R^*,v^*)$, independence gives $e(p_G,p_R,v)=e(p_G,p_R^*,v^*)\,e(p_G^*,p_R,v)/e(p_G^*,p_R^*,v^*)$. Linear homogeneity of $e$ separates into multiplicative scaling laws for $a$ and $b$, and monotonicity pins the degrees to $[0,1]$.

## Depends on

- [Economic price and quantity indexes](economic-price-quantity-index.md)
- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)
- [Weak separability](../../../producer-theory/production-duality-and-efficiency/separability-and-activity-analysis/weak-separability.md)

## Proof depends on

- [Expenditure is homogeneous of degree one in prices](../../expenditure-function/expenditure-smul.md)
- [Monotonicity of the expenditure function](../../expenditure-function/monotonicity-of-the-expenditure-function.md)

## Sources

- [Pollak (1975), Subindexes in the Cost of Living Index, International Economic Review 16, 135–150](https://doi.org/10.2307/2525889)
