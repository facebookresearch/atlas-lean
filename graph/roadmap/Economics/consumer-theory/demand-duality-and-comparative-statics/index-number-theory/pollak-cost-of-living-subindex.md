# Pollak subindex theorem

A partial cost-of-living index for a group of goods is free of the other prices and of the reference utility exactly when the expenditure function factors into a group price term times a remainder. The subindex is then a ratio of group price aggregates, and for quasiconcave preferences utility depends on the group only through one linearly homogeneous quantity aggregate.

**Setting.** Partition the goods into a group $G$ and the rest $R$, writing $p=(p_G,p_R)\in\mathbb{R}^N_{++}$. Let $e(p,v)$ be the expenditure function of a continuous, nondecreasing, locally nonsatiated utility $u$, on $\mathbb{R}^N_{++}\times U^\circ$ where $e>0$; $e$ is linearly homogeneous and nondecreasing in $p$. The partial index is

$$
P_G(p_G^0,p_G^1;p_R,v)=\frac{e(p_G^1,p_R,v)}{e(p_G^0,p_R,v)}.
$$

**Theorem (Pollak 1975).** $P_G$ is independent of $(p_R,v)$ for all arguments if and only if there are positive functions $a,b$ with

$$
e(p_G,p_R,v)=a(p_G)\,b(p_R,v).
$$

In that case $a$ is nondecreasing and homogeneous of some degree $k\in[0,1]$, and $P_G=a(p_G^1)/a(p_G^0)$. If $k=0$ then $a$ is constant and $P_G\equiv 1$. If $k>0$, the prices of the group enter only through the linearly homogeneous group price aggregate $A=a^{1/k}$.

**Separability of the group.** Let $k>0$ and let $u$ also be quasiconcave. On the levels $v\in U^\circ$, utility then depends on the group bundle $x_G$ only through the linearly homogeneous aggregate

$$
h(x_G)=\inf_{p_G\gg0}\frac{p_G\cdot x_G}{A(p_G)},
$$

and is nondecreasing in it. In this sense the group is homothetically separable. Utility need not be strictly increasing in $h$ on the whole orthant, as [weak separability](../../../producer-theory/production-duality-and-efficiency/separability-and-activity-analysis/weak-separability.md) asks: for $u=\sqrt{(x_1+x_2)x_3}$ and the group of goods $1$ and $2$ one has $e=2v\sqrt{\min(p_1,p_2)\,p_3}$ and $k=\tfrac12$, but all group bundles tie at $x_3=0$.

**Proof idea.** Fixing a reference $(p_G^*,p_R^*,v^*)$, independence gives $e(p_G,p_R,v)=e(p_G,p_R^*,v^*)\,e(p_G^*,p_R,v)/e(p_G^*,p_R^*,v^*)$. Linear homogeneity of $e$ separates into multiplicative scaling laws for $a$ and $b$, and monotonicity pins the degrees to $[0,1]$. For a quasiconcave utility, $u(x)\ge v$ holds exactly when $p\cdot x\ge e(p,v)$ for all $p\gg0$. Grouping the prices $p_G$ with $A(p_G)=t$ turns this into $t\,h(x_G)+p_R\cdot x_R\ge t^k\,b(p_R,v)$ for all $t>0$ and $p_R\gg0$.

## Depends on

- [Economic price and quantity indexes](economic-price-quantity-index.md)
- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)
- [Weak separability](../../../producer-theory/production-duality-and-efficiency/separability-and-activity-analysis/weak-separability.md)

## Proof depends on

- [Expenditure is homogeneous of degree one in prices](../../expenditure-function/expenditure-smul.md)
- [Monotonicity of the expenditure function](../../expenditure-function/monotonicity-of-the-expenditure-function.md)

## Sources

- [Pollak (1975), Subindexes in the Cost of Living Index, International Economic Review 16, 135–150](https://doi.org/10.2307/2525889)
