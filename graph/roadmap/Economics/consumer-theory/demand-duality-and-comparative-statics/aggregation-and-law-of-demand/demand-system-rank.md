# Rank of a demand system

The rank of a demand system is the largest dimension of the space spanned by its Engel curves at fixed prices. When demand is written with $K$ income functions that do not depend on prices, market demand depends on the income distribution only through $K$ statistics, the same at all prices. The least such $K$ can be larger than the rank.

**Setting.** Fix $n\ge2$ goods, prices $p\in\mathbb{R}^n_{++}$, an open interval $M\subseteq(0,\infty)$ of incomes and a demand system $x:\mathbb{R}^n_{++}\times M\to\mathbb{R}^n$.

**Definition (rank).** The rank of $x$ is

$$
\operatorname{rank}(x)=\max_{p\in\mathbb{R}^n_{++}}\dim\operatorname{span}\{\,m\mapsto x_i(p,m)\ :\ i=1,\dots,n\,\},
$$

the span being taken in the real vector space of functions $M\to\mathbb{R}$. Equivalently, $\operatorname{rank}(x)\le r$ if and only if for each $p$ there are vectors $a_1(p),\dots,a_r(p)\in\mathbb{R}^n$ and functions $g_{1},\dots,g_{r}:M\to\mathbb{R}$, possibly depending on $p$, with $x(p,m)=\sum_{k=1}^{r}a_k(p)\,g_k(m)$.

**Definition (Gorman form).** The system has Gorman form with $K$ income functions if there are $\phi_1,\dots,\phi_K:M\to\mathbb{R}$, independent of prices, and functions $a_{ik}$ with

$$
p_i\,x_i(p,m)=\sum_{k=1}^{K}a_{ik}(p)\,\phi_k(m),\qquad i=1,\dots,n .
$$

For households with incomes $m^1,\dots,m^H\in M$ facing common prices, aggregate demand of a Gorman-form system is $\sum_h x_i(p,m^h)=p_i^{-1}\sum_k a_{ik}(p)\sum_h\phi_k(m^h)$, so it depends on incomes only through the $K$ statistics $\sum_h\phi_k(m^h)$. Under Walras' law $p\cdot x(p,m)=m$, rank one forces $x(p,m)=m\,b(p)$ with $p\cdot b(p)=1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Gorman (1981), Some Engel curves, in Essays in the Theory and Measurement of Consumer Behaviour, Cambridge University Press](https://doi.org/10.1017/cbo9780511984082.003)
- [Muellbauer (1975), Aggregation, income distribution and consumer demand, Review of Economic Studies 42](https://doi.org/10.2307/2296792)
