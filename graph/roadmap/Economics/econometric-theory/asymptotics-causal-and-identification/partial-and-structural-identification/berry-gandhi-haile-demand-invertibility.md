# Berry-Gandhi-Haile connected substitutes and invertibility of demand

Berry, Gandhi and Haile showed that a demand system is injective in its demand indices whenever goods are weak substitutes and strict substitution connects every inside good to the outside good, so observed market shares can be inverted without parametric assumptions.

**Setting.** Goods $j=0,1,\dots,J$ with $0$ the outside good; a demand system $\sigma(\delta)=(\sigma_0(\delta),\dots,\sigma_J(\delta))$ on a product set $\Delta\subseteq\mathbb{R}^J$ of indices $\delta=(\delta_1,\dots,\delta_J)$, other arguments held fixed, with $\sum_{j=0}^J\sigma_j=1$. Weak substitutes: $\sigma_j$ is weakly decreasing in $\delta_k$ for all $j\neq k$, $k\ge 1$. Connected strict substitution: for every $\delta$ and every nonempty $K\subseteq\{1,\dots,J\}$ there are $k\in K$ and $\ell\notin K$ (possibly $\ell=0$) with $\sigma_\ell$ strictly decreasing in $\delta_k$; equivalently the directed graph of strict substitution from each inside good reaches good $0$.

**Theorem (Berry, Gandhi and Haile 2013).** Under weak substitutes and connected strict substitution, the map $\delta\mapsto(\sigma_1(\delta),\dots,\sigma_J(\delta))$ is injective on $\Delta$. Hence for every share vector $s$ in its range there is a unique $\delta$ with

$$
\delta=\sigma^{-1}(s).
$$

No differentiability, functional form or single-index restriction on preferences is required.

## Expansion

- Swap $\delta$ and $\delta'$ if necessary so that $K=\{k:\delta'_k>\delta_k\}$ is nonempty, and let $\delta^*=\delta\vee\delta'$ coordinatewise.
- From $\delta$ to $\delta^*$ only indices in $K$ rise. Weak substitution and an outgoing strict substitution edge imply that the total share outside $K$ strictly falls.
- From $\delta'$ to $\delta^*$ only indices outside $K$ rise. Weak substitution implies the total share inside $K$ weakly falls, so the total share outside $K$ weakly rises. The two comparisons contradict equal shares at $\delta$ and $\delta'$.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Berry, A. Gandhi and P. Haile, Connected substitutes and invertibility of demand, Econometrica 81(5) (2013); original article, cited without a link.
- [S. Berry, A. Gandhi and P. Haile, Connected Substitutes and Invertibility of Demand, NBER working-paper version (2011)](https://doi.org/10.3386/w17193)
