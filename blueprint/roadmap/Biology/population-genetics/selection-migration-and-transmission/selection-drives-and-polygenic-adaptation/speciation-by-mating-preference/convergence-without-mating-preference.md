# Convergence without mating preference

This page asks where solutions of the deterministic two-patch mating-preference model go when there is no mating preference. It looks at solutions that start on a symmetric family of initial states, with one type in the majority in each patch.

**Model.** Individuals carry one of two types $\alpha \in \{A, a\}$ and live in two patches $i \in \{1,2\}$. The types are ecologically and demographically equivalent and differ only in mating preference. Let $z_{\alpha,i}$ be the rescaled density of type $\alpha$ in patch $i$, let $\bar\alpha$ be the other type, and let $\bar i$ be the other patch. The large-population limit is

$$
\frac{d z_{\alpha,i}}{dt} = z_{\alpha,i}\left[ b\,\frac{\beta z_{\alpha,i} + z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} - d - c\,(z_{\alpha,i} + z_{\bar\alpha,i}) - p\,\frac{z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} \right] + p\,\frac{z_{A,\bar i}\, z_{a,\bar i}}{z_{A,\bar i} + z_{a,\bar i}},
$$

where $b > 0$ is the birth rate between unlike mates and $\beta \ge 1$ is the mating-preference factor (like mates are $\beta$ times more likely to produce viable offspring). Also, $0 \le d < b$ is the intrinsic death rate, $c > 0$ is the competition intensity, and $p \ge 0$ is the migration rate (an individual migrates at a rate proportional to the frequency of the other type in its patch). Coordinates are ordered $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$. Set $\zeta = (\beta b - d)/c$. Let $w > 0$ and $x \in [0,w]$. The gene flow out of patch $i$ is the migration term $p\,z_{A,i} z_{a,i}/(z_{A,i}+z_{a,i})$. Reproductive isolation means that this term is zero in both patches.

**Proposition.** Let $\beta = 1$ (no preference). Then a solution started at $(w - x, x, x, w - x)$ converges to $(\zeta - \zeta x/w,\ \zeta x/w,\ \zeta x/w,\ \zeta - \zeta x/w)$, so the limit depends on the initial condition. When $p > 0$ and $0 < x < w$, both types are present in both patches in the limit, so the migration term stays positive and isolation does not occur.

## Depends on

- [Two-patch equilibria and their stability](two-patch-equilibria-and-their-stability.md)

## Proof depends on

None.

## Sources

- Camille Coron, Manon Costa, Hélène Leman and Charline Smadi, *A stochastic model for speciation by mating preferences*, J. Math. Biol. 76(6) (2018), 1421–1463. <https://doi.org/10.1007/s00285-017-1175-9> Proposition 1.1 (numbering of the preprint arXiv:1603.01027).
