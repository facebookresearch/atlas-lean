# Two-patch equilibria and their stability

This page lists the nonzero nonnegative equilibria of the deterministic two-patch mating-preference model, with and without mating preference. It also asks which of these equilibria are stable.

**Model.** Individuals carry one of two types $\alpha \in \{A, a\}$ and live in two patches $i \in \{1,2\}$. The types are ecologically and demographically equivalent and differ only in mating preference. Let $z_{\alpha,i}$ be the rescaled density of type $\alpha$ in patch $i$, let $\bar\alpha$ be the other type, and let $\bar i$ be the other patch. The large-population limit is

$$
\frac{d z_{\alpha,i}}{dt} = z_{\alpha,i}\left[ b\,\frac{\beta z_{\alpha,i} + z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} - d - c\,(z_{\alpha,i} + z_{\bar\alpha,i}) - p\,\frac{z_{\bar\alpha,i}}{z_{\alpha,i} + z_{\bar\alpha,i}} \right] + p\,\frac{z_{A,\bar i}\, z_{a,\bar i}}{z_{A,\bar i} + z_{a,\bar i}},
$$

where $b > 0$ is the birth rate between unlike mates and $\beta \ge 1$ is the mating-preference factor (like mates are $\beta$ times more likely to produce viable offspring). Also, $0 \le d < b$ is the intrinsic death rate, $c > 0$ is the competition intensity, and $p \ge 0$ is the migration rate (an individual migrates at a rate proportional to the frequency of the other type in its patch). Coordinates are ordered $(z_{A,1}, z_{a,1}, z_{A,2}, z_{a,2})$. Set $\zeta = (\beta b - d)/c$. For $\beta > 1$, set

$$
\tilde\zeta = \frac{b^2(\beta^2-1)+2p(b-d)-2bd(\beta-1)}{4c\,(b(\beta-1)+p)}, \qquad \Delta = \zeta\left(\zeta - \frac{2p\,\tilde\zeta}{b(\beta-1)+p}\right) > 0.
$$

The four further mixed states are the points $\left(\frac{\zeta+\sqrt\Delta}{2}, \frac{\zeta-\sqrt\Delta}{2}, \tilde\zeta, \tilde\zeta\right)$, $\left(\frac{\zeta-\sqrt\Delta}{2}, \frac{\zeta+\sqrt\Delta}{2}, \tilde\zeta, \tilde\zeta\right)$, $\left(\tilde\zeta, \tilde\zeta, \frac{\zeta+\sqrt\Delta}{2}, \frac{\zeta-\sqrt\Delta}{2}\right)$ and $\left(\tilde\zeta, \tilde\zeta, \frac{\zeta-\sqrt\Delta}{2}, \frac{\zeta+\sqrt\Delta}{2}\right)$. The gene flow out of patch $i$ is the migration term $p\,z_{A,i} z_{a,i}/(z_{A,i}+z_{a,i})$. So there is no gene flow when each patch holds at most one type.

**Theorem.** (1) For $\beta \ge 1$ and $p \ge 0$, the points with a single type in a single patch, $(\zeta,0,0,0)$, $(0,\zeta,0,0)$, $(0,0,\zeta,0)$, $(0,0,0,\zeta)$, are equilibria. (2) For $\beta > 1$ and $p > 0$ the other nonzero nonnegative equilibria are: each type alone in its own patch, $(\zeta,0,0,\zeta)$ and $(0,\zeta,\zeta,0)$; one type in both patches, $(\zeta,0,\zeta,0)$ and $(0,\zeta,0,\zeta)$; the symmetric mixed state with all coordinates $(b(\beta+1) - 2d)/(4c)$; and the four further mixed states built from the constants $\tilde\zeta$ and $\Delta > 0$ above. The only stable equilibria are the four in which there is no gene flow: $(\zeta,0,0,\zeta)$, $(0,\zeta,\zeta,0)$, $(\zeta,0,\zeta,0)$, $(0,\zeta,0,\zeta)$. (3) For $\beta = 1$ (no preference) and $p > 0$ the remaining equilibria form two segments $\{(\zeta - x, x, x, \zeta - x)\}$ and $\{(\zeta - x, x, \zeta - x, x)\}$, $x \in [0,\zeta]$, of non-hyperbolic equilibria with a zero eigenvalue along the segment.

## Depends on

None.

## Proof depends on

None.

## Expansion

Mating preference acts like positive frequency dependence inside each patch: the per-capita birth rate $b(\beta z_\alpha + z_{\bar\alpha})/(z_\alpha + z_{\bar\alpha})$ is larger for the local majority type, so any $\beta > 1$, however small, drives the local minority type to extinction. Migration couples the patches but, because its rate is proportional to the frequency of the other type, it vanishes once each patch is monomorphic.

## Sources

- Camille Coron, Manon Costa, Hélène Leman and Charline Smadi, *A stochastic model for speciation by mating preferences*, J. Math. Biol. 76(6) (2018), 1421–1463. <https://doi.org/10.1007/s00285-017-1175-9> Theorem 1 (numbering of the preprint arXiv:1603.01027).
