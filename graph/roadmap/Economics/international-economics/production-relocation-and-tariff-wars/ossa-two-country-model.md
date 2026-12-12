# Ossa's two-country model of tariffs with production relocation

Two countries $j = 1, 2$ have $L_j > 0$ workers, each supplying one unit of labor. Preferences in country $j$ are

$$U_j = \Bigl[\sum_{i=1}^{2} \int_0^{n_i} m_{ij}(v)^{(\sigma-1)/\sigma} \, dv\Bigr]^{\mu\sigma/(\sigma-1)} Y_j^{1-\mu},$$

over differentiated manufacturing goods ($m_{ij}(v)$ is the consumption in $j$ of variety $v$ from country $i$, and $n_i$ the mass of varieties made in $i$) and a homogeneous nonmanufacturing good $Y_j$, with $\sigma > 1$ and $0 < \mu < 1$.

- **Technology.** A manufacturing firm needs $f + cq$ units of labor to produce $q$ units ($f, c > 0$), under monopolistic competition with free entry; the nonmanufacturing good is produced competitively with one unit of labor per unit, is freely traded, and is the numeraire.
- **Trade costs and tariffs.** For one unit of a manufacturing good from $i$ to arrive in $j \ne i$, $\theta\tau_{ij}$ units must be shipped, where $\theta > 1$ is a transport cost and $\tau_{ij} = 1 + t_{ij}$, with $t_{ij} \in [0, \bar t]$ the tariff imposed by country $j$ on imports from $i$ and $0 < \bar t < \infty$; tariffs raise no revenue.
- **Parameter restrictions.** $\theta \ge [L_j/(L_1 + L_2)]^{1/(1-\sigma)}$ for $j = 1, 2$, so that the manufacturing sector is active in both countries for all tariffs, and $\mu \le 1 - \theta^{1-\sigma}$, so that the nonmanufacturing sector is active in both countries for all tariffs; hence wages equal $1$ in both countries.
- **Equilibrium for given tariffs.** With break-even output $q = f(\sigma - 1)/c$ and ex-factory price $p = \sigma c/(\sigma - 1)$, the manufacturing price indices

    $$G_1 = [n_1 p^{1-\sigma} + n_2(p\theta\tau_{21})^{1-\sigma}]^{1/(1-\sigma)}$$

    and

    $$G_2 = [n_1(p\theta\tau_{12})^{1-\sigma} + n_2 p^{1-\sigma}]^{1/(1-\sigma)}$$

    and the masses $n_1, n_2$ satisfy the market-clearing conditions

    $$q = p^{-\sigma} G_1^{\sigma-1}\mu L_1 + p^{-\sigma}(\theta\tau_{12})^{1-\sigma} G_2^{\sigma-1}\mu L_2, \qquad q = p^{-\sigma}(\theta\tau_{21})^{1-\sigma} G_1^{\sigma-1}\mu L_1 + p^{-\sigma} G_2^{\sigma-1}\mu L_2.$$

- **Welfare.** Country $j$'s welfare is the indirect utility of its income $L_j$, $V_j = \mu^{\mu}(1-\mu)^{1-\mu} L_j G_j^{-\mu}$, so lower $G_j$ means higher welfare. A tariff pair $(t_{21}, t_{12})$ is *Pareto efficient* if no admissible pair raises one country's welfare without lowering the other's.

*Formalization note.* The declaration assumes these parameter restrictions and takes wages equal to $1$ in both countries as part of the model. It does not state that the restrictions keep the manufacturing and nonmanufacturing sectors active in both countries for all tariffs, since the firms' and consumers' optimization behind the equilibrium is not formalized.

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- R. Ossa, "A “new trade” theory of GATT/WTO negotiations", *Journal of Political Economy* 119(1):122–152, 2011, <https://doi.org/10.1086/659371>: Section II.A.1 (preferences (1), technologies (2)–(3), trade costs and tariffs), Section II.A.2 (numeraire, market clearing (4)–(5), break-even output, prices and price indices), the welfare expression stated after (8)–(9), and Appendix A.1 (the parameter restrictions). (Read in the published version.)
