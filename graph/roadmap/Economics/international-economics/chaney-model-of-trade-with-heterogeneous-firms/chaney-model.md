# Chaney's multi-country model of trade with heterogeneous firms

There are $N \ge 1$ countries, country $n$ with population $L_n > 0$ and wage $w_n > 0$, and $H + 1$ sectors with $H > 1$: a homogeneous good $0$ and differentiated sectors $1, \dots, H$. A variety of sector $h$ is a pair $\omega = (i, \varphi)$ of its origin and its productivity. The varieties carry the measure $\nu_h = \sum_i M^h_i\, \delta_i \otimes G_h$, with the productivity law $G_h$ and the masses $M^h_i$ of potential entrants given below, and those available in destination $j$ form the set $\Omega_{hj} = \{(i, \varphi) : \varphi \ge \bar\varphi^h_{ij}\}$, with the thresholds $\bar\varphi^h_{ij}$ below. A consumer in $j$ who consumes $q_0 \ge 0$ units of good $0$ and $q_h(\omega) \ge 0$ units of each variety $\omega \in \Omega_{hj}$, with $q_h^{(\sigma_h - 1)/\sigma_h}$ integrable over $\Omega_{hj}$ for $\nu_h$, has utility

$$U = q_0^{\mu_0} \prod_{h=1}^{H} \Bigl(\int_{\Omega_{hj}} q_h(\omega)^{(\sigma_h - 1)/\sigma_h} \, d\nu_h(\omega)\Bigr)^{\frac{\sigma_h}{\sigma_h - 1}\mu_h}, \qquad \mu_0, \mu_h > 0,\ \mu_0 + \sum_{h=1}^{H} \mu_h = 1,\ \sigma_h > 1.$$

- Good $0$ is freely traded, is the numeraire, and is produced with constant returns: one unit of labor in country $n$ produces $w_n$ units. Only equilibria in which every country produces good $0$ are considered, so the wage in $n$ is $w_n$.
- Shipping a differentiated good of sector $h$ from $i$ to $j$ requires $\tau^h_{ij}$ units per unit delivered, with $\tau^h_{ii} = 1$, $\tau^h_{ij} > 1$ for $i \ne j$ and $\tau^h_{ik} \le \tau^h_{ij} \tau^h_{jk}$; a firm of sector $h$ in $i$ that exports to $j$ also pays a fixed cost $f^h_{ij} > 0$ in units of the numeraire.
- Each firm draws a unit labor productivity $\varphi$ from the Pareto distribution $G_h(\varphi) = 1 - \varphi^{-\gamma_h}$ on $[1, \infty)$, with $\gamma_h > \sigma_h - 1$; the cost of producing $q$ units and selling them in $j$ is $w_i \tau^h_{ij} q/\varphi + f^h_{ij}$, and firms set prices facing the isoelastic demand: at price $p$ a variety sells $\mu_h Y_j P_{hj}^{\sigma_h - 1} p^{-\sigma_h}$ units in $j$, where $Y_j$ is the income of $j$, so the price is $p^h_{ij}(\varphi) = \frac{\sigma_h}{\sigma_h - 1}\, w_i \tau^h_{ij}/\varphi$. The price index $P_{hj} > 0$ satisfies $P_{hj}^{1 - \sigma_h} = \int_{\Omega_{hj}} p^h_{ij}(\varphi)^{1 - \sigma_h} \, d\nu_h(i, \varphi) < \infty$. The threshold $\bar\varphi^h_{ij}$ is the productivity at which the net profit $\Pi^h_{ij}(\varphi)$ of selling in $j$ is zero, and a firm serves $j$ exactly when $\varphi \ge \bar\varphi^h_{ij}$.
- There is no free entry: the mass of potential entrants of each sector in country $n$ is $M^h_n = \kappa_h w_n L_n$ with a constant $\kappa_h > 0$. Each worker of $n$ owns $w_n$ shares of a global fund that collects all firms' profits and pays them out as dividends in units of the numeraire, so that country $j$'s income is $Y_j = w_j L_j (1 + \pi)$, with $\pi$ the dividend per share: $\pi \sum_n w_n L_n = \sum_{h, i, j} M^h_i \int_{\bar\varphi^h_{ij}}^\infty \Pi^h_{ij}(\varphi) \, dG_h(\varphi)$, with integrable profits. World output is $Y = \sum_k Y_k$.
- Trade barriers are high enough that the productivity threshold $\bar\varphi^h_{ij}$ of every pair of countries exceeds $1$: in each sector some firms of every country do not export to any given destination.

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- T. Chaney, "Distorted Gravity: The Intensive and Extensive Margins of International Trade", *American Economic Review* 98(4):1707–1721, 2008, <https://doi.org/10.1257/aer.98.4.1707>: Section I, utility (1), technology and trade barriers with footnote 5, the Pareto distribution (3), entry and the global fund, and Section II, the threshold assumption after (7). (Read in the published version.)
