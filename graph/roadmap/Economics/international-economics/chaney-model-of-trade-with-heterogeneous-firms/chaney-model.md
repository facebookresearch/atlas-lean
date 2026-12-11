# Chaney's multi-country model of trade with heterogeneous firms

There are $N$ countries, country $n$ with population $L_n > 0$, and $H + 1$ sectors with $H > 1$. A consumer who consumes $q_0$ units of the homogeneous good $0$ and $q_h(\omega)$ units of each variety $\omega$ in the set $\Omega_h$ of available varieties of sector $h$ has utility

$$U = q_0^{\mu_0} \prod_{h=1}^{H} \Bigl(\int_{\Omega_h} q_h(\omega)^{(\sigma_h - 1)/\sigma_h} \, d\omega\Bigr)^{\frac{\sigma_h}{\sigma_h - 1}\mu_h}, \qquad \mu_0 + \sum_{h=1}^{H} \mu_h = 1,\ \sigma_h > 1.$$

- Good $0$ is freely traded, is the numeraire, and is produced with constant returns: one unit of labor in country $n$ produces $w_n$ units. Only equilibria in which every country produces good $0$ are considered, so the wage in $n$ is $w_n$.
- Shipping a differentiated good of sector $h$ from $i$ to $j$ requires $\tau^h_{ij}$ units per unit delivered, with $\tau^h_{ii} = 1$, $\tau^h_{ij} > 1$ for $i \ne j$ and $\tau^h_{ik} \le \tau^h_{ij} \tau^h_{jk}$; a firm of sector $h$ in $i$ that exports to $j$ also pays a fixed cost $f^h_{ij}$ in units of the numeraire.
- Each firm draws a unit labor productivity $\varphi$ from the Pareto distribution $G_h(\varphi) = 1 - \varphi^{-\gamma_h}$ on $[1, \infty)$, with $\gamma_h > \sigma_h - 1$; the cost of producing $q$ units and selling them in $j$ is $w_i \tau^h_{ij} q/\varphi + f^h_{ij}$, and firms set prices facing the isoelastic demand.
- There is no free entry: the mass of potential entrants of each sector in country $n$ is proportional to $w_n L_n$. Each worker of $n$ owns $w_n$ shares of a global fund that collects all firms' profits and pays them out as dividends in units of the numeraire, so that country $j$'s income is $Y_j = w_j L_j (1 + \pi)$, with $\pi$ the dividend per share; $Y = \sum_k Y_k$ is world output.
- Trade barriers are high enough that the productivity threshold of every pair of countries exceeds $1$: in each sector some firms of every country do not export to any given destination.

## Expansion

Statement prerequisites:

No page: the statement is self-contained.

Proof prerequisites:

No page: a definition has no proof.

## Sources

- T. Chaney, "Distorted Gravity: The Intensive and Extensive Margins of International Trade", *American Economic Review* 98(4):1707–1721, 2008, <https://doi.org/10.1257/aer.98.4.1707>: Section I, utility (1), technology and trade barriers with footnote 5, the Pareto distribution (3), entry and the global fund, and Section II, the threshold assumption after (7). (Read in the published version.)
