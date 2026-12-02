# Rossi-Hansberg–Wright urban growth model

Production takes place in cities built on a large number of potential sites, in industries $j = 1, \dots, J$, at dates $t = 0, 1, \dots$.

- **Cities.** A city is monocentric: all production is at its central business district, everyone who works there lives around it on one unit of land, and commuting costs $\tau$ per unit of distance in units of the city's output. Each resident occupies one unit of land, so a city of population $\tilde N$ has radius $\bar z = (\tilde N/\pi)^{1/2}$, and the land, hence the population, at distances between $z$ and $z + dz$ from the center measures $2\pi z\,dz$. Rents make residents indifferent across locations and are zero at the city edge, so the rent at distance $z$ is $R(z) = \tau(\bar z - z)$. Hence the city's total rents are $\int_0^{\bar z}2\pi z\,\tau(\bar z - z)\,dz$ ${}= 2\pi\tau\bigl(\bar z\cdot\bar z^2/2 - \bar z^3/3\bigr)$ ${}= \frac{\pi\tau}{3}\bar z^3 = \frac{b}{2}\tilde N^{3/2}$ and its total commuting costs are $\int_0^{\bar z}2\pi z\,\tau z\,dz = \frac{2\pi\tau}{3}\bar z^3$ ${}= b\tilde N^{3/2}$, with $b = 2\pi^{-1/2}\tau/3$, using $\bar z^3 = \pi^{-3/2}\tilde N^{3/2}$.
- **Firms.** A firm of industry $j$ in a city produces $\tilde A_{tj}k_{tj}^{\beta_j}$ $h_{tj}^{\alpha_j}(u_{tj}n_{tj})^{1-\alpha_j-\beta_j}$ from industry-specific physical capital $k$, human capital $h$ and workers $n$ who each work a fraction $u_{tj}$ of their time. Productivity has a local external effect, $\tilde A_{tj}$ ${}= A_{tj}\tilde H_{tj}^{\gamma_j}\tilde N_{tj}^{\epsilon_j}$, where $\tilde H_{tj}$ and $\tilde N_{tj}$ are the city's total human capital and workers and $A_{tj}$ is an industry-specific productivity shock, first-order Markov with bounded support. Firms take the externality, factor prices and developers' subsidies as given. Industries are grouped so that all technology parameters are identical within a group.
- **Households.** A unit measure of identical households has $N_t$ members, growing at rate $g_N$, with preferences $(1 - \delta)$ $\mathbb E_0\bigl[\sum_t\delta^tN_t\sum_j\ln(C_{tj}/N_t)\bigr]$, $0 < \delta < 1/(1 + g_N)$. Industry-$j$ physical capital accumulates as $K_{t+1j} = K_{tj}^{\omega_j}X_{tj}^{1-\omega_j}$ from investment $X_{tj}$ in good $j$, and human capital as $H_{t+1j} = H_{tj}[B_{0j} + (1 - u_{tj})B_{1j}]$ with $B_{0j}, B_{1j} \ge 0$. Households allocate members, time and capital across industries and cities subject to the flow budget constraint (4), which includes average commuting costs, average rents and transfers from developers.
- **Property developers.** Competitive developers own the city sites, maximize rents net of subsidies to labor, physical capital and human capital, subject to the firms' first-order conditions and to residents receiving at least the income available in other cities of the same industry, and earn zero profits by free entry. Cities in an industry are identical, and their number $\mu_{tj}$ may be non-integer.

## Depends on

No page: the statement is self-contained.

## Proof depends on

No page: a definition has no proof.

## Sources

- E. Rossi-Hansberg and M. L. J. Wright, "Urban structure and growth", *Review of Economic Studies* 74(2):597–624, 2007, <https://doi.org/10.1111/j.1467-937X.2007.00432.x>: Section 2.1, pp. 601–602 (cities, the rent gradient $R(z) = \tau(\bar z - z)$, and total rents and commuting costs as integrals over $2\pi z\,dz$), Section 2.2 (firms, the external effect and first-order conditions (1)–(3), groups of industries), Section 2.3 (households, preferences, capital and human-capital accumulation, budget constraint (4)) and Section 2.4 (property developers). (Read in the published version.)
