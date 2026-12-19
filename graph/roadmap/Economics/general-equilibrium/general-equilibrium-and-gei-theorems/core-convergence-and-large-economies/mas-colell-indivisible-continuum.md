# Mas-Colell equilibrium with indivisible commodities

Mas-Colell showed that indivisibilities pose no problem for existence in large economies: with a continuum of agents, one divisible good and dispersed money endowments, competitive equilibria exist and are generically determinate.

**Setting.** There are a divisible good, money, and $K$ indivisible goods whose holdings lie in a finite set $Z\subseteq\mathbb{Z}^{K}_{+}$. Agents form an atomless probability space $(T,\mathcal{T},\mu)$. Agent $t$ has money endowment $m_t>0$, indivisible endowment $z_t\in Z$, and a utility $u_t(z,m)$ on $Z\times\mathbb{R}_+$ continuous and strictly increasing in $m$, with money desirable: for all $z,z'\in Z$ and $m>0$ there is $m'$ with $u_t(z',m')>u_t(z,m)$. At prices $q\in\mathbb{R}^{K}$ of indivisibles (money is numeraire), agent $t$ chooses $(z,m)$ maximizing $u_t$ subject to

$$
q\cdot z+m\le q\cdot z_t+m_t,\qquad z\in Z,\ m\ge 0 .
$$

**Dispersion.** For every fixed $(u,z_t)$ the conditional distribution of money endowments has a density with respect to Lebesgue measure.

**Theorem (Mas-Colell 1977).** Under these assumptions there exist prices $q^*$ and a measurable choice $t\mapsto(z(t),m(t))$ of optimal bundles with

$$
\int_T z\,d\mu=\int_T z_t\,d\mu(t),\qquad \int_T m\,d\mu=\int_T m_t\,d\mu(t).
$$

Moreover, for an open dense set of distributions of characteristics, in a suitable topology, the set of equilibrium prices is finite.

## Depends on

None.

## Proof depends on

None.

## Expansion

- For each fixed price and pair of distinct indivisible holdings, establish that the associated indifference incomes form a Lebesgue-null set before using conditional income densities to exclude ties. If ties are allowed, use aggregate demand as a correspondence instead of asserting it is a continuous function.
- Establish boundary behavior of excess demand from desirability of money and apply a fixed point argument to obtain equilibrium.
- Smoothness of aggregate demand in prices under densities lets one apply transversality to show generic regularity and hence finiteness of equilibria.

## Sources

- [Mas-Colell (1977), Indivisible commodities and general equilibrium theory, Journal of Economic Theory 16, 443-456](https://doi.org/10.1016/0022-0531(77)90018-7)
