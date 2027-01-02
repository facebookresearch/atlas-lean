# Jones product criterion for multi-country Ricardian assignment

When each of $n$ countries produces a single distinct good in a competitive Ricardian equilibrium, the equilibrium assignment of countries to goods minimizes the product of unit labor requirements over all one-to-one assignments.

**Setting.** There are $n\ge 2$ countries and $n$ goods with unit labor requirements $a_{cg}\in(0,\infty)$. Suppose a competitive free-trade equilibrium with wages $w_c>0$ has each country producing exactly one good, given by a bijection $\sigma$ from countries to goods, and, as in the [McKenzie efficiency theorem](mckenzie-ricardian-efficiency.md), each good is produced at minimum wage-adjusted cost:

$$
w_c\,a_{c\sigma(c)}\le w_{c'}\,a_{c'\sigma(c)}\quad\text{for all}\ c,c'.
$$

**Theorem (Jones 1961).** For every bijection $\pi$ from countries to goods,

$$
\prod_{c=1}^n a_{c\sigma(c)}\le\prod_{c=1}^n a_{c\pi(c)}.
$$

**Proof.** For each good $g$, apply the cost inequality with $c=\sigma^{-1}(g)$ and $c'=\pi^{-1}(g)$, then multiply over all goods $g$. Both sides contain the product of all wages exactly once, and cancelling this positive factor gives the claim.

## Depends on

- [McKenzie efficiency of Ricardian world specialization](mckenzie-ricardian-efficiency.md)

## Proof depends on

None.

## Sources

- [Jones (1961), Comparative advantage and the theory of tariffs: a multi-country, multi-commodity model, Review of Economic Studies](https://doi.org/10.2307/2295945)
