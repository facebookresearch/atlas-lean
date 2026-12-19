# Duffie existence with incomplete financial markets

Multiperiod stochastic exchange economies with incomplete markets in purely financial securities, paying in units of account, always have an equilibrium.

**Setting.** Uncertainty is a finite event tree with nodes $\xi\in\mathbb{D}$, root $\xi_0$, and immediate predecessor $\xi^-$ of each non-root node. There are $L$ goods at every node and $H$ households with endowments $e^h\in\mathbb{R}^{L|\mathbb{D}|}_{++}$ and continuous, strictly increasing, strictly quasi-concave utilities. There are $J$ securities; security $j$ pays the nominal dividend $d_j(\xi)\in\mathbb{R}$ at nodes after its issue. Given spot prices $p(\xi)\in\mathbb{R}^L_{++}$ and ex-dividend security prices $q(\xi)\in\mathbb{R}^J$, household $h$ chooses $x^h(\xi)\ge 0$ and portfolios $\theta^h(\xi)\in\mathbb{R}^J$, with $\theta^h(\xi)=0$ at terminal nodes, subject to

$$
p(\xi)\cdot\big(x^h(\xi)-e^h(\xi)\big)\le\big(q(\xi)+d(\xi)\big)\cdot\theta^h(\xi^-)-q(\xi)\cdot\theta^h(\xi),
$$

with $\theta^h(\xi_0^-)=0$.

**Theorem (Duffie 1987).** There exist prices $(p,q)$ and optimal plans $(x^h,\theta^h)_h$ with $\sum_h(x^h-e^h)=0$ and $\sum_h\theta^h=0$ at every node; no rank condition on the dividend structure is required.

## Depends on

- [Nominal-asset GEI economy](nominal-asset-gei-economy.md)

## Proof depends on

None.

## Expansion

- Fix strictly positive state-price deflators and let one household face only the single present-value budget constraint, as in the two-period Cass trick.
- Obtain spot prices clearing goods markets by a fixed-point argument on the deflated price system.
- Define security prices as deflated sums of future dividends, recover portfolios recursively along the tree, and close the unconstrained household by asset market clearing.

## Sources

- [Duffie, D. (1987). Stochastic equilibria with incomplete financial markets. Journal of Economic Theory 41, 405-416.](https://doi.org/10.1016/0022-0531(87)90027-5)
