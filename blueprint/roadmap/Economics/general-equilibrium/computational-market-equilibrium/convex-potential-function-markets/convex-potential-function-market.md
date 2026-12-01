# Convex potential function market

Use the [exchange market and its demand sets](../../../../GameTheory/cooperative-games/exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md) of an Arrow–Debreu exchange market with $m$ divisible goods whose total supplies are normalized to $1$. At a price vector $p$, a *market demand* is a sum $x = \sum_i x_i$ of bundles $x_i$ from the traders' demand sets, and the *excess demand set* $z(p)$ is the set of vectors $x - \mathbf 1$ over all market demands $x$ at $p$.

The market is a *convex potential function (CPF) market* if there is a convex function $\varphi$ of the prices such that, for every price vector $p \in \mathbb{R}^m_{>0}$, the subdifferential of $\varphi$ at $p$ equals $-z(p) = \{-z : z \in z(p)\}$; when $\varphi$ is differentiable at $p$ and demand is unique there, this says $\nabla\varphi(p) = -z(p)$. A CPF market whose market demand is a differentiable function of the prices is a *convex conservative vector field (CCVF) market*.

The source writes "for all prices $p$"; this page takes the prices to range over the positive orthant, on which the demands of the source's examples (Leontief and CES traders) are defined. Its Section 2.1 and Lemma 2.2 relate this definition to particular utilities and to the Jacobian of demand; this page states no such result.

## Depends on

- [Arrow–Debreu exchange market and competitive equilibrium](../../../../GameTheory/cooperative-games/exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md)

## Proof depends on

None.

## Sources

- Y. K. Cheung, R. Cole and N. R. Devanur, "Tatonnement beyond gross substitutes? Gradient descent to the rescue", in *Proceedings of the 45th Annual ACM Symposium on Theory of Computing (STOC '13)* (Palo Alto, June 1–4, 2013): Section 2 (the market model and excess demand) and Section 2.1 (the definitions of CPF and CCVF markets and Lemma 2.2). Journal version: *Games and Economic Behavior* 123:295–326, 2020, <https://doi.org/10.1016/j.geb.2019.03.014>.
