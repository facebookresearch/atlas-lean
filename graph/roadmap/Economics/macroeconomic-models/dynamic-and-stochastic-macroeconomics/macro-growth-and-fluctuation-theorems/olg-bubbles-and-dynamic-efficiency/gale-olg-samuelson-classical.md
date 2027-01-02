# Gale classical versus Samuelson case

In a stationary two-period exchange economy with one good, there are two candidate steady states, autarky and the golden rule, which coincide when the autarky interest factor equals the population growth factor; autarky is Pareto optimal precisely in Gale's classical case, when its interest factor is at least the population growth factor.

**Setting.** Take a stationary one-good instance of the [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md) with population growth factor $G>0$. Each young consumer has endowment $(e_1,e_2)\gg0$ and utility $u(c_1,c_2)$, $C^1$, strictly increasing and strictly quasi-concave with nonvanishing marginal utilities at the endowment, with saving $s(R)$ at gross interest factor $R>0$. Per-young real holdings $m_t$ of a constant nominal asset (money if positive, debt of the initial old if negative) satisfy $s(R_{t+1})=m_t$ and $m_{t+1}=R_{t+1}m_t/G$. The autarky interest factor is $\bar R=\partial_1u(e_1,e_2)/\partial_2u(e_1,e_2)$.

**Theorem (Gale 1973).**

1. Steady states solve $m(R-G)=0$: the autarkic one ($m=0$, $R=\bar R$) and the golden-rule one ($R=G$, $m=s(G)$). They are distinct iff $\bar R\ne G$, and $s(G)>0$ iff $\bar R<G$.
2. Autarky is Pareto optimal iff $\bar R\ge G$ (classical case). If $\bar R<G$ (Samuelson case) autarky is Pareto dominated by the golden-rule steady state with valued money.

## Expansion

- $s(R)=0$ iff the marginal rate of substitution at the endowment equals $R$, so the only nonmonetary stationary interest factor is $\bar R$; strict quasi-concavity gives the sign of $s(G)$.
- Autarky prices are $p_t=\bar R^{-t}$; with per-capita scaling the optimality criterion for price sequences reads $\sum_t(\bar R/G)^t=\infty$, i.e. $\bar R\ge G$.
- In the Samuelson case the golden-rule allocation is feasible, strictly preferred by each generation by revealed preference, and gives the initial old positive real balances.

## Depends on

- [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md)

## Proof depends on

- [Multigood overlapping-generations exchange economy](multigood-olg-exchange-economy.md)
- [Balasko-Shell Pareto optimality criterion in OLG](balasko-shell-olg-optimality.md)

## Sources

Original paper: David Gale (1973), Pure exchange equilibrium of dynamic economic models, Journal of Economic Theory 6(1), 12-36. Related record proving the general optimality criterion used here:

- [Balasko and Shell (1980), The overlapping-generations model, I: The case of pure exchange without money, Journal of Economic Theory 23(3), 281-306](https://doi.org/10.1016/0022-0531(80)90013-7)
