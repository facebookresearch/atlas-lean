# Nominal-asset GEI economy

A nominal-asset economy is a two-period exchange economy with uncertainty in which households trade goods on spot markets and a limited set of assets whose payoffs are fixed in units of account rather than in goods.

**Setting.** Dates $0$ and $1$; at date $1$ one of $S\ge 2$ states $s=1,\dots,S$ occurs; index date $0$ by $s=0$. There are $L\ge 1$ goods in each spot market and $H\ge 2$ households. Household $h$ has consumption set $\mathbb{R}^{L(S+1)}_{+}$, endowment $e^h\in\mathbb{R}^{L(S+1)}_{++}$ and a continuous, strictly increasing, strictly quasi-concave utility $u^h$.

**Definition (nominal-asset GEI economy).** There are $J\ge 1$ assets with a nominal return matrix $R\in\mathbb{R}^{S\times J}$, row $R_s$ giving payoffs in units of account in state $s$; markets are incomplete when $\operatorname{rank}R<S$, in particular when $J<S$. Given spot prices $p=(p_0,\dots,p_S)$, $p_s\in\mathbb{R}^L_{++}$, and asset prices $q\in\mathbb{R}^J$, household $h$ chooses $(x^h,\theta^h)\in\mathbb{R}^{L(S+1)}_+\times\mathbb{R}^J$ to maximize $u^h(x^h)$ subject to

$$
p_0\cdot(x^h_0-e^h_0)\le -q\cdot\theta^h,\qquad p_s\cdot(x^h_s-e^h_s)\le R_s\,\theta^h\quad(s=1,\dots,S).
$$

A financial equilibrium is $(p,q,(x^h,\theta^h)_h)$ with each $(x^h,\theta^h)$ optimal and

$$
\sum_{h}(x^h-e^h)=0,\qquad \sum_h\theta^h=0 .
$$

**Conventions.** Rescaling $p_s$ changes the goods value of nonzero nominal payoffs in state $s$. Relative changes in date-one price levels can alter the span of attainable real transfers. A common positive rescaling by $c$ of all date-one spot prices, together with $\theta^h\mapsto c\theta^h$ and $q\mapsto q/c$, leaves allocations and the budget conditions unchanged.

## Depends on

None.

## Proof depends on

None.

## Sources

- Balasko, Y. and Cass, D. (1989). The structure of financial equilibrium with exogenous yields: the case of incomplete markets. Econometrica 57, 135-162.
- [Duffie, D. (1987). Stochastic equilibria with incomplete financial markets. Journal of Economic Theory 41, 405-416 (related multiperiod formulation).](https://doi.org/10.1016/0022-0531(87)90027-5)
- [Cass, D. (2006). Musings on the Cass trick. Journal of Mathematical Economics 42, 374-383 (related retrospective).](https://doi.org/10.1016/j.jmateco.2006.04.009)
