# Cass-Werner existence with nominal assets

Two-period exchange economies with incomplete markets in nominal assets always have a financial equilibrium, whatever the return matrix; nominal payoffs avoid the rank drops that can destroy equilibrium with real assets.

**Setting.** A nominal-asset GEI economy with $S$ states, $L$ goods, $H$ households with endowments $e^h\in\mathbb{R}^{L(S+1)}_{++}$ and continuous, strictly increasing, strictly quasi-concave utilities, and an arbitrary nominal return matrix $R\in\mathbb{R}^{S\times J}$.

**Theorem (Cass 1984; Werner 1985).** There is a financial equilibrium $(p,q,(x^h,\theta^h)_h)$ with $p_s\in\mathbb{R}^L_{++}$ for all $s$ and asset prices free of arbitrage, that is

$$
q=\sum_{s=1}^{S}\beta_s R_s\quad\text{for some }\beta\in\mathbb{R}^S_{++}.
$$

## Depends on

- [Nominal-asset GEI economy](nominal-asset-gei-economy.md)

## Proof depends on

None.

## Expansion

- Cass trick: let household $1$ face only the single present-value budget constraint given state prices $\beta$, and households $h\ge 2$ face the sequence of budget constraints with portfolios.
- Apply a fixed-point argument on spot prices and state prices to obtain goods market clearing, using strictly increasing utilities and positive endowments for boundary behavior.
- Set $q=\sum_s\beta_sR_s$ and recover household $1$'s portfolio from asset market clearing; its income transfers lie in the span of $R$ by Walras' law.

## Sources

- Werner, J. (1985). Equilibrium in economies with incomplete financial markets. Journal of Economic Theory 36, 110-119.
- [Cass, D. (2006). Musings on the Cass trick. Journal of Mathematical Economics 42, 374-383 (retrospective on the original 1984 argument).](https://doi.org/10.1016/j.jmateco.2006.04.009)
