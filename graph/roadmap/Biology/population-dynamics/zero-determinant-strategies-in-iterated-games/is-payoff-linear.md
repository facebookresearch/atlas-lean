# Payoff-linear strategy

In the iterated prisoner's dilemma with stage payoffs $R, S, T, P$
after the outcomes CC, CD, DC, DD (own move first), a memory-one strategy $p$, a vector of
cooperation probabilities in $[0, 1]^4$ indexed by the previous outcome, is an $(l, s)$-strategy,
with baseline payoff $l$ and slope $s$ in $[-1, 1]$, if for every memory-one strategy $q$ of the
co-player and every stationary distribution $v$ of the chain of outcomes of $p$ against $q$, the
long-run payoffs $\pi_{\mathrm{own}} = v \cdot (R, S, T, P)$ of $p$ and
$\pi_{\mathrm{co}} = v \cdot (R, T, S, P)$ of the co-player satisfy
$\pi_{\mathrm{co}} - l = s\,(\pi_{\mathrm{own}} - l)$.

## Sources

- introduced here, for the strategies of Eq. (5) of C. Hilbe, M. A. Nowak and A. Traulsen, "Adaptive dynamics of extortion and compliance", PLoS ONE 8 (2013), e77886 (the published article, the version read), which are defined there for every real slope.
