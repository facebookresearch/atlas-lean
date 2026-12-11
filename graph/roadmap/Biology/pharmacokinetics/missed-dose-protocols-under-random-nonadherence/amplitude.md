# Amplitude

The pullback amplitude of protocol `q` under the adherence record `ξ`, with per-interval
survival fraction $\alpha$: the real series
$\sum_{n \in \mathbb N} \alpha^n \operatorname{dose}(q, \xi, -n)$, the doses at times
$0, -1, -2, \dots$ weighted by $\alpha^n$. As a `tsum` it is $0$ when the series is not summable;
`nonadherent_bolus_dosing` states almost-sure summability for admissible protocols, and
`extendedExposure` keeps divergent sums.
