# Extended Exposure

For protocol `q`, adherence record `ξ` and per-interval survival fraction $\alpha$, the relative
exposure as a series in $[0, \infty]$: the sum over $n \in \mathbb N$ of
$\operatorname{ENNReal.ofReal}((1 - \alpha) \alpha^n \operatorname{dose}(q, \xi, -n))$, each term
taken through `ENNReal.ofReal` (negative terms count as $0$); a divergent series has value $\infty$,
so divergent exposures are retained.
