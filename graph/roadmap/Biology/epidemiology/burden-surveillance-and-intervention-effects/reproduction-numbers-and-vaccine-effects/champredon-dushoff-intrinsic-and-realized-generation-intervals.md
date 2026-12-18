# Champredon–Dushoff intrinsic versus realized generation intervals

Realized generation intervals differ from the intrinsic generation interval $g$: intervals looking backward from infectees are reweighted by past incidence and those looking forward from infectors by future susceptibility, and during exponential growth at rate $r>0$ the backward mean is shorter than the intrinsic mean.

Let incidence $i(t)>0$ satisfy the renewal equation $i(t)=\mathcal{R}\,S(t)\int_0^\infty g(\tau)\,i(t-\tau)\,d\tau$ with intrinsic generation-interval density $g$ on $(0,\infty)$ of finite mean, basic reproduction number $\mathcal{R}>0$ and susceptible fraction $S(t)\in(0,1]$. For infectees infected at time $t$, the backward interval has density $b_t(\tau)\propto g(\tau)i(t-\tau)$; for infectors infected at time $s$, the forward interval has density $f_s(\tau)\propto g(\tau)S(s+\tau)$.

**Theorem (Champredon and Dushoff, 2015).** Under the hypotheses above, if $i(t)=i_0e^{rt}$ on $(-\infty,t]$ with $r>0$ and $\int_0^\infty e^{-r\tau}g(\tau)\,d\tau<\infty$, then

$$
b_t(\tau)=\frac{g(\tau)\,e^{-r\tau}}{\int_0^\infty g(u)\,e^{-ru}\,du},\qquad \int_0^\infty\tau\,b_t(\tau)\,d\tau<\int_0^\infty\tau\,g(\tau)\,d\tau ,
$$

with strict inequality, since $g$ is a probability density and so is not concentrated at a point: by Fubini's theorem $\int\!\!\int(\tau-\sigma)\bigl(e^{-r\tau}-e^{-r\sigma}\bigr)g(\tau)g(\sigma)\,d\tau\,d\sigma<0$, which says that $\tau$ and $e^{-r\tau}$ are negatively correlated under $g$. Likewise, if $S$ is nonincreasing on $[s,\infty)$ the forward mean $\int\tau f_s(\tau)\,d\tau$ is at most the intrinsic mean, so both realized intervals contract relative to $g$.

## Depends on

None.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Renewal equation with susceptible depletion and the definitions of forward and backward realized intervals.
2. Exponential-phase formula for the backward interval.
3. Mean comparison by the covariance inequality for monotone weights.

## Sources

- [D. Champredon and J. Dushoff, *Intrinsic and realized generation intervals in infectious-disease transmission*, Proceedings of the Royal Society B 282 (2015), 20152026](https://doi.org/10.1098/rspb.2015.2026)
