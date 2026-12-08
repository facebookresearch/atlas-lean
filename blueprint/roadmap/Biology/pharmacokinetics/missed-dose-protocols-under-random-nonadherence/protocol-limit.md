# Protocol Limit

The large-time properties of protocol `q` under the adherence law `μ`, with parameters `α`, `D`,
`F`, `V`, `kₑ`, `τ` and `c₀`: every dose $\operatorname{dose}(q, \cdot, n)$ is measurable; for
`μ`-almost every adherence record $\xi$, $\sum_n \alpha^n \operatorname{dose}(q, \xi, -n)$ is
summable; $\operatorname{amplitude}(\alpha, q)$ is almost everywhere measurable and almost surely
nonnegative, and $|\operatorname{amplitude}(\alpha, q)|^r$ is integrable for every real $r > 0$; for
every `t` with $0 \le t < \tau$,
$\operatorname{forwardConcentration}(\alpha, D, F, V, \tau, c_0, q, N, t)$ converges in distribution
as $N \to \infty$ to
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi), t)$,
and for every real $r > 0$ the `r`-th powers of the absolute values of all of them are integrable
and the integrals for the forward concentrations converge to that of the limit (convergence of
moments of laws, not $L^r$ convergence of the forward process); for every `ξ`,
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi))$ is
interval integrable on $[0, \tau]$,
$\operatorname{intervalExposure}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi))$
equals $\frac{DF}{V k_e} \operatorname{relativeExposure}(\alpha, q, \xi)$, and
$\operatorname{relativeExposure}(\alpha, q, \xi)$ equals $\operatorname{amplitude}(\alpha, q, \xi)$
divided by $\operatorname{perfectAmplitude}(\alpha)$,
$\operatorname{intervalExposure}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi))$
divided by
$\operatorname{intervalExposure}(\alpha, D, F, V, \tau, \operatorname{perfectAmplitude}(\alpha))$
and, for $0 \le t < \tau$,
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{amplitude}(\alpha, q, \xi), t)$
divided by
$\operatorname{concentration}(\alpha, D, F, V, \tau, \operatorname{perfectAmplitude}(\alpha), t)$;
almost surely $\operatorname{extendedExposure}(\alpha, q, \xi)$ equals
$\operatorname{ENNReal.ofReal}(\operatorname{relativeExposure}(\alpha, q, \xi))$; and
$\operatorname{relativeExposure}(\alpha, q)$, $(\operatorname{relativeExposure}(\alpha, q) - 1)^2$
and $\operatorname{relativeExposure}(\alpha, q)^2$ are integrable.
