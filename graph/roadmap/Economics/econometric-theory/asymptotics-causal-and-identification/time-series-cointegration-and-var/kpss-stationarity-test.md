# KPSS test of the null of stationarity

The KPSS statistic, the scaled sum of squared partial sums of residuals divided by a long-run variance estimate, converges to the integral of a squared Brownian bridge under stationarity and diverges under a unit root.

**Setting.** Let $y_t=\xi t+r_t+\varepsilon_t$, $r_t=r_{t-1}+u_t$, $u_t$ i.i.d. $(0,\sigma_u^2)$, with $\varepsilon_t$ stationary, satisfying the mixing conditions of Phillips and Perron and long-run variance $\sigma^2>0$. Level stationarity is $\xi=0,\sigma_u^2=0$ with residuals $e_t=y_t-\bar y$; trend stationarity is $\sigma_u^2=0$ with $e_t$ the residuals from regression on $(1,t)$. Let $S_t=\sum_{i\le t}e_i$ and $s^2(l)=T^{-1}\sum e_t^2+2T^{-1}\sum_{s=1}^l(1-\tfrac{s}{l+1})\sum_{t=s+1}^Te_te_{t-s}$ with $l\to\infty$, $l=o(T^{1/2})$.

**Theorem (Kwiatkowski, Phillips, Schmidt and Shin 1992).** Under level stationarity,

$$
\eta_\mu=\frac{T^{-2}\sum_{t=1}^TS_t^2}{s^2(l)}\Rightarrow\int_0^1V(r)^2dr,\qquad V(r)=W(r)-rW(1),
$$

and under trend stationarity $\eta_\tau\Rightarrow\int_0^1V_2(r)^2dr$ with $V_2(r)=W(r)+(2r-3r^2)W(1)+(6r^2-6r)\int_0^1W(s)ds$. If $\sigma_u^2>0$, then $(l/T)\eta$ has a nondegenerate limit, so $\eta\to\infty$ and the test is consistent.

## Depends on

None.

## Proof depends on

- [Andrews optimal kernel and bandwidth for HAC estimation](andrews-hac-optimal-kernel-bandwidth.md)

## Expansion

- Apply the invariance principle to partial sums of demeaned or detrended residuals to get the Brownian bridge processes.
- Show $s^2(l)\to\sigma^2$ under the null.
- Under a unit root, show $T^{-2}\sum S_t^2$ grows like $T^2$ times a functional while $s^2(l)$ grows like $l T$, giving divergence at rate $T/l$.

## Sources

- D. Kwiatkowski, P. C. B. Phillips, P. Schmidt and Y. Shin (1992), [Testing the null hypothesis of stationarity against the alternative of a unit root](https://doi.org/10.1016/0304-4076(92)90104-y), Journal of Econometrics 54, 159-178.
