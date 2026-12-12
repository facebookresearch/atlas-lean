# Halevy: any two of stationarity, time consistency and time invariance imply the third

For a family of dated preferences over dated payments, stationarity, time consistency and time invariance are logically linked: any two of them imply the third, so experiments must separate them to identify present bias.

**Setting.** Let $X\subseteq[0,\infty)$ be a set of payments and $T=\{0,1,2,\dots\}$ the calendar dates. For each $t\in T$ let $\succsim_t$ be the preference at date $t$ over dated payments $(x,\tau)$ with $\tau\ge t$. The family $(\succsim_t)$ is:

- stationary if $(x,\tau)\succsim_t(y,\tau')\iff(x,\tau+\Delta)\succsim_t(y,\tau'+\Delta)$ for all $t\le\min(\tau,\tau')$ and $\Delta\in T$;
- time consistent if $(x,\tau)\succsim_t(y,\tau')\iff(x,\tau)\succsim_{t'}(y,\tau')$ whenever $t\le t'\le\min(\tau,\tau')$;
- time invariant if $(x,t+k)\succsim_t(y,t+k')\iff(x,t'+k)\succsim_{t'}(y,t'+k')$ for all $t,t',k,k'\in T$.

**Theorem (Halevy 2015).** Any two of stationarity, time consistency and time invariance imply the third.

**Remark.** Consistency and invariance give stationarity: $(x,\tau+\Delta)\succsim_t(y,\tau'+\Delta)\iff(x,\tau+\Delta)\succsim_{t+\Delta}(y,\tau'+\Delta)\iff(x,\tau)\succsim_t(y,\tau')$. Stationarity and invariance give consistency by shifting $t'$ back to $t$ and then shifting the payment dates forward. Stationarity and consistency give invariance by shifting payment dates from $t+k$ to $t'+k$ under $\succsim_t$ and then moving the evaluation date to $t'$, symmetrically when $t'<t$.

## Depends on

- [Discounted utility over dated outcomes](discounted-utility-time-preference.md)

## Proof depends on

None.

## Sources

- [Halevy (2015), Time Consistency: Stationarity and Time Invariance, Econometrica 83](https://doi.org/10.3982/ecta10872)
