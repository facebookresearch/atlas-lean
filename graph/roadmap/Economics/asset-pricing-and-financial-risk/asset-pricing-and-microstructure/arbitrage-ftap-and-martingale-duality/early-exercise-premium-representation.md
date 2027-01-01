# Early exercise premium representation of the American put

In the Black-Scholes model the American put price equals the European put price plus the present value of interest on the strike earned while the price is in the exercise region, and the optimal exercise boundary satisfies a nonlinear integral equation.

**Setting.** Under the [equivalent martingale measure](equivalent-martingale-measure.md) $Q$ the stock follows $dS_t=rS_t\,dt+\sigma S_t\,dW_t$ with $r>0$, $\sigma>0$ and no dividends. Fix strike $K>0$ and maturity $T>0$. The American put value is

$$
P(t,s)=\sup_{\tau\in\mathcal{T}_{t,T}}E_Q\big[e^{-r(\tau-t)}(K-S_\tau)^+\mid S_t=s\big],
$$

with $\mathcal{T}_{t,T}$ the stopping times in $[t,T]$, and $p(t,s)$ is the European put. The exercise boundary $b(t)=\sup\{s>0: P(t,s)=K-s\}$ is continuous and nondecreasing on $[0,T)$ with $0<b(t)<K$ and $b(T-)=K$. Let $N$ be the standard normal distribution function and, for $s,k,\tau>0$,

$$
d_2(s,k,\tau)=\frac{\ln(s/k)+(r-\sigma^2/2)\tau}{\sigma\sqrt{\tau}}.
$$

**Theorem (Kim 1990; Jacka 1991).** For $0\le t<T$ and $s>0$,

$$
P(t,s)=p(t,s)+rK\int_t^Te^{-r(u-t)}N\big(-d_2(s,b(u),u-t)\big)\,du,
$$

and the boundary satisfies, for $0\le t<T$,

$$
K-b(t)=p(t,b(t))+rK\int_t^Te^{-r(u-t)}N\big(-d_2(b(t),b(u),u-t)\big)\,du.
$$

## Expansion

- Optimal stopping: $P$ is smooth off the boundary, solves the Black-Scholes equation in the continuation region, equals $K-s$ in the stopping region, and is continuously differentiable across the boundary (smooth fit).
- Apply the Ito-Tanaka formula to $e^{-ru}P(u,S_u)$ on $[t,T]$; smooth fit removes the local-time term, and the drift equals $-rKe^{-ru}\,du$ on $\{S_u<b(u)\}$.
- Take expectations: the terminal term yields the European put and the drift term yields the premium, using $Q(S_u<b(u)\mid S_t=s)=N(-d_2(s,b(u),u-t))$; setting $s=b(t)$ gives the integral equation.

## Depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Proof depends on

- [Equivalent (local/sigma-) martingale measure](equivalent-martingale-measure.md)

## Sources

- [Jacka, Optimal stopping and the American put (1991)](https://doi.org/10.1111/j.1467-9965.1991.tb00007.x)
