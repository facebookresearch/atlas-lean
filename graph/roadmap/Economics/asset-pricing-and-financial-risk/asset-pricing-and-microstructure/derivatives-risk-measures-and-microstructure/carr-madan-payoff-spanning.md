# Carr-Madan spanning of payoffs by vanilla options

Every twice continuously differentiable payoff of the terminal price is replicated statically by a bond, a forward and a continuum of out-of-the-money puts and calls weighted by the second derivative of the payoff.

**Setting.** Let $f:(0,\infty)\to\mathbb{R}$ be twice continuously differentiable and fix a split point $k>0$.

**Theorem (Carr and Madan 1998).** For every $F>0$,

$$
f(F)=f(k)+f'(k)(F-k)+\int_0^k f''(K)(K-F)^+\,\mathrm{d}K+\int_k^\infty f''(K)(F-K)^+\,\mathrm{d}K .
$$

Both integrals run over a bounded interval between $F$ and $k$, so they are finite. If moreover $S_T>0$ is the terminal price under a pricing measure with constant rate $r$ and $\mathbb{E}[S_T]<\infty$, with put and call prices $P(K)$ and $C(K)$, and $\int_0^k|f''(K)|P(K)\,\mathrm{d}K+\int_k^\infty|f''(K)|C(K)\,\mathrm{d}K<\infty$, then the price of the claim $f(S_T)$ is

$$
V_0=e^{-rT}f(k)+f'(k)\big(C(k)-P(k)\big)+\int_0^k f''(K)P(K)\,\mathrm{d}K+\int_k^\infty f''(K)C(K)\,\mathrm{d}K .
$$

**Proof idea.** The identity is Taylor's formula with integral remainder; pricing follows by Fubini and put-call parity $C(k)-P(k)=e^{-rT}(\mathbb{E}[S_T]-k)$.

## Depends on

None.

## Proof depends on

- [Breeden-Litzenberger state-price density from call prices](breeden-litzenberger-state-prices.md)

## Sources

- P. Carr and D. Madan, Towards a theory of volatility trading, in Volatility: New Estimation Techniques for Pricing Derivatives, Risk Books, 1998 (original publication).
- Later published version: [P. Carr and D. Madan, Towards a theory of volatility trading, in Option Pricing, Interest Rates and Risk Management, Cambridge University Press, 458-476](https://doi.org/10.1017/cbo9780511569708.013)
