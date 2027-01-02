# Dupire local volatility formula

A continuous positive local volatility function that reproduces a smooth surface of European call prices is determined by the surface: its square is a ratio of calendar and strike derivatives of the call prices. Whether such a function exists is a separate question.

**Setting.** Let $S$ be a local volatility diffusion with rate $r$, initial price $s_0>0$ and local volatility $\sigma$ continuous, bounded and bounded away from zero on $[0,T^\ast]\times(0,\infty)$. Write $C(T,K)=e^{-rT}\mathbb{E}_{\mathbb{Q}}[(S_T-K)^+]$ for $T\in(0,T^\ast]$ and $K>0$.

**Theorem (Dupire 1994).** The call surface solves the forward equation in the sense of distributions, and classically where $C$ is $C^{1,2}$:

$$
\partial_TC(T,K)=\tfrac12\sigma(T,K)^2K^2\,\partial_{KK}C(T,K)-rK\,\partial_KC(T,K),\qquad C(0,K)=(s_0-K)^+ .
$$

Conversely, let $C$ be a call surface on $(0,T^\ast]\times(0,\infty)$ that is $C^{1,2}$ with $\partial_{KK}C>0$ and $\partial_TC+rK\partial_KC\ge0$ (no calendar or butterfly arbitrage), and put

$$
\sigma_{\mathrm{loc}}(T,K)^2=\frac{2\big(\partial_TC(T,K)+rK\,\partial_KC(T,K)\big)}{K^2\,\partial_{KK}C(T,K)}
$$

Any continuous positive local volatility that reproduces this surface must equal the indicated square root $\sigma_{\mathrm{loc}}$, subject to the regularity needed for the forward equation.

## Expansion

- Apply the Itô-Tanaka formula to $e^{-rT}(S_T-K)^+$, or the Fokker-Planck equation to the density of $S_T$, and integrate twice in strike.
- Identify the density with $e^{rT}\partial_{KK}C$ by the Breeden-Litzenberger theorem to obtain the forward equation.
- Solve the forward equation for $\sigma^2$, using $\partial_{KK}C>0$ to divide.
- The quotient identifies the volatility of any reproducing diffusion; do not conclude existence from the derivative signs alone. To assert reproduction, require the initial payoff $(s_0-K)^+$, compatible strike boundary conditions, a well-posed pricing diffusion, and uniqueness of the forward equation in the applicable class.

## Depends on

- [Local volatility diffusion](local-volatility-diffusion.md)

## Proof depends on

- [Breeden-Litzenberger state-price density from call prices](breeden-litzenberger-state-prices.md)

## Sources

- B. Dupire, Pricing with a smile, Risk 7 (1994), 18-20 (original paper; no registered DOI).
- Related record, the mimicking theorem underlying Markovian projection onto local volatility: [I. Gyöngy, Mimicking the one-dimensional marginal distributions of processes having an Itô differential, Probability Theory and Related Fields 71 (1986), 501-516](https://doi.org/10.1007/bf00699039).
- Related record for the density identity used in the proof: [D. T. Breeden and R. H. Litzenberger, Prices of state-contingent claims implicit in option prices, Journal of Business 51 (1978), 621-651](https://doi.org/10.1086/296025).
