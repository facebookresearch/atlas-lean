# Stationary Gibbs density and Kramers escape time in a bistable stochastic EBM

Adding weak white-noise forcing to a smooth bistable zero-dimensional energy-balance model yields a bimodal stationary Gibbs density concentrated at the warm and snowball wells, with exponentially long Kramers mean transition times between them.

Let $C > 0$, $\varepsilon > 0$, and let $F \in C^2(\mathbb{R})$ be the radiative forcing of a smooth bistable [zero-dimensional Budyko–Sellers model](../budyko-sellers-energy-balance/zero-dimensional-budyko-sellers-model.md) whose confining potential $V(T) = -\frac{1}{C}\int_0^T F(u)\,du$ has exactly three critical points on $\mathbb{R}$: two local minima $T_s < T_w$ separated by a single local maximum $T_u \in (T_s, T_w)$ satisfying $V''(T_s) > 0$, $V''(T_w) > 0$, and $V''(T_u) < 0$. Because $B > 0$ and $\alpha$ is bounded, $V(T)$ grows quadratically as $|T| \to \infty$ and the partition function converges:

$$
Z(\varepsilon) = \int_{-\infty}^{\infty} \exp\!\left(-\frac{2 V(T)}{\varepsilon^2}\right) dT < \infty.
$$

Consider the stochastic energy-balance equation

$$
dT_t = -V'(T_t)\,dt + \varepsilon\,dW_t = \frac{1}{C}F(T_t)\,dt + \varepsilon\,dW_t.
$$

**Bimodal stationary Gibbs density.** By the [stationarity of the Gibbs density under the Fokker–Planck operator](../../../Probability/stochastic-calculus/fokker-planck-equation/fokker-planck-op-gibbs-eq-zero.md), the invariant probability density on $\mathbb{R}$ is the bimodal Gibbs density

$$
p_{\mathrm{st}}(T) = \frac{1}{Z(\varepsilon)}\exp\!\left(-\frac{2 V(T)}{\varepsilon^2}\right).
$$

**Eyring–Kramers escape asymptotics.** Let $\tau_{T_w \to T_s} = \inf\{t \ge 0 : T_t \le T_s\}$ starting from $T_0 = T_w$, and let $\Delta V = V(T_u) - V(T_w) > 0$ be the potential barrier height. In the small-noise limit $\varepsilon \to 0^+$, the mean transition time obeys the Eyring–Kramers asymptotic law

$$
\mathbb{E}_{T_w}\!\left[\tau_{T_w \to T_s}\right] = \frac{2\pi}{\sqrt{V''(T_w)\,|V''(T_u)|}}\,\exp\!\left(\frac{2\Delta V}{\varepsilon^2}\right)\bigl(1 + o(1)\bigr),
$$

with the symmetric formula holding for escape from the snowball well $T_s$ over the barrier $V(T_u) - V(T_s)$.

## Depends on

- [Zero-dimensional Budyko–Sellers energy-balance model](../budyko-sellers-energy-balance/zero-dimensional-budyko-sellers-model.md)
- [The Gibbs density is stationary](../../../Probability/stochastic-calculus/fokker-planck-equation/fokker-planck-op-gibbs-eq-zero.md)

## Proof depends on

- [The Gibbs density is stationary](../../../Probability/stochastic-calculus/fokker-planck-equation/fokker-planck-op-gibbs-eq-zero.md)
- [Eyring–Kramers formula: rigorous sharp asymptotics (Bovier–Eckhoff–Gayrard–Klein)](../../../Probability/large-deviations/eyring-kramers-formula/eyring-kramers-formula-rigorous-sharp-asymptotics-bovier-eckhoff-gayra.md)

## Sources

- N. Berglund and B. Gentz, *Noise-Induced Phenomena in Slow–Fast Dynamical Systems*, Springer (2006), Chapter 3, [DOI:10.1007/1-84628-186-5](https://doi.org/10.1007/1-84628-186-5).
- C. W. Gardiner, *Stochastic Methods: A Handbook for the Natural and Social Sciences*, 4th ed., Springer (2009), Section 5.5, [Springer](https://link.springer.com/book/9783540707127).
- R. Benzi, G. Parisi, A. Sutera, and A. Vulpiani, *Stochastic resonance in climatic change*, Tellus 34(1) (1982), 10–16, [DOI:10.3402/tellusa.v34i1.10782](https://doi.org/10.3402/tellusa.v34i1.10782).
