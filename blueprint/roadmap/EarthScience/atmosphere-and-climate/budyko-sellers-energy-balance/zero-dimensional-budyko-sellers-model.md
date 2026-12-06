# Zero-dimensional Budyko–Sellers energy-balance model

The zero-dimensional Budyko–Sellers energy-balance model is a scalar autonomous differential equation coupling global-mean surface temperature to linearized outgoing longwave radiation and temperature-dependent ice-albedo feedback.

Let $C > 0$ be the effective planetary heat capacity per unit area, let $Q > 0$ be the [global mean solar input](../global-mean-solar-input/global-mean-solar-input-eq.md) $S/4$, let $A > 0$ and $B > 0$ be the Budyko empirical outgoing longwave radiation coefficients, and let $\alpha : \mathbb{R} \to [0, 1]$ be a continuous, nonincreasing planetary albedo function representing high reflectivity for cold ice-covered states and low reflectivity for warm ice-free states.

The **zero-dimensional Budyko–Sellers energy-balance model** for the global-mean surface temperature $T(t)$ (measured in degrees Celsius) is the ordinary differential equation

$$
C\,\frac{dT}{dt} = F(T) := Q\bigl(1 - \alpha(T)\bigr) - (A + B\,T).
$$

A real number $T^*$ is an **equilibrium** of the model if $F(T^*) = 0$. At any equilibrium $T^*$ where $\alpha$ is differentiable, the net radiative feedback slope is $F'(T^*) = -Q\alpha'(T^*) - B$: ice-albedo feedback is destabilizing ($-Q\alpha'(T^*) \ge 0$), competing against the stabilizing longwave damping $-B < 0$ analyzed in [local attraction for scalar energy-balance models](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md).

## Expansion

**A worked benchmark, derived here.** The cited sources state the model, not the following values, which follow from it by direct computation. Take $Q = 340\,\mathrm{W\,m^{-2}}$, $A = 200\,\mathrm{W\,m^{-2}}$, $B = 2\,\mathrm{W\,m^{-2}\,K^{-1}}$ and the [piecewise-linear ice-albedo parameterization](piecewise-linear-ice-albedo-profile.md) with $\alpha = 0.6$ for $T \le -10$, $\alpha(T) = 0.45 - 0.015\,T$ on $[-10, 10]$ and $\alpha = 0.3$ for $T \ge 10$. Then $F(T) = -64 - 2T$, $-13 + 3.1\,T$ and $38 - 2T$ on the three pieces, and $F$ vanishes at exactly three temperatures: a snowball equilibrium $T_s = -32\,^\circ\mathrm{C}$ with $F'(T_s) = -2$, an unstable threshold $T_u = 130/31\,^\circ\mathrm{C}$ with $F'(T_u) = 3.1$, and a warm equilibrium $T_w = 19\,^\circ\mathrm{C}$ with $F'(T_w) = -2$. Since $F > 0$ on $(-\infty, -32) \cup (130/31, 19)$ and $F < 0$ on $(-32, 130/31) \cup (19, \infty)$, solutions starting below $T_u$ converge to $T_s$ and those starting above it to $T_w$. With constant albedo $\alpha \equiv 0.3$ instead, $C\,dT/dt = (0.7\,Q - 200) - 2T$ has the unique, globally exponentially stable equilibrium $T^* = (0.7\,Q - 200)/2$, which is $19\,^\circ\mathrm{C}$ at $Q = 340$, with no snowball state and no threshold.

## Depends on

- [Global mean solar input is a quarter of the solar constant](../global-mean-solar-input/global-mean-solar-input-eq.md)
- [Local attraction in a scalar energy-balance model](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md)

## Proof depends on

None.

## Sources

- M. I. Budyko, *The effect of solar radiation variations on the climate of the Earth*, Tellus 21(5) (1969), 611–619, [DOI:10.3402/tellusa.v21i5.10109](https://doi.org/10.3402/tellusa.v21i5.10109).
- W. D. Sellers, *A global climatic model based on the energy balance of the Earth–atmosphere system*, J. Appl. Meteorol. 8(3) (1969), 392–400, [DOI:10.1175/1520-0450(1969)008<0392:AGCMBO>2.0.CO;2](https://doi.org/10.1175/1520-0450(1969)008<0392:AGCMBO>2.0.CO;2).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Chapter 2 (Sections 2.1.2 and 2.4), [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
