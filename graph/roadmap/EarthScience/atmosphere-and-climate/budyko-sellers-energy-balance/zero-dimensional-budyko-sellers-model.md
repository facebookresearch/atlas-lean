# Zero-dimensional Budyko–Sellers energy-balance model

The zero-dimensional Budyko–Sellers energy-balance model is a scalar autonomous differential equation coupling global-mean surface temperature to linearized outgoing longwave radiation and temperature-dependent ice-albedo feedback.

Let $C > 0$ be the effective planetary heat capacity per unit area, let $Q > 0$ be the [global mean solar input](../global-mean-solar-input/global-mean-solar-input-eq.md) $S/4$, let $A > 0$ and $B > 0$ be the Budyko empirical outgoing longwave radiation coefficients, and let $\alpha : \mathbb{R} \to [0, 1]$ be a continuous, nonincreasing planetary albedo function representing high reflectivity for cold ice-covered states and low reflectivity for warm ice-free states.

The **zero-dimensional Budyko–Sellers energy-balance model** for the global-mean surface temperature $T(t)$ (measured in degrees Celsius) is the ordinary differential equation

$$
C\,\frac{dT}{dt} = F(T) := Q\bigl(1 - \alpha(T)\bigr) - (A + B\,T).
$$

A real number $T^*$ is an **equilibrium** of the model if $F(T^*) = 0$. At any equilibrium $T^*$ where $\alpha$ is differentiable, the net radiative feedback slope is $F'(T^*) = -Q\alpha'(T^*) - B$: ice-albedo feedback is destabilizing ($-Q\alpha'(T^*) \ge 0$), competing against the stabilizing longwave damping $-B < 0$ analyzed in [local attraction for scalar energy-balance models](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md).

## Depends on

- [Global mean solar input is a quarter of the solar constant](../global-mean-solar-input/global-mean-solar-input-eq.md)
- [Local attraction in a scalar energy-balance model](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md)

## Proof depends on

None.

## Sources

- M. I. Budyko, *The effect of solar radiation variations on the climate of the Earth*, Tellus 21(5) (1969), 611–619, [DOI:10.3402/tellusa.v21i5.10109](https://doi.org/10.3402/tellusa.v21i5.10109).
- W. D. Sellers, *A global climatic model based on the energy balance of the Earth–atmosphere system*, J. Appl. Meteorol. 8(3) (1969), 392–400, [DOI:10.1175/1520-0450(1969)008<0392:AGCMBO>2.0.CO;2](https://doi.org/10.1175/1520-0450(1969)008<0392:AGCMBO>2.0.CO;2).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Chapter 2 (Sections 2.1.2 and 2.4), [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844).
