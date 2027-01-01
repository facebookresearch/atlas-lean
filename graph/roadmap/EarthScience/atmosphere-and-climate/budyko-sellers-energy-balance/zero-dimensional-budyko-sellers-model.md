# Zero-dimensional Budyko–Sellers energy-balance model

The zero-dimensional Budyko–Sellers energy-balance model is a scalar autonomous differential equation coupling global-mean surface temperature to linearized outgoing longwave radiation and temperature-dependent ice-albedo feedback.

Let $C>0$ denote the effective heat capacity of a unit of planetary surface area and $S>0$ the solar constant. Write $Q=S/4>0$ for the [incident solar flux averaged over the planet](../global-mean-solar-input/global-mean-solar-input-eq.md). Let $A,B>0$ be the intercept and slope of the outgoing longwave flux. The planetary albedo $\alpha : \mathbb R \to [0,1]$ is continuous and nonincreasing: cold, ice-covered states can reflect more sunlight than warm, ice-free states, but constant albedo is also allowed.

Let $T(t)$ denote the planet's mean surface temperature at time $t$, expressed in degrees Celsius. The model prescribes the ordinary differential equation

$$
C\,\frac{dT}{dt} = F(T) := Q\bigl(1 - \alpha(T)\bigr) - (A + B\,T).
$$

For any set of times $I\subseteq\mathbb R$, a function $T:\mathbb R\to\mathbb R$ solves this equation on $I$ exactly when it has derivative $F(T(t))/C$ within $I$ at every $t\in I$. The difference quotients use times $s\in I$ with $s\ne t$ tending to $t$. At an isolated point of $I$, every proposed derivative value satisfies this limit condition, so the equation places no restriction on $T$ there. If $I=\varnothing$, every $T$ is a solution.

## Remarks

The source's claims beyond the statement above. The [equilibrium definition and feedback calculation](https://github.com/facebookresearch/atlas-lean/blob/8d1b923407633d807a559b4a41215e778f6f39d3/library/PhyslibExt/EarthScience/BudykoSellersEnergyBalance.lean#L129-L155) identify an **equilibrium** as a real temperature $T^*$ with $F(T^*)=0$. If $\alpha$ is differentiable there, then $F'(T^*)=-Q\alpha'(T^*)-B$. The ice-albedo contribution $-Q\alpha'(T^*)\ge 0$ opposes the longwave damping $-B<0$. The [local attraction theorem](../stability-of-nonlinear-climate-feedback/local-attraction-in-a-scalar-energy-balance-model.md) requires the **total** slope to be negative and $F$ to be continuously differentiable near $T^*$.

## Sources

- ATLAS, [model parameters, flux and solution on a time domain](https://github.com/facebookresearch/atlas-lean/blob/8d1b923407633d807a559b4a41215e778f6f39d3/library/PhyslibExt/EarthScience/BudykoSellersEnergyBalance.lean#L68-L127).
- Mathlib, [integral curve on a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/Basic.lean#L43-L45) and [derivative as a limit of slopes within that set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Slope.lean#L64-L67).
- M. I. Budyko, [*The effect of solar radiation variations on the climate of the Earth*](https://tellusjournal.org/articles/10.3402/tellusa.v21i5.10109), Tellus 21(5) (1969), p. 613, Eqs. (1)–(2). The annual energy budget uses an emission law that is affine in surface temperature when cloud cover is constant.
- I. P. Longo, R. Obaya and A. M. Sanz, [*Nonautonomous modelling in energy balance models of climate. Limitations of averaging and climate sensitivity*](https://arxiv.org/abs/2503.03771v2), arXiv:2503.03771v2 (24 November 2025), §2.1, pp. 3–4, Eq. (2.1), for heat storage and absorbed sunlight. Their irradiance varies with time and their outgoing flux uses the fourth power of absolute temperature.
- W. D. Sellers, *A global climatic model based on the energy balance of the Earth–atmosphere system*, J. Appl. Meteorol. 8(3) (1969), 392–400, [DOI:10.1175/1520-0450(1969)008<0392:AGCMBO>2.0.CO;2](https://doi.org/10.1175/1520-0450%281969%29008%3C0392:AGCMBO%3E2.0.CO;2) (not read; unverified).
- G. R. North and K.-Y. Kim, *Energy Balance Climate Models*, Wiley-VCH (2017), Chapter 2 (Sections 2.1.2 and 2.4), [DOI:10.1002/9783527698844](https://doi.org/10.1002/9783527698844) (not read; unverified).
