# Hasselmann stochastic climate model

Hasselmann's stochastic climate model represents low-frequency climate variability as the response of a slow thermal reservoir with linear radiative damping to fast, uncorrelated synoptic weather fluctuations modeled as white noise.

Let $C > 0$ be the effective heat capacity of the slow climate component (such as the oceanic mixed layer), let $\lambda > 0$ be the linear radiative damping coefficient (with relaxation rate $\gamma = \lambda/C > 0$ as in the [one-box scalar relaxation law](../two-box-climate-response/scalar-relaxation.md)), let $\sigma > 0$ be the weather-forcing noise amplitude, and let $(W_t)_{t \ge 0}$ be a standard Brownian motion.

The **Hasselmann stochastic climate model** for the climate temperature anomaly $(T_t)_{t \ge 0}$ is the linear stochastic differential equation

$$
C\,dT_t = -\lambda\,T_t\,dt + \sigma\,dW_t,
$$

equivalently $dT_t = -\gamma\,T_t\,dt + (\sigma/C)\,dW_t$, which is the [pathwise Langevin equation](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/ou-path-solution-integral-eq.md) of an Ornstein–Uhlenbeck process with mean-reversion rate $\gamma = \lambda/C$ and noise amplitude $\sigma/C$. With Gaussian initial condition $T_0 \sim \mathcal{N}(0, \sigma^2/(2 C \lambda))$ independent of $W$, $(T_t)_{t \ge 0}$ is a [stationary Ornstein–Uhlenbeck process](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck-ou-path.md).

## Depends on

- [Explicit relaxation solution of the one-box energy balance](../two-box-climate-response/scalar-relaxation.md)
- [Pathwise Langevin equation](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/ou-path-solution-integral-eq.md)
- [Stationary start of the pathwise Langevin solution](../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck-ou-path.md)

## Proof depends on

None.

## Sources

- K. Hasselmann, *Stochastic climate models Part I. Theory*, Tellus 28(6) (1976), 473–485, [DOI:10.3402/tellusa.v28i6.11316](https://doi.org/10.3402/tellusa.v28i6.11316).
- C. Frankignoul and K. Hasselmann, *Stochastic climate models, Part II Application to sea-surface temperature anomalies and thermocline variability*, Tellus 29(4) (1977), 289–305, [DOI:10.3402/tellusa.v29i4.11362](https://doi.org/10.3402/tellusa.v29i4.11362).
