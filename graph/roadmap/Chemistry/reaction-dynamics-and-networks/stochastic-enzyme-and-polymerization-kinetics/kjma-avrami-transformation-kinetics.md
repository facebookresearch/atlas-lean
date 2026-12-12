# Kolmogorov–Johnson–Mehl–Avrami Transformation Theorem

When nuclei of a new phase appear at random as a Poisson process in space and time and grow as balls with a common radial speed, the probability that a point is transformed is exactly one minus the exponential of the extended volume fraction, giving the Avrami law $1 - e^{-k t^{d+1}}$ for constant rates.

Model. Fix a dimension $d \ge 1$, a locally integrable nucleation rate $I : [0,\infty) \to [0,\infty)$ and a locally integrable growth speed $G : [0,\infty) \to [0,\infty)$. Let $\Pi$ be a Poisson point process on $\mathbb{R}^d \times [0,\infty)$ with intensity measure $I(t')\, dx\, dt'$; its points $(x', t')$ are nuclei, including phantom nuclei that fall in already transformed regions, which is equivalent to nucleation at rate $I$ per unit untransformed volume. A nucleus born at $(x', t')$ occupies at time $t \ge t'$ the closed ball of radius

$$
R(t, t') = \int_{t'}^{t} G(s)\, ds
$$

about $x'$, and growth is unaffected by impingement. The transformed set at time $t$ is the union $\mathcal{T}(t)$ of these balls over all points of $\Pi$ with $t' \le t$. Let $\omega_d = \pi^{d/2}/\Gamma(d/2 + 1)$ be the volume of the unit ball and define the extended volume fraction

$$
X_{\mathrm{ext}}(t) = \int_0^t I(t')\, \omega_d\, R(t, t')^d\, dt' \in [0,\infty] .
$$

Theorem. For every $x \in \mathbb{R}^d$ and $t \ge 0$,

$$
X(t) := \mathbb{P}\bigl(x \in \mathcal{T}(t)\bigr) = 1 - \exp\bigl(-X_{\mathrm{ext}}(t)\bigr),
$$

independently of $x$; by stationarity and Fubini this is also the expected transformed volume fraction of any bounded window of positive volume, and by the ergodic theorem it is the almost-sure limit of the transformed volume fraction of balls of radius tending to infinity. For constant $I > 0$ and $G > 0$,

$$
X(t) = 1 - \exp\bigl(-k\, t^{d+1}\bigr), \qquad k = \frac{\omega_d\, I\, G^d}{d+1} .
$$

## Context

The KJMA theorem is the standard description of isothermal crystallization, recrystallization and solid-state phase transformations, and its Avrami exponent $d+1$ is routinely used to infer nucleation and growth mechanisms from kinetic data.

## Depends on

None.

## Proof depends on

None.

## Expansion

A point $x$ is untransformed at time $t$ exactly when $\Pi$ has no point in the causal cone $C_{x,t} = \{(x', t') : t' \le t, \ \lvert x - x' \rvert \le R(t,t')\}$, and the Poisson void probability gives $\exp(-\Lambda(C_{x,t}))$ with $\Lambda(C_{x,t}) = \int_0^t I(t')\omega_d R(t,t')^d\, dt' = X_{\mathrm{ext}}(t)$ by Fubini. The volume-fraction statements follow from translation invariance of $\Pi$ and Fubini's theorem applied to the indicator of $\mathcal{T}(t)$, and from the spatial ergodic theorem for the stationary mixing Poisson process. The constant-rate case is the integral $\int_0^t (G(t - t'))^d\, dt' = G^d t^{d+1}/(d+1)$. Prerequisites are Poisson point processes on product spaces with their void probabilities, measurability of the random union of balls, and the multiparameter ergodic theorem for stationary random sets.

## Sources

- M. Avrami, Kinetics of phase change. I. General theory, J. Chem. Phys. 7 (1939) 1103–1112. [doi:10.1063/1.1750380](https://doi.org/10.1063/1.1750380)
- M. Avrami, Kinetics of phase change. II. Transformation-time relations for random distribution of nuclei, J. Chem. Phys. 8 (1940) 212–224. [doi:10.1063/1.1750631](https://doi.org/10.1063/1.1750631)
