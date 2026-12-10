# Variance scaling near the SIS outbreak threshold

This page treats the homogeneous SIS model with additive noise and a transmission rate that slowly drifts towards the epidemic threshold. It asks how the size of the noisy fluctuations around the disease-free state changes as the threshold comes near, and whether this can warn of an outbreak.

**Setting.** $I(t)$ is the fraction of a population of size $1$ that is infected. $\beta(t)$ is the transmission rate, $\gamma > 0$ the recovery rate and $\sigma > 0$ the noise level. $\xi(t)$ is white noise with mean zero and $\delta$-correlation. $0 < \epsilon \ll 1$ is the slow drift rate of $\beta$, and $R_0 = \beta/\gamma$. With $\sigma = 0$ and $\epsilon = 0$, the disease-free branch is the set of steady states $I = 0$. This branch is attracting below threshold, that is, for $\beta \le \gamma$. At $(I,\beta) = (0,\gamma)$ it exchanges stability with the endemic branch in a transcritical bifurcation. The linearization $\mathcal I(t)$ keeps the linear terms of the drift around $I = 0$, with $\beta$ viewed as a fixed parameter. The stationary variance is $\lim_{t\to\infty}\mathrm{Var}(\mathcal I(t))$.

**Proposition.** For the homogeneous model with additive noise and a slowly drifting transmission rate, $\dot I = \beta I(1 - I) - \gamma I + \sigma\xi(t)$, $\dot\beta = \epsilon$, the linearization near the disease-free branch below threshold is an Ornstein–Uhlenbeck process $\dot{\mathcal I} = (\beta - \gamma)\mathcal I + \sigma\xi$, whose stationary variance $\mathrm{Var}(\mathcal I) = \frac{\sigma^2}{2(\gamma - \beta)} = \frac{\sigma^2}{2\gamma(1 - R_0)}$ diverges as $R_0 = \beta/\gamma\nearrow1$; this power law with exponent $-1$ is an early warning sign of the transcritical (outbreak) bifurcation, valid outside an $O(\epsilon^{1/2})$ neighborhood of the bifurcation point.

## Expansion

Near threshold the linear decay rate $\gamma - \beta$ of perturbations vanishes, so fluctuations driven by noise are damped ever more weakly.

## Sources

- Andreas Widder, Christian Kuehn, "Heterogeneous population dynamics and scaling laws near epidemic outbreaks", arXiv (2014). Section 5.3. <https://doi.org/10.48550/arXiv.1411.7323>. Published version: Mathematical Biosciences and Engineering 13(5) (2016), 1093–1118, <https://doi.org/10.3934/mbe.2016032>; the locator above refers to the arXiv version.
