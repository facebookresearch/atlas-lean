# Friedman-Hu theorem on bifurcation from stability to instability of the spherical tumour at a critical cell-adhesion parameter

In the three-dimensional free-boundary tumour model with surface tension, the spherical stationary tumour is asymptotically stable up to translations below a critical proliferation intensity $\mu^*$ and unstable above it.

Let $0 < \tilde\sigma < 1$ and $\mu > 0$, and consider domains $\Omega(t) \subset \mathbb{R}^3$ with $\Delta\sigma = \sigma$ in $\Omega(t)$, $\sigma = 1$ on $\partial\Omega(t)$, $-\Delta p = \mu(\sigma - \tilde\sigma)$ in $\Omega(t)$, $p = \kappa$ (mean curvature) on $\partial\Omega(t)$, and normal velocity $V_n = -\partial p/\partial n$. Let $R_s$ solve $3(R_s\coth R_s - 1)/R_s^2 = \tilde\sigma$; the ball of radius $R_s$ is a stationary solution for every $\mu$.

**Theorem (Friedman–Hu 2006).** Under the hypotheses above there is $\mu^* = \mu^*(R_s) > 0$ such that for $\mu < \mu^*$ the spherical solution is asymptotically stable modulo translations: for initial boundaries $r = R_s + \varepsilon\rho_0(\theta, \phi)$ with $\lVert\rho_0\rVert_{C^{4+\alpha}}$ small, $\partial\Omega(t)$ converges exponentially to a sphere of radius $R_s$ centred near the origin; for $\mu > \mu^*$ it is linearly unstable. In spherical harmonics $Y_{l,m}$ the critical value is

$$
\mu^* = \min_{l \ge 2} \mu_l(R_s) = \mu_2(R_s),
$$

where $\mu_l(R_s)$ is the value at which the growth rate of the mode $Y_{l,m}$ changes sign. Modes $l = 0$ and $l = 1$ correspond to the radial dynamics and to translations.

## Depends on

None.

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)
- [Schauder C^{2,α} interior and boundary estimates and classical existence](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/schauder-interior-and-boundary-estimates.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Free-boundary system with surface tension and Darcy flow; the radial stationary solution
2. Linearization in spherical harmonics and the mode-dependent critical values
3. Nonlinear stability modulo translations below the critical value and instability above it

## Sources

- [A. Friedman and B. Hu, *Bifurcation From Stability to Instability for a Free Boundary Problem Arising in a Tumor Model*, Arch. Ration. Mech. Anal. 180 (2006), 293-330](https://doi.org/10.1007/s00205-005-0408-z)
