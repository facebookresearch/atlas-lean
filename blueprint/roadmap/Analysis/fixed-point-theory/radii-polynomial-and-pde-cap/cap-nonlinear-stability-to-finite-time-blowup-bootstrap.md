# Nonlinear stability bootstrap to finite-time self-similar PDE blow-up

Once a computer-assisted proof verifies linear coercivity $c_0 > 0$ and a small residual $\varepsilon_0$ for an approximate self-similar profile with negative amplitude exponent $\bar{c}_\omega < 0$, a weighted-energy bootstrap traps rescaled perturbations globally in $\tau \in [0, \infty)$ and forces blow-up of the physical solution in finite physical time $T_* < \infty$.

**Theorem (Dynamic-rescaling CAP bootstrap).** Consider a nonlinear PDE in dynamic rescaling time $\tau \in [0, \infty)$ with continuous spatial and amplitude rescaling rates $c_l(\tau), c_\omega(\tau) \in \mathbb{R}$, where a physical amplitude field $U_{\mathrm{phys}}(x, t)$ and rescaled profile $U(\xi, \tau) = \bar{U}(\xi) + \tilde{U}(\xi, \tau)$ are linked by

$$
U_{\mathrm{phys}}(x, t(\tau)) = C_\omega(\tau)^{-1} U\left( \frac{x}{C_l(\tau)}, \tau \right), \qquad C_l(\tau) := \exp\left( -\int_0^\tau c_l(s) \, ds \right) > 0, \qquad C_\omega(\tau) := \exp\left( \int_0^\tau c_\omega(s) \, ds \right), \qquad \frac{dt}{d\tau} = C_\omega(\tau) > 0,
$$

with $t(0) = 0$. Suppose a weighted Hilbert energy $E(\tau) := \|\tilde{U}(\tau)\|_H$ obeys the differential inequality

$$
\frac{d E}{d \tau} \le -c_0 E + C_1 E^2 + \varepsilon_0, \qquad |c_\omega(\tau) - \bar{c}_\omega| \le C_2 E(\tau),
$$

with certified constants $c_0 > 0$, $C_1, C_2 > 0$, $\varepsilon_0 \ge 0$, and $\bar{c}_\omega < 0$, and suppose $E$ controls the supremum norm via $\|\tilde{U}(\tau)\|_{L^\infty} \le C_E E(\tau)$ with $\|\bar{U}\|_{L^\infty} > 0$. Assume the **bootstrap barrier inequalities** hold for some $E_* > 0$:

$$
-c_0 E_* + C_1 E_*^2 + \varepsilon_0 < 0, \qquad \bar{c}_\omega + C_2 E_* \le -\delta_\omega < 0, \qquad C_E E_* \le \frac{1}{2} \|\bar{U}\|_{L^\infty}.
$$

Then for every initial perturbation satisfying $E(0) < E_*$:

1. **Global-in-$\tau$ trapping:** $E(\tau) < E_*$ for all $\tau \in [0, \infty)$, and $C_\omega(\tau) \le e^{-\delta_\omega \tau} \to 0$ as $\tau \to \infty$.
2. **Finite physical blow-up time and amplitude divergence:** The physical time converges to a finite blow-up time

$$
T_* := \int_0^\infty C_\omega(\tau) \, d\tau \le \int_0^\infty e^{-\delta_\omega \tau} \, d\tau = \frac{1}{\delta_\omega} < \infty,
$$

and along $t(\tau) \uparrow T_*$, the physical solution obeys

$$
\|U_{\mathrm{phys}}(\cdot, t(\tau))\|_{L^\infty} \ge C_\omega(\tau)^{-1} \left( \|\bar{U}\|_{L^\infty} - C_E E_* \right) \ge \frac{1}{2} \|\bar{U}\|_{L^\infty} e^{\delta_\omega \tau} \xrightarrow[\tau \to \infty]{} +\infty.
$$

## Depends on

- [Computer-assisted coercivity and spectral gap of linearized PDE operators](linearized-operator-coercivity-and-spectral-gap-cap.md)
- [Computer-assisted enclosure of self-similar fluid blow-up profiles](verified-self-similar-profile-enclosure-cap.md)

## Proof depends on

- [Computer-assisted coercivity and spectral gap of linearized PDE operators](linearized-operator-coercivity-and-spectral-gap-cap.md)
- [Computer-assisted enclosure of self-similar fluid blow-up profiles](verified-self-similar-profile-enclosure-cap.md)

## Expansion

A complete expansion splits this bootstrap theorem into: (1) local well-posedness and equivalence between the dynamically rescaled PDE on $\tau \in [0, \infty)$ and the physical PDE on $[0, T_*)$; (2) differential-inequality barrier lemma showing $\frac{dE}{d\tau} \le -c_0 E + C_1 E^2 + \varepsilon_0 < 0$ on $E = E_*$ traps $E(\tau) < E_*$ globally in $\tau$; (3) integrability of $C_\omega(\tau)$ under $c_\omega(\tau) \le -\delta_\omega < 0$ giving $T_* \le 1/\delta_\omega < \infty$ and $\|U_{\mathrm{phys}}(\cdot, t(\tau))\|_{L^\infty} \to +\infty$; and (4) contraction of time-shifted rescaled trajectories yielding convergence to an exact self-similar profile $(U_\infty, c_\infty)$ as $\tau \to \infty$.

## Sources

- J. Chen, T. Y. Hou, and D. Huang, *Asymptotically self-similar blowup of the Hou–Luo model for the 3D Euler equations*, Ann. PDE 8(2) (2022), Article 24, Section 2.3, [DOI:10.1007/s40818-022-00140-7](https://doi.org/10.1007/s40818-022-00140-7).
- J. Chen and T. Y. Hou, *Finite time blowup of 2D Boussinesq and 3D Euler equations with $C^{1,\alpha}$ velocity and boundary*, Commun. Math. Phys. 383(3) (2021), 1559–1667, Section 2, [DOI:10.1007/s00220-021-04067-1](https://doi.org/10.1007/s00220-021-04067-1).
