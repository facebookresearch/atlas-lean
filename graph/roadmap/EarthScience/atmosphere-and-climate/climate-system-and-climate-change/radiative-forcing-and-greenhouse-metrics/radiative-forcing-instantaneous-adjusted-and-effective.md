# Instantaneous, stratospheric-adjusted, and effective radiative forcing

Radiative forcing is the change in global-mean net downward top-of-atmosphere flux caused by an imposed external perturbation, evaluated with the climate state frozen (instantaneous), after stratospheric temperature adjustment (adjusted), or after all rapid adjustments at fixed global-mean surface temperature (effective).

Let $N(\mathbf{x}, a)$ denote the global-mean, annual-mean net downward radiative flux at the top of the atmosphere, in $\mathrm{W\,m^{-2}}$ and positive into the climate system, as a function of the climate state $\mathbf{x} = (T_s, \mathbf{T}_{\mathrm{str}}, \mathbf{y})$ and of an external agent $a$ (a well-mixed greenhouse-gas concentration, an aerosol emission field, a solar constant). Here $T_s$ is the global-mean surface temperature, $\mathbf{T}_{\mathrm{str}}$ the stratospheric temperature profile, and $\mathbf{y} = (y_1, \dots, y_m)$ the remaining fast state variables: tropospheric temperature, water vapour, surface albedo and cloud properties. The state lives in a normed space $X$, and $\mathbf{x}_0 = (T_{s,0}, \mathbf{T}_{\mathrm{str},0}, \mathbf{y}_0)$ is an equilibrium under the unperturbed agent $a_0$, so that $N(\mathbf{x}_0, a_0) = 0$; the agent then changes abruptly to $a_1$.

**Instantaneous radiative forcing.** The instantaneous radiative forcing is defined by $F_{\mathrm{i}} = N(\mathbf{x}_0, a_1) - N(\mathbf{x}_0, a_0)$: the state is held fixed and only the agent changes.

**Stratospheric-adjusted radiative forcing.** Assume there is a stratospheric temperature profile $\mathbf{T}^{\mathrm{adj}}_{\mathrm{str}}$ at which, under $a_1$, every stratospheric level recovers its unperturbed net radiative heating rate (the fixed-dynamical-heating protocol), with the tropopause height, $T_{s,0}$ and $\mathbf{y}_0$ held at their base values. With $\Delta\mathbf{T}^{\mathrm{adj}}_{\mathrm{str}} = \mathbf{T}^{\mathrm{adj}}_{\mathrm{str}} - \mathbf{T}_{\mathrm{str},0}$, the stratospheric-adjusted forcing is defined by

$$
F_{\mathrm{a}} = N\bigl((T_{s,0}, \mathbf{T}^{\mathrm{adj}}_{\mathrm{str}}, \mathbf{y}_0), a_1\bigr) - N(\mathbf{x}_0, a_0).
$$

**Effective radiative forcing.** Assume there is a state $\mathbf{x}^{\mathrm{fast}} = (T_{s,0}, \mathbf{T}^{\mathrm{fast}}_{\mathrm{str}}, \mathbf{y}^{\mathrm{fast}})$ reached under $a_1$ after all rapid adjustments while the global-mean surface temperature is constrained to stay at $T_{s,0}$ (a prescribed adjustment protocol, in practice fixed sea-surface temperature and sea ice). The effective radiative forcing is defined by $F = N(\mathbf{x}^{\mathrm{fast}}, a_1) - N(\mathbf{x}_0, a_0)$, with state displacement $\Delta\mathbf{x}^{\mathrm{fast}} = \mathbf{x}^{\mathrm{fast}} - \mathbf{x}_0 = (0, \Delta\mathbf{T}^{\mathrm{fast}}_{\mathrm{str}}, \Delta\mathbf{y}^{\mathrm{fast}})$. In general $\Delta\mathbf{T}^{\mathrm{fast}}_{\mathrm{str}} \ne \Delta\mathbf{T}^{\mathrm{adj}}_{\mathrm{str}}$, because the effective protocol also lets the troposphere and tropopause adjust.

**Adjustment decomposition.** Suppose $N(\cdot, a_1)$ is Fréchet differentiable on a convex set containing $\mathbf{x}_0$, $(T_{s,0}, \mathbf{T}^{\mathrm{adj}}_{\mathrm{str}}, \mathbf{y}_0)$ and $\mathbf{x}^{\mathrm{fast}}$, with derivative $DN$ Lipschitz there with constant $L_N \ge 0$. Writing $D_jN(\mathbf{x}_0, a_1)$ for the partial derivative in the $j$-th component, a bounded linear map applied to the whole component profile (not a scalar multiplication), Taylor's theorem with this Lipschitz bound gives

$$
F_{\mathrm{a}} = F_{\mathrm{i}} + D_{\mathrm{str}}N(\mathbf{x}_0, a_1)\bigl[\Delta\mathbf{T}^{\mathrm{adj}}_{\mathrm{str}}\bigr] + R_{\mathrm{a}}, \qquad |R_{\mathrm{a}}| \le \tfrac{1}{2}L_N\,\bigl\lVert (0, \Delta\mathbf{T}^{\mathrm{adj}}_{\mathrm{str}}, \mathbf{0}) \bigr\rVert^2,
$$

$$
F = F_{\mathrm{i}} + \sum_j A_j + R, \qquad A_j = D_jN(\mathbf{x}_0, a_1)\bigl[\Delta x_j^{\mathrm{fast}}\bigr], \qquad |R| \le \tfrac{1}{2}L_N\,\lVert \Delta\mathbf{x}^{\mathrm{fast}} \rVert^2,
$$

where norms are those of the state space $X$ applied to the full embedded displacements, and $j$ runs over the stratospheric-temperature, tropospheric-temperature, water-vapour, albedo and cloud components. The stratospheric term $A_{\mathrm{str}}$ in the effective forcing uses $\Delta\mathbf{T}^{\mathrm{fast}}_{\mathrm{str}}$ and so need not equal $F_{\mathrm{a}} - F_{\mathrm{i}}$.

**Separation from feedbacks.** After the rapid adjustments, the radiative response that scales with surface warming is assigned to feedbacks: with the total feedback parameter $\lambda$ of the linear feedback decomposition ($\lambda < 0$ for a stable climate), the constant-feedback linearized model (an assumption, not a consequence of these definitions) writes the imbalance as $\Delta N(t) = F + \lambda\,\Delta T_s(t)$, so the equilibrium warming is $\Delta T_s = -F/\lambda$, which is the equilibrium climate sensitivity when $F$ is the forcing of doubled carbon dioxide.

Conventions: a positive forcing warms the climate; all fluxes are area-weighted global means; "rapid" means adjustments that complete on timescales short compared with the ocean mixed-layer response and are not mediated by $\Delta T_s$. The fixed-sea-surface-temperature protocol still lets land surface temperature change, which is corrected for in practice; alternatively the effective forcing is estimated as the intercept of a regression of $\Delta N$ on $\Delta T_s$.

## Depends on

- [Linear climate feedback decomposition and feedback gain](../../radiative-convective-equilibrium/linear-climate-feedback-decomposition.md)
- [Equilibrium climate sensitivity and the feedback gain](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md)

## Proof depends on

None.

## Sources

- S. C. Sherwood, S. Bony, O. Boucher, et al., Adjustments in the Forcing-Feedback Framework for Understanding Climate Change, Bull. Amer. Meteor. Soc. 96 (2015), 217–228, [DOI:10.1175/BAMS-D-13-00167.1](https://doi.org/10.1175/BAMS-D-13-00167.1)
- P. Forster, T. Storelvmo, K. Armour, et al., The Earth's Energy Budget, Climate Feedbacks, and Climate Sensitivity, IPCC AR6 WG1 Chapter 7 (2021), Section 7.3, [DOI:10.1017/9781009157896.009](https://doi.org/10.1017/9781009157896.009)
