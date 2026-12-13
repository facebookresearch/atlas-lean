# Linear climate feedback decomposition and feedback gain

The linear climate feedback decomposition partitions the net top-of-atmosphere radiative response to surface warming into additive partial-derivative contributions from Planck emission, water vapor, lapse rate, surface albedo, and clouds.

Let $N(T_s, q(T_s), \Gamma(T_s), \alpha(T_s), c(T_s))$ be the net downward top-of-atmosphere radiative flux as a differentiable function of surface temperature $T_s$ and state variables representing specific humidity $q$ (constrained by the [strictly increasing saturation vapor pressure law](../saturation-vapour-pressure/saturation-pressure-strict-mono.md)), tropospheric lapse rate $\Gamma$, surface albedo $\alpha$, and cloud properties $c$. Under a small effective radiative forcing $\Delta F$, the linearized radiative budget is

$$
\Delta N = \Delta F + \lambda\,\Delta T_s, \qquad \lambda = \lambda_P + \lambda_{\mathrm{wv}} + \lambda_{\mathrm{lr}} + \lambda_\alpha + \lambda_c,
$$

where $\lambda_P < 0$ is the [Planck radiative feedback parameter](planck-radiative-feedback.md) and each non-Planck feedback is defined by the chain-rule partial derivative

$$
\lambda_x = \frac{\partial N}{\partial x}\frac{dx}{dT_s}, \qquad x \in \{q, \Gamma, \alpha, c\}.
$$

The dimensionless **total climate feedback gain** $g$ is defined for $\lambda_P \neq 0$ by

$$
g = -\frac{\lambda_{\mathrm{wv}} + \lambda_{\mathrm{lr}} + \lambda_\alpha + \lambda_c}{\lambda_P} = 1 - \frac{\lambda}{\lambda_P},
$$

so that $\lambda = \lambda_P(1 - g)$, with $g > 0$ corresponding to net amplifying non-Planck feedbacks and $g < 0$ corresponding to net damping non-Planck feedbacks.

## Depends on

- [Planck radiative feedback parameter](planck-radiative-feedback.md)
- [Saturation vapour pressure strictly increases with temperature](../saturation-vapour-pressure/saturation-pressure-strict-mono.md)

## Proof depends on

None.

## Sources

- G. Roe, *Feedbacks, timescales, and seeing red*, Annu. Rev. Earth Planet. Sci. 37 (2009), 93–115, Section 2, [DOI:10.1146/annurev.earth.061008.134734](https://doi.org/10.1146/annurev.earth.061008.134734).
- B. J. Soden and I. M. Held, *An assessment of climate feedbacks in coupled ocean–atmosphere models*, J. Climate 19(14) (2006), 3354–3360, Section 2, [DOI:10.1175/JCLI3799.1](https://doi.org/10.1175/JCLI3799.1).
- S. C. Sherwood et al., *An assessment of Earth's climate sensitivity using multiple lines of evidence*, Rev. Geophys. 58(4) (2020), e2019RG000678, Section 2, [DOI:10.1029/2019RG000678](https://doi.org/10.1029/2019RG000678).
