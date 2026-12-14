# Polar amplification ratio in a two-zone tropical–polar energy-balance model

In a two-zone linear energy-balance model with equal-area tropical and polar zones, local feedbacks and diffusive exchange, the equilibrium polar-to-tropical warming ratio under uniform forcing is explicit; it exceeds one exactly when the polar feedback is weaker and moves monotonically toward one as exchange strengthens.

Split the globe at latitude $30^\circ$ into a tropical zone and a polar zone (both hemispheres combined) of equal area, since $\sin 30^\circ = 1/2$. Let $\Delta T_t$ and $\Delta T_p$ be their surface-temperature anomalies, $C_t, C_p > 0$ their heat capacities per unit area, $\lambda_t, \lambda_p > 0$ their local climate feedback parameters (positive damping, minus the local feedbacks of the [linear climate feedback decomposition](../../radiative-convective-equilibrium/linear-climate-feedback-decomposition.md)), and $D > 0$ the exchange coefficient of anomalous [poleward energy transport](../climate-sensitivity-feedbacks-and-energy-balance/poleward-meridional-heat-transport-from-toa-radiation.md) per unit area, which is diffusive: proportional to $\Delta T_t - \Delta T_p$. Under a spatially uniform forcing $F$,

$$
C_t\,\frac{d\Delta T_t}{dt} = F - \lambda_t\,\Delta T_t - D\,(\Delta T_t - \Delta T_p), \qquad C_p\,\frac{d\Delta T_p}{dt} = F - \lambda_p\,\Delta T_p + D\,(\Delta T_t - \Delta T_p).
$$

**Theorem.** Then the system has a unique equilibrium (the equilibrium warming when $F > 0$), which is globally asymptotically stable,

$$
\Delta T_t = \frac{F(\lambda_p + 2D)}{\Delta}, \qquad \Delta T_p = \frac{F(\lambda_t + 2D)}{\Delta}, \qquad \Delta = \lambda_t\lambda_p + D(\lambda_t + \lambda_p) > 0,
$$

and for $F \ne 0$ the polar amplification ratio is

$$
\mathcal{A} = \frac{\Delta T_p}{\Delta T_t} = \frac{\lambda_t + 2D}{\lambda_p + 2D} .
$$

Hence $\mathcal{A} > 1$ if and only if $\lambda_p < \lambda_t$ (and $\mathcal{A} = 1$ iff $\lambda_p = \lambda_t$). In the limits, $\mathcal{A} \to \lambda_t/\lambda_p$ as $D \to 0^+$ (isolated zones) and $\mathcal{A} \to 1$ as $D \to \infty$; for $\lambda_p < \lambda_t$, $\mathcal{A}$ is strictly decreasing in $D$, since $d\mathcal{A}/dD = 2(\lambda_p - \lambda_t)/(\lambda_p + 2D)^2 < 0$. The global-mean warming is $\tfrac{1}{2}(\Delta T_t + \Delta T_p) = F(\lambda_t + \lambda_p + 4D)/(2\Delta)$.

Proof sketch: at equilibrium, $(\lambda_t + D)\Delta T_t - D\Delta T_p = F$ and $-D\Delta T_t + (\lambda_p + D)\Delta T_p = F$, a linear system with determinant $\Delta > 0$; Cramer's rule gives the solution. The matrix $\begin{pmatrix} \lambda_t + D & -D \\ -D & \lambda_p + D \end{pmatrix}$ is symmetric positive definite, so $\operatorname{diag}(C_t, C_p)^{-1}$ times its negative has real negative eigenvalues, which gives global asymptotic stability of the linear system.

Interpretation: weaker damping at high latitudes (from surface-albedo feedback and a bottom-heavy lapse-rate feedback) amplifies polar warming, and poleward transport spreads the anomaly and reduces the contrast. Alexeev, Langen and Bates show amplification even without sea ice, and Roe and co-authors use this kind of model to show how a local feedback changes remote warming through transport. Constant, uniform forcing and diffusive transport are idealizations. For unequal area fractions $a_t + a_p = 1$ with one conserved global exchange $K(\Delta T_t - \Delta T_p)$ divided by each zone's area fraction in its budget, the same computation replaces $2D$ in the ratio by $K(1/a_t + 1/a_p)$, consistent with $D = 2K$ for equal areas.

## Depends on

- [Linear climate feedback decomposition and feedback gain](../../radiative-convective-equilibrium/linear-climate-feedback-decomposition.md)
- [Poleward meridional energy transport from the top-of-atmosphere radiation budget](../climate-sensitivity-feedbacks-and-energy-balance/poleward-meridional-heat-transport-from-toa-radiation.md)

## Proof depends on

None.

## Sources

- V. A. Alexeev, P. L. Langen, and J. R. Bates, Polar amplification of surface warming on an aquaplanet in 'ghost forcing' experiments without sea ice feedbacks, Clim. Dyn. 24 (2005), 655–666, [DOI:10.1007/s00382-005-0018-3](https://doi.org/10.1007/s00382-005-0018-3)
- G. H. Roe, N. Feldl, K. C. Armour, Y.-T. Hwang, and D. M. W. Frierson, The remote impacts of climate feedbacks on regional climate predictability, Nature Geosci. 8 (2015), 135–139, [DOI:10.1038/ngeo2346](https://doi.org/10.1038/ngeo2346)
