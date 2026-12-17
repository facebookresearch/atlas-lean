# Two-channel split-window sea-surface temperature retrieval

For two infrared window channels over a black sea surface, with linearized Planck brightness temperatures, a common effective air temperature and water-vapor optical depths $\tau_2 > \tau_1 > 0$, the estimator $T_{B1} + \frac{\tau_1}{\tau_2 - \tau_1}(T_{B1} - T_{B2})$ removes the attenuation bias exactly to first order in optical depth.

**Setting.** Two channels $i = 1, 2$ in the thermal infrared window view the sea surface at nadir. Assume:

- the surface is a blackbody at temperature $T_s > 0$ (the true sea-surface emissivity is about $0.99$; this page neglects the departure);
- the atmosphere is nonscattering and acts in both channels as an absorbing layer of a common effective temperature $T_a > 0$, with nadir optical depths $0 < \tau_1 < \tau_2$ caused by water vapor;
- over the temperature range involved the Planck function of each channel is replaced by its linearization about a common reference temperature, so brightness temperatures combine linearly like radiances.

By the [weighting-function normalization](nadir-satellite-radiance-weighting-function.md), an isothermal absorbing layer contributes $B_i(T_a)(1 - e^{-\tau_i})$ and the surface $B_i(T_s)\,e^{-\tau_i}$, so under linearized Planck functions the brightness temperatures are

$$
T_{Bi} = T_s\,e^{-\tau_i} + T_a\,\bigl(1 - e^{-\tau_i}\bigr), \qquad i = 1, 2 .
$$

Write $\Delta = T_s - T_a$.

**Theorem.**

**1. Exact coefficient in the isothermal model.** $T_s - T_{Bi} = (1 - e^{-\tau_i})\,\Delta$, and for every $T_s$ and $T_a$

$$
T_s = T_{B1} + \gamma\,(T_{B1} - T_{B2}), \qquad \gamma = \frac{1 - e^{-\tau_1}}{e^{-\tau_1} - e^{-\tau_2}} > 0 ,
$$

where the denominator is positive because $\tau_2 > \tau_1$. This $\gamma$ is not a function of the ratio $\tau_1/\tau_2$ alone: for $\tau_2 = 2\tau_1$ it equals $e^{\tau_1}$.

**2. First-order split-window estimator.** If the transmittances are replaced by $1 - \tau_i$, then $T_{Bi} = T_s - \tau_i \Delta$, and

$$
\hat T_s = T_{B1} + \frac{\tau_1}{\tau_2 - \tau_1}\,\bigl(T_{B1} - T_{B2}\bigr)
$$

equals $T_s$ for every $T_s$, $T_a$ and every water-vapor amount that scales $\tau_1$ and $\tau_2$ in fixed ratio; the first-order coefficient depends only on that ratio.

**3. Error of the first-order estimator in the isothermal model.** Along any path $\tau_2 \to 0$ with $\tau_1/\tau_2 \in (0, 1)$ fixed,

$$
\hat T_s - T_s = -\frac{\tau_1 \tau_2}{2}\,\Delta + O\bigl(\tau_2^3\,|\Delta|\bigr) .
$$

**Proof.** (1) Subtracting the two brightness temperatures gives $T_{B1} - T_{B2} = (e^{-\tau_1} - e^{-\tau_2})\Delta$, which determines $\Delta$; then $T_s = T_{B1} + (1 - e^{-\tau_1})\Delta$. For $\tau_2 = 2\tau_1$ the denominator factors as $e^{-\tau_1}(1 - e^{-\tau_1})$. (2) The same algebra with $1 - e^{-\tau_i}$ replaced by $\tau_i$. (3) Insert the exact model into $\hat T_s$: the error is $\Delta\bigl[-(1 - e^{-\tau_1}) + \frac{\tau_1}{\tau_2 - \tau_1}(e^{-\tau_1} - e^{-\tau_2})\bigr]$; expanding both exponentials to second order, the first-order terms cancel and the second-order terms leave $-\tau_1\tau_2/2$.

**Remarks.** Operational split-window coefficients are fitted by regression and include view-angle and emissivity terms that this idealized model omits.

## Depends on

- [Nadir satellite thermal radiance weighting function and convex normalization](nadir-satellite-radiance-weighting-function.md)

## Proof depends on

- [Nadir satellite thermal radiance weighting function and convex normalization](nadir-satellite-radiance-weighting-function.md)

## Sources

- L. M. McMillin, Estimation of sea surface temperatures from two infrared window measurements with different absorption, J. Geophys. Res. 80 (1975), 5113–5117, [DOI:10.1029/JC080i036p05113](https://doi.org/10.1029/JC080i036p05113) (the two-channel estimator)
- G. W. Petty, A First Course in Atmospheric Radiation, 2nd ed., Sundog Publishing (2006), Sections 8.1–8.2 (background nonscattering radiative transfer only)
