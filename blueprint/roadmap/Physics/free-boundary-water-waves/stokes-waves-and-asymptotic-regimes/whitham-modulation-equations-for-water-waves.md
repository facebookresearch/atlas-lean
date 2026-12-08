# Whitham modulation equations for nonlinear water waves

Whitham's averaged-Lagrangian modulation theory governs slow space-time variations of wavenumber, frequency, amplitude, mean depth, and mean flow along a periodic Stokes wavetrain via Euler–Lagrange conservation laws of the phase-averaged action.

Let $\mathcal{L}(\omega, k, a, \bar{h}, \beta, \gamma)$ denote the phase-averaged water-wave Lagrangian density over one period $\vartheta \in [0, 2\pi)$ of a periodic traveling Stokes wavetrain with slowly varying local phase $\theta(X, T)$ ($k = \partial_X \theta$, $\omega = -\partial_T \theta$), amplitude $a(X, T)$, mean depth $\bar{h}(X, T)$, and pseudo-phase $\phi(X, T)$ generating the mean horizontal velocity $\beta = \partial_X \phi$ and mean Bernoulli head $\gamma = -\partial_T \phi$. The **Whitham modulation equations** in slow coordinates $(X, T)$ are the compatibility conditions and Euler–Lagrange equations of $\iint \mathcal{L} \, dX \, dT$:

$$
\frac{\partial k}{\partial T} + \frac{\partial \omega}{\partial X} = 0, \qquad \frac{\partial \beta}{\partial T} + \frac{\partial \gamma}{\partial X} = 0,
$$

$$
\frac{\partial}{\partial T}\left( \frac{\partial \mathcal{L}}{\partial \omega} \right) - \frac{\partial}{\partial X}\left( \frac{\partial \mathcal{L}}{\partial k} \right) = 0, \qquad \frac{\partial}{\partial T}\left( \frac{\partial \mathcal{L}}{\partial \gamma} \right) - \frac{\partial}{\partial X}\left( \frac{\partial \mathcal{L}}{\partial \beta} \right) = 0,
$$

together with the algebraic stationarity relations $\frac{\partial \mathcal{L}}{\partial a} = 0$ and $\frac{\partial \mathcal{L}}{\partial \bar{h}} = 0$.

## Remarks

In the weakly nonlinear limit, the characteristic speeds of the Whitham modulation system are real (hyperbolic) for $k\bar{h} < k_c h \approx 1.363$ and complex conjugate (elliptic) for $k\bar{h} > k_c h$, matching the Benjamin–Feir modulational instability boundary (Whitham 1974, Section 16.9).

## Depends on

- [Periodic traveling Stokes waves](periodic-traveling-stokes-waves.md)
- [Benjamin–Feir modulational instability threshold for finite-depth Stokes waves](benjamin-feir-modulational-instability-threshold.md)

## Proof depends on

None.

## Sources

- G. B. Whitham, *Linear and Nonlinear Waves*, Wiley-Interscience (1974; repr. 1999), Chapters 14 and 16, Sections 14.2, 16.7, and 16.9, [DOI:10.1002/9781118032954](https://doi.org/10.1002/9781118032954).
