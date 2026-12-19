# Radiative kernels and linear feedback decomposition

A radiative kernel is defined as the derivative of top-of-atmosphere net radiation with respect to one climate state variable in each model layer, computed in a fixed base climate; contracting kernels with simulated state changes splits the radiative response into per-variable radiative changes plus a residual, which defines the linear feedback decomposition.

Let the climate state be a finite-dimensional vector $\mathbf{x} = (x_1, \dots, x_J) \in \mathbb{R}^{n}$ whose components are either scalars (surface temperature, surface albedo) or layer vectors on a fixed vertical discretization (temperature or the logarithm of specific humidity in each of $L$ layers, with pressure thicknesses $\Delta p_\ell > 0$). Let $N(\mathbf{x}, a)$ be the global-mean net downward top-of-atmosphere flux ($\mathrm{W\,m^{-2}}$) for external agent $a$, as in the [radiative forcing](radiative-forcing-instantaneous-adjusted-and-effective.md) definitions, differentiable in $\mathbf{x}$.

**Definition (radiative kernel).** For a base state $(\mathbf{x}_0, a)$, the radiative kernel of a scalar component $x_j$ is $K_j = \partial N/\partial x_j(\mathbf{x}_0, a)$, and for a layer component it is the vector of layer derivatives $K_{j,\ell} = \partial N/\partial x_{j,\ell}(\mathbf{x}_0, a)$, often tabulated per unit pressure thickness as $K_{j,\ell}/\Delta p_\ell$. The standard (unforced) kernels use $a = a_0$; forced-base kernels use $a = a_1$. In practice kernels are computed by partial radiative perturbation: rerun the radiation code with one layer of one variable incremented by a small amount (for example $1\,\mathrm{K}$ in temperature, or the humidity change corresponding to $1\,\mathrm{K}$ of warming at fixed relative humidity), all else held at $\mathbf{x}_0$, and divide the flux change by the increment.

**Definition (kernel decomposition).** With instantaneous forcing $F_{\mathrm{i}} = N(\mathbf{x}_0, a_1) - N(\mathbf{x}_0, a_0)$ and state change $\Delta\mathbf{x} = \mathbf{x}_1 - \mathbf{x}_0$, the radiative change attributed to component $j$ is $R_j = \sum_\ell K_{j,\ell}\,\Delta x_{j,\ell}$ (or $K_j\,\Delta x_j$ for a scalar), and the residual $\Delta N_{\mathrm{res}}$ is defined by

$$
\Delta N = N(\mathbf{x}_1, a_1) - N(\mathbf{x}_0, a_0) = F_{\mathrm{i}} + \sum_{j=1}^{J} R_j + \Delta N_{\mathrm{res}} .
$$

When $\Delta\mathbf{x}$ is the temperature-mediated response to a global-mean surface warming $\Delta T_s \ne 0$ (rapid adjustments removed), $\lambda_j = R_j/\Delta T_s$ is the feedback parameter of component $j$, consistent with the chain-rule feedbacks of the [linear climate feedback decomposition](../../radiative-convective-equilibrium/linear-climate-feedback-decomposition.md); applied to rapid adjustments at fixed $T_s$, the same contraction gives the adjustment terms of the effective forcing instead.

Size of the residual: with forced-base kernels and $N(\cdot, a_1)$ twice differentiable with second derivative bounded by $K_2$ on the segment from $\mathbf{x}_0$ to $\mathbf{x}_1$, $|\Delta N_{\mathrm{res}}| \le \tfrac{1}{2}K_2\lVert\Delta\mathbf{x}\rVert^2$. With unforced kernels the residual also contains the cross term $\sum_j\bigl(\partial_{x_j}N(\mathbf{x}_0, a_1) - \partial_{x_j}N(\mathbf{x}_0, a_0)\bigr)\cdot\Delta x_j$, which, for agents in a normed space and a mixed derivative $\partial_a\partial_{\mathbf{x}}N$ bounded by $K_{12}$ along the segment from $a_0$ to $a_1$ at $\mathbf{x}_0$, is at most $K_{12}\,\lVert a_1 - a_0\rVert\,\lVert\Delta\mathbf{x}\rVert$ in absolute value, and need not be small relative to the other terms.

Conventions: the Planck response is the temperature kernel applied to a vertically uniform warming equal to $\Delta T_s$, and the lapse-rate response is the remainder of the temperature term. Clouds are strongly nonlinear in $N$, so cloud feedback is normally obtained by correcting the change in cloud radiative effect for cloud masking of the clear-sky kernels rather than by a cloud kernel, as described by Soden and co-authors. A small $|\Delta N_{\mathrm{res}}|$ relative to the individual terms is the diagnostic that the linear decomposition is adequate.

## Depends on

- [Linear climate feedback decomposition and feedback gain](../../radiative-convective-equilibrium/linear-climate-feedback-decomposition.md)
- [Instantaneous, stratospheric-adjusted, and effective radiative forcing](radiative-forcing-instantaneous-adjusted-and-effective.md)

## Proof depends on

None.

## Sources

- B. J. Soden, I. M. Held, R. Colman, K. M. Shell, J. T. Kiehl, and C. A. Shields, Quantifying Climate Feedbacks Using Radiative Kernels, J. Climate 21 (2008), 3504–3520, [DOI:10.1175/2007JCLI2110.1](https://doi.org/10.1175/2007JCLI2110.1)
- K. M. Shell, J. T. Kiehl, and C. A. Shields, Using the Radiative Kernel Technique to Calculate Climate Feedbacks in NCAR's Community Atmospheric Model, J. Climate 21 (2008), 2269–2282, [DOI:10.1175/2007JCLI2044.1](https://doi.org/10.1175/2007JCLI2044.1)
