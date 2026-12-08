# Surface quasi-geostrophic and alpha-SQG active scalar equations

The two-dimensional surface quasi-geostrophic (SQG) equation and its generalized $\alpha$-SQG family transport a scalar buoyancy field by an incompressible velocity field given by a fractional Riesz transform of order $-1 + 2\alpha$, interpolating continuously from 2D Euler ($\alpha = 0$) to SQG ($\alpha = 1/2$).

Let $\Omega$ be $\mathbb{R}^2$ or $\mathbb{T}^2$, let $\alpha \in [0, 1/2]$, and define the rotated gradient $\nabla^\perp := (\partial_2, -\partial_1)$ (so that $\partial_1 u_2 - \partial_2 u_1 = -\Delta\psi$ when $u = \nabla^\perp\psi$). For a scalar field $\theta : \Omega \times I \to \mathbb{R}$, the inviscid **modified (generalized) surface quasi-geostrophic ($\alpha$-SQG) active scalar equation** is

$$
\partial_t \theta + (u \cdot \nabla) \theta = 0, \qquad u = \nabla^\perp (-\Delta)^{-1 + \alpha} \theta,
$$

where $(-\Delta)^{-1 + \alpha}$ is the Fourier multiplier with symbol $|\xi|^{-2 + 2\alpha}$ (or the Dirichlet fractional inverse Laplacian on a bounded domain or half-plane).

1. **2D Euler endpoint ($\alpha = 0$):** $u = \nabla^\perp (-\Delta)^{-1} \theta$ satisfies $\partial_1 u_2 - \partial_2 u_1 = \theta$, recovering the two-dimensional incompressible Euler vorticity equation ($\theta = \omega$).
2. **Surface quasi-geostrophic endpoint ($\alpha = 1/2$):** $u = \nabla^\perp (-\Delta)^{-1/2} \theta = (-R_2 \theta, R_1 \theta)$, where $R_j$ is the planar Riesz transform with Fourier symbol $-\mathrm{i}\xi_j / |\xi|$ ($j = 1, 2$), defining the **inviscid SQG equation** of atmospheric frontogenesis.

## Remarks

Differentiating the SQG equation yields the Constantin–Majda–Tabak stretching identity $\partial_t (\nabla^\perp \theta) + (u \cdot \nabla)(\nabla^\perp \theta) = (\nabla u)(\nabla^\perp \theta)$, which mirrors the 3D Euler vortex-stretching equation with $\nabla^\perp \theta$ playing the role of 3D vorticity (Constantin, Majda, and Tabak 1994, Section 2).

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Biot–Savart law recovering velocity from vorticity](../../../../Physics/fluid-mechanics/rotational-fluid-motion/biot-savart-velocity-from-vorticity.md)

## Proof depends on

None.

## Sources

- P. Constantin, A. J. Majda, and E. Tabak, *Formation of strong fronts in the 2-D quasigeostrophic thermal active scalar*, Nonlinearity 7(6) (1994), 1495–1533, Section 2, [DOI:10.1088/0951-7715/7/6/001](https://doi.org/10.1088/0951-7715/7/6/001).
- A. Kiselev, L. Ryzhik, Y. Yao, and A. Zlatoš, *Finite time singularity for the modified SQG patch equation*, Ann. of Math. (2) 184(3) (2016), 909–948, Section 1, [DOI:10.4007/annals.2016.184.3.7](https://doi.org/10.4007/annals.2016.184.3.7).
