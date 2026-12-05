# Linearized acoustic wave equation, Helmholtz equation and characteristic impedance

Linearizing the isentropic compressible Euler equations about a quiescent fluid $(\rho_0, p_0, c_0)$ yields the scalar acoustic wave equation $\partial_{tt} p' = c_0^2\Delta p'$, the time-harmonic Helmholtz equation $(\Delta + k^2)p = -f$, and plane-wave impedance $Z_0 = \rho_0 c_0$.

Let $\rho_0 > 0$, $p_0 > 0$, and adiabatic sound speed $c_0 = \sqrt{(\partial p/\partial\rho)_s|_0} > 0$ characterize a uniform quiescent inviscid fluid on an open domain $\Omega \subseteq \mathbb{R}^3$. Expanding density $\rho = \rho_0 + \rho'$, pressure $p = p_0 + p'$, and velocity $\mathbf{u} = \mathbf{u}'$ to first order in small perturbations about rest (dropping quadratic convective and nonlinear state terms) gives the **linearized acoustic equations**:

$$
\frac{\partial\rho'}{\partial t} + \rho_0\nabla\cdot\mathbf{u}' = q_m, \qquad \rho_0\frac{\partial\mathbf{u}'}{\partial t} + \nabla p' = \mathbf{f}_v, \qquad p' = c_0^2\rho',
$$

where $q_m$ is a volumetric mass-injection source and $\mathbf{f}_v$ is a body-force density. Eliminating $\mathbf{u}'$ and $\rho'$ produces the **inhomogeneous acoustic wave equation**

$$
\frac{1}{c_0^2}\frac{\partial^2 p'}{\partial t^2} - \Delta p' = \frac{\partial q_m}{\partial t} - \nabla\cdot\mathbf{f}_v.
$$

For time-harmonic fields $p'(\mathbf{x}, t) = \operatorname{Re}(p(\mathbf{x})e^{-i\omega t})$ at angular frequency $\omega > 0$ with acoustic wavenumber $k = \omega/c_0 > 0$, this reduces to the **time-harmonic Helmholtz equation**

$$
\Delta p(\mathbf{x}) + k^2 p(\mathbf{x}) = -f(\mathbf{x}), \qquad f = -i\omega\hat q_m - \nabla\cdot\hat{\mathbf{f}}_v.
$$

For a source-free harmonic plane wave $p(\mathbf{x}) = p_a e^{ik\hat{\mathbf{n}}\cdot\mathbf{x}}$, the linearized momentum equation gives particle velocity $\hat{\mathbf{u}} = \frac{p}{\rho_0 c_0}\hat{\mathbf{n}}$, defining the **specific acoustic impedance** $Z_0 = \rho_0 c_0 > 0$ and time-averaged acoustic intensity $\mathbf{I} = \frac{|p_a|^2}{2\rho_0 c_0}\hat{\mathbf{n}}$.

## Context

Continuum acoustic foundation connecting compressible gas dynamics to time-harmonic radiation, scattering, and Green's-function boundary integrals.

## Depends on

- [Speed of sound in an ideal gas](../sound-in-gases/speed-of-sound-in-an-ideal-gas.md)
- [The travelling wave A cos(kx − ckt) solves the wave equation](../travelling-wave-solutions-of-the-wave-equation/wave-travelling-solves.md)

## Proof depends on

None.

## Expansion

Take $\partial_t$ of continuity $\partial_t(p'/c_0^2) + \rho_0\nabla\cdot\mathbf{u}' = q_m$ and subtract the divergence of linearized momentum $\rho_0\partial_t\mathbf{u}' + \nabla p' = \mathbf{f}_v$ to eliminate $\mathbf{u}'$. Substitute $e^{-i\omega t}$ time dependence for the Helmholtz equation and compute $\frac{1}{2}\operatorname{Re}(p\overline{\hat{\mathbf{u}}})$ for the plane-wave intensity.

## Sources

- A. D. Pierce, *Acoustics: An Introduction to Its Physical Principles and Applications*, 3rd ed. (Springer, 2019), Chapter 1, Sections 1-5 to 1-11, [doi.org](https://doi.org/10.1007/978-3-030-11214-1).
- L. D. Landau and E. M. Lifshitz, *Fluid Mechanics*, 2nd ed. (Pergamon Press, 1987), Sections 64–65, pp. 251–258.
