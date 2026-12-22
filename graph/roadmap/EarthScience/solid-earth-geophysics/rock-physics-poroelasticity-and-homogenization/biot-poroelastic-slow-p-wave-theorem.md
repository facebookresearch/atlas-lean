# Biot poroelastic waves and the slow P-wave

A fluid-saturated porous solid carries two distinct compressional waves and one shear wave. The second, slow P-wave travels without loss when there is no viscous coupling and becomes diffusive at low frequency when viscous coupling is present.

Let a homogeneous isotropic porous solid of porosity $\phi\in(0,1)$ be saturated by a fluid of density $\rho_f>0$. Let $u$ be the solid displacement and $w=\phi(U-u)$ the relative fluid displacement, where $U$ is the fluid displacement. Let $\rho=(1-\phi)\rho_s+\phi\rho_f$ be the bulk density, $m=\mathcal T\rho_f/\phi$ with tortuosity $\mathcal T\ge1$, $\eta\ge0$ the fluid viscosity and $\kappa>0$ the permeability. With frame shear modulus $\mu>0$, Biot–Willis coefficient $\alpha$ and Biot modulus $M$ as in Gassmann's theorem, put

$$H=K_{\mathrm{dry}}+\alpha^2M+\tfrac43\mu,\qquad C=\alpha M.$$

Biot's equations are

$$\rho\,\ddot u+\rho_f\,\ddot w=(H-\mu)\nabla(\nabla\cdot u)+\mu\nabla^2u+C\nabla(\nabla\cdot w),$$

$$\rho_f\,\ddot u+m\,\ddot w+\frac{\eta}{\kappa}\dot w=C\nabla(\nabla\cdot u)+M\nabla(\nabla\cdot w).$$

Assume the stiffness matrix $A=\begin{pmatrix}H&C\\C&M\end{pmatrix}$ and the inertia matrix $B=\begin{pmatrix}\rho&\rho_f\\\rho_f&m\end{pmatrix}$ are positive definite.

1. (Lossless case $\eta=0$) Plane waves $e^{i(kx-\omega t)}$ with real $k,\omega\ne0$ exist exactly for the following speeds $v=\omega/k$. The first is one shear wave with $v_S^2=\mu/(\rho-\rho_f^2/m)$. The others are the compressional waves whose $v^2$ are the roots of

    $$\det(A-v^2B)=(\rho m-\rho_f^2)v^4-(Hm+M\rho-2C\rho_f)v^2+(HM-C^2)=0.$$

    These roots are the generalized eigenvalues of the pencil $(A,B)$. They are real and positive, $v_{\mathrm{fast}}^2\ge v_{\mathrm{slow}}^2>0$, and they are distinct unless $A$ is a scalar multiple of $B$. Hence there are two compressional waves, the fast wave and the slow wave.

2. (Low-frequency limit with viscous coupling, $\eta>0$) As $\omega\to0$, the fast wave speed tends to $\sqrt{H/\rho}$, which is the Gassmann saturated P-wave speed. The slow wave becomes a diffusion mode: its wavenumber satisfies $k^2\sim i\omega/D$ with a real diffusivity $D>0$ proportional to $\kappa/\eta$, so it is critically damped within about one wavelength.

## Depends on

- [Gassmann's poroelastic fluid-substitution theorem](gassmann-poroelastic-fluid-substitution.md)
- [Helmholtz P- and S-wave decomposition in elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md)
- [Existence and uniqueness for the nonsingular finite Biot rate system](../../hydrology-and-surface-processes/part-02/discretized-biot-consolidation/biot-exists-unique.md)

## Proof depends on

- [Helmholtz P- and S-wave decomposition in elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/helmholtz-p-and-s-wave-decomposition-in-elastodynamics.md)
- [Gassmann's poroelastic fluid-substitution theorem](gassmann-poroelastic-fluid-substitution.md)

## Sources

- M. A. Biot, Theory of propagation of elastic waves in a fluid-saturated porous solid. I. Low-frequency range, *Journal of the Acoustical Society of America* 28 (1956), pp. 168–178, [DOI:10.1121/1.1908239](https://doi.org/10.1121/1.1908239), credited for Biot's equations and items 1 and 2, as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272 (not read; unverified).
- M. A. Biot, Theory of propagation of elastic waves in a fluid-saturated porous solid. II. Higher frequency range, *Journal of the Acoustical Society of America* 28 (1956), pp. 179–191, [DOI:10.1121/1.1908241](https://doi.org/10.1121/1.1908241), credited for the high-frequency propagating fast and slow P waves in item 1, as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §6.1, pp. 266–272, for items 1 and 2 (not read; unverified).
