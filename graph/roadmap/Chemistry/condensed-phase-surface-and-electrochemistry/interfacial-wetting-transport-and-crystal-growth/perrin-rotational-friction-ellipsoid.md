# Stokes–Einstein–Debye Rotational Diffusion and Perrin Friction Factors

A sphere of radius $a$ rotating in Stokes flow has rotational friction $8\pi\eta a^3$, hence rotational diffusivity $D_r=k_BT/(8\pi\eta a^3)$ and dipole relaxation time $1/(2D_r)$; Perrin's closed forms extend these friction coefficients to ellipsoids and spheroids.

Let a rigid body $B$ be immersed in an unbounded incompressible Newtonian fluid of viscosity $\eta>0$ at rest at infinity, with steady Stokes equations $\eta\nabla^2u=\nabla p$, $\nabla\cdot u=0$ outside $B$, no-slip on $\partial B$, and $u\to0$ at infinity. For an ellipsoid with semi-axes $a_1,a_2,a_3>0$ along principal axes $e_1,e_2,e_3$, set $\Delta(s)=\sqrt{(a_1^2+s)(a_2^2+s)(a_3^2+s)}$ and

$$
\chi_0=\int_0^\infty\frac{ds}{\Delta(s)},\qquad P_i=\int_0^\infty\frac{ds}{(a_i^2+s)\Delta(s)} .
$$

Then translation with velocity $Ue_i$ is resisted by the force $-\zeta_{t,i}Ue_i$ and rotation with angular velocity $\Omega e_1$ by the torque $-\zeta_{r,1}\Omega e_1$, where

$$
\zeta_{t,i}=\frac{16\pi\eta}{\chi_0+a_i^2P_i},\qquad \zeta_{r,1}=\frac{16\pi\eta\,(a_2^2+a_3^2)}{3\,(a_2^2P_2+a_3^2P_3)},
$$

and cyclically for $\zeta_{r,2},\zeta_{r,3}$. For a sphere, $a_1=a_2=a_3=a$, these reduce to $\zeta_t=6\pi\eta a$ and $\zeta_r=8\pi\eta a^3$. For a prolate spheroid $a_1=a>b=a_2=a_3$ the orientation-averaged translational friction $3/(\sum_i1/\zeta_{t,i})$ equals $6\pi\eta\sqrt{a^2-b^2}/\ln\big((a+\sqrt{a^2-b^2})/b\big)$, which tends to $6\pi\eta b$ as $a\to b$.

With the Einstein relation $D_r=k_BT/\zeta_r$ at temperature $T$, the orientation $n(t)\in S^2$ of a Brownian sphere obeys the rotational diffusion equation $\partial_tf=D_r\nabla_{S^2}^2f$, and

$$
\langle n(0)\cdot n(t)\rangle=e^{-2D_rt},\qquad \tau_D=\frac{1}{2D_r}=\frac{4\pi\eta a^3}{k_BT}.
$$

## Context

These friction laws underlie the interpretation of dielectric relaxation, fluorescence anisotropy, NMR relaxation and light scattering in terms of molecular size and shape, and are the standard hydrodynamic model for rotational dynamics of solutes and macromolecules.

## Depends on

None.

## Proof depends on

None.

## Expansion

The ellipsoid problem is solved by Oberbeck's and Jeffery's ellipsoidal-harmonic representations: the velocity is built from derivatives of the ellipsoidal potentials $\int_\lambda^\infty ds/\Delta(s)$ and $\int_\lambda^\infty ds/((a_i^2+s)\Delta(s))$, with $\lambda$ the ellipsoidal coordinate, the coefficients fixed by the no-slip condition, and the force and torque read off from the far-field Stokeslet and rotlet strengths. The sphere values follow from $\chi_0=2/a$ and $P_i=2/(3a^3)$, and the prolate formula from elementary evaluation of the integrals. The correlation function follows because $n\cdot e$ is an $l=1$ spherical harmonic, an eigenfunction of the Laplace–Beltrami operator on $S^2$ with eigenvalue $-2$. Prerequisites are uniqueness for the exterior Stokes problem, ellipsoidal coordinates and their potentials, the force and torque from far-field asymptotics, and the Smoluchowski rotational diffusion equation with the Einstein relation.

## Sources

- [F. Perrin, Mouvement brownien d'un ellipsoïde (I). Dispersion diélectrique pour des molécules ellipsoïdales, J. Phys. Radium 5 (1934) 497–511](https://doi.org/10.1051/jphysrad:01934005010049700)
