# Levich Rotating-Disk Limiting Current and Koutecký–Levich Separation

At a rotating disk electrode the von Kármán flow makes the diffusion layer uniform, giving a mass-transport-limited current proportional to the square root of the rotation rate; with first-order surface kinetics the reciprocal current is the sum of kinetic and Levich reciprocals.

Let an infinite planar disk electrode of area $A>0$ rotate with angular velocity $\omega>0$ (rad/s) in a Newtonian electrolyte of kinematic viscosity $\nu>0$, carrying a reactant of diffusion coefficient $D>0$ and bulk concentration $c^*>0$, consumed by an $n$-electron reaction. In the steady von Kármán similarity flow the axial velocity is $v_z(z)=-a\,\omega^{3/2}\nu^{-1/2}z^2+O(z^3)$ as $z\to0^+$, with $a\approx0.51023$. Assume the steady convective-diffusion equation $v_z\,dc/dz=D\,d^2c/dz^2$ with $v_z$ replaced by its leading term (the high-Schmidt-number limit $\nu/D\to\infty$), $c(0)=c_s$ and $c(z)\to c^*$ as $z\to\infty$.

1. (Levich.) The solution depends on $z$ only (uniform accessibility), the surface flux is $D\,c'(0)=(c^*-c_s)/\delta$ with

    $$
    \delta=\Gamma\!\left(\tfrac43\right)\left(\frac{3D\nu^{1/2}}{a\,\omega^{3/2}}\right)^{1/3},
    $$

    and for $c_s=0$ the limiting current is

    $$
    i_L=\frac{(a/3)^{1/3}}{\Gamma(4/3)}\,nFAD^{2/3}\nu^{-1/6}\omega^{1/2}c^*\approx0.620\,nFAD^{2/3}\nu^{-1/6}\omega^{1/2}c^*.
    $$

2. (Koutecký–Levich.) If the surface reaction is first order, $i=nFAk\,c_s$ with rate constant $k>0$ depending on potential but not on $\omega$, and the kinetic current is $i_k=nFAkc^*$, then

$$
\frac{1}{i}=\frac{1}{i_k}+\frac{1}{i_L},
$$

so at fixed potential $1/i$ is an affine function of $\omega^{-1/2}$ with intercept $1/i_k$.

## Context

The Levich equation and the Koutecký–Levich construction are the standard tools of hydrodynamic voltammetry, used to measure diffusion coefficients and to separate intrinsic kinetic currents from mass transport.

## Depends on

None.

## Proof depends on

None.

## Expansion

The von Kármán ansatz reduces the Navier–Stokes equations to an ODE system whose solution has $v_z$ independent of radius, so the concentration field depends only on $z$. With $v_z=-b z^2$, $b=a\omega^{3/2}\nu^{-1/2}$, the ODE $Dc''+bz^2c'=0$ integrates to $c'(z)=c'(0)\exp(-bz^3/(3D))$, and imposing $c(\infty)-c(0)=c^*-c_s$ gives $c'(0)\int_0^\infty e^{-bz^3/(3D)}dz=c^*-c_s$; the integral equals $\Gamma(4/3)(3D/b)^{1/3}$, which is $\delta$. The current $nFAD\,c'(0)$ then yields the Levich formula, and $(a/3)^{1/3}/\Gamma(4/3)\approx0.6204$. For the Koutecký–Levich relation, the flux balance $i=i_L(1-c_s/c^*)=nFAkc_s$ gives $c_s$ and, after eliminating it, the reciprocal sum. Prerequisites: existence and the small-$z$ expansion of the von Kármán similarity solution (including the numerical constant $a$), and a justification of the leading-order boundary-layer reduction as $\nu/D\to\infty$.

## Sources

- [J. Masa, C. Batchelor-McAuley, W. Schuhmann and R. G. Compton, Koutecký–Levich analysis applied to nanoparticle modified rotating disk electrodes, Nano Res. 7 (2014), 71–78 (reviewing V. G. Levich, Physicochemical Hydrodynamics, Prentice-Hall, 1962, Ch. II)](https://doi.org/10.1007/s12274-013-0372-0)
