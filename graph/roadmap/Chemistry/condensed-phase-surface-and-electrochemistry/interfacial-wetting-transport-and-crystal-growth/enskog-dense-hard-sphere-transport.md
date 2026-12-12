# Enskog Dense Hard-Sphere Transport Coefficients

Enskog's kinetic equation for dense hard spheres adds collisional transfer and the contact value $\chi$ of the pair correlation to Boltzmann's theory; its Chapman–Enskog solution gives closed transport formulas such as self-diffusion $D_E=D_0/\chi$.

Let a fluid of identical hard spheres of diameter $\sigma>0$ and mass $m>0$ have number density $n>0$ and temperature $T>0$, and let $\chi=g(\sigma^+)\ge1$ be the contact value of the equilibrium pair correlation function at that density. Set $b'=2\pi\sigma^3/3$, so that $b'n$ is four times the packing fraction. The Enskog equation is the Boltzmann equation for hard spheres in which the two colliding particles are evaluated at their actual centers, a distance $\sigma$ apart, and the collision frequency is multiplied by the local contact value $\chi$. Let $D_0$, $\eta_0$ and $\lambda_0$ denote the dilute-gas self-diffusion coefficient, shear viscosity and thermal conductivity of the same hard spheres at the same temperature, at density $n$ for $D_0$ (so $nD_0$ is density independent). Then the first-order Chapman–Enskog (Navier–Stokes level) solution of the Enskog equation, evaluated in the standard Sonine-polynomial approximation, gives

$$
D_E=\frac{D_0}{\chi},\qquad \eta_E=\eta_0\left[\frac{1}{\chi}+\frac45\,b'n+0.7615\,(b'n)^2\chi\right],
$$

$$
\kappa_E=1.002\,\eta_0\,(b'n)^2\chi,\qquad \lambda_E=\lambda_0\left[\frac{1}{\chi}+\frac65\,b'n+0.7574\,(b'n)^2\chi\right],
$$

where $\kappa_E$ is the bulk viscosity. The terms of order $1/\chi$ are kinetic (momentum and energy carried by free flight), the terms linear in $b'n$ are mixed, and the terms of order $(b'n)^2\chi$ are purely collisional; in particular the bulk viscosity, which vanishes for a dilute monatomic gas, is entirely due to collisional transfer. In the limit $n\to0$ with $\chi\to1$ all coefficients reduce to their Boltzmann values.

## Context

Enskog theory is the first quantitative kinetic theory of dense fluids and remains the reference model for transport in hard-sphere and granular fluids, for corrections to Stokes–Einstein behavior and for calibrating molecular-dynamics transport data.

## Depends on

None.

## Proof depends on

None.

## Expansion

One expands the Enskog collision operator in gradients, because the colliding pair is displaced by $\sigma k$ with $k$ the unit apse vector, which produces a local Boltzmann-like operator scaled by $\chi$ plus collisional-transfer fluxes proportional to $b'n\chi$ times gradients. The Chapman–Enskog ansatz $f=f^{(0)}(1+\phi)$ with a local Maxwellian $f^{(0)}$ gives linear integral equations for $\phi$ identical to the dilute ones up to the factor $\chi$ and a modified source term, which yields the kinetic contributions $1/\chi$ and the mixed terms; the collisional contributions are explicit moments of $f^{(0)}$. The numerical coefficients $0.7615$, $1.002$ and $0.7574$ arise when the kinetic parts are evaluated in the Sonine approximation and expressed in units of the dilute-gas values, for example $0.7615\approx\frac{4}{25}+\frac{48}{25\pi}\cdot\frac{1}{1.016}$. Prerequisites are the hard-sphere Boltzmann collision operator and its linearization, existence and uniqueness for the linearized Chapman–Enskog integral equations, Sonine-polynomial Galerkin approximations, and the moment identities for collisional transfer.

## Sources

- [S. Chapman and T. G. Cowling, The Mathematical Theory of Non-Uniform Gases, 3rd ed., Cambridge University Press (1970), Ch. 16 (Dense Gases — Enskog Theory)](https://doi.org/10.1017/CBO9780511622724)
