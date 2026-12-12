# Miles–Howard stability theorem

A parallel shear flow of an inviscid, non-diffusive, stably stratified Boussinesq fluid has no exponentially growing normal modes if the local Richardson number is at least one quarter everywhere.

## Statement

Let $z_1<z_2$ be real numbers. Consider a steady parallel flow with horizontal velocity profile $U\in C^2([z_1,z_2];\mathbb{R})$ of an inviscid, non-diffusive Boussinesq fluid between rigid horizontal plates at $z=z_1$ and $z=z_2$, with basic density $\bar\rho\in C^1([z_1,z_2])$, reference density $\rho_0>0$, gravitational acceleration $g>0$ and squared buoyancy frequency $N^2=-(g/\rho_0)\,d\bar\rho/dz\in C([z_1,z_2];\mathbb{R})$. A two-dimensional normal mode has perturbation streamfunction $\operatorname{Re}[\phi(z)e^{ik(x-ct)}]$ with wavenumber $k>0$, complex phase speed $c=c_r+ic_i$ and amplitude $\phi\in C^2([z_1,z_2];\mathbb{C})$ satisfying the Taylor–Goldstein problem

$$
(U-c)\left(\phi''-k^2\phi\right)-U''\phi+\frac{N^2}{U-c}\,\phi=0\quad\text{on }[z_1,z_2],\qquad\phi(z_1)=\phi(z_2)=0.
$$

When $c_i\neq0$ the function $U-c$ has no zeros, so the equation is regular; the mode grows exponentially in time exactly when $c_i>0$, with growth rate $kc_i$.

Assume the Miles–Howard condition

$$
N(z)^2\ge\frac{1}{4}\,U'(z)^2\quad\text{for all }z\in[z_1,z_2],
$$

that is, $N^2\ge0$ everywhere and the local Richardson number $\mathrm{Ri}(z)=N(z)^2/U'(z)^2$ satisfies $\mathrm{Ri}(z)\ge1/4$ wherever $U'(z)\neq0$. Then for every $k>0$ and every $c\in\mathbb{C}$ with $c_i\neq0$, the only solution $\phi\in C^2([z_1,z_2];\mathbb{C})$ of the Taylor–Goldstein problem is $\phi\equiv0$. Hence the flow has no exponentially growing normal mode: it is linearly stable in the normal-mode sense.

Howard's proof substitutes $\phi=(U-c)^{1/2}G$, multiplies by $\bar G$ and integrates by parts; the imaginary part of the resulting identity is

$$
c_i\left[\int_{z_1}^{z_2}\left(|G'|^2+k^2|G|^2\right)dz+\int_{z_1}^{z_2}\frac{N^2-\frac{1}{4}U'^2}{|U-c|^2}\,|G|^2\,dz\right]=0,
$$

and the bracket is positive unless $G\equiv0$.

## Depends on

- [Sign of the squared buoyancy frequency in a stratified fluid](../buoyancy-frequency-of-a-stratified-ocean/brunt-vaisala-sq-sign-ocean.md)
- [Rayleigh's inflection-point criterion](../../../Physics/fluid-mechanics/rotational-fluid-motion/rayleigh-s-inflection-point-criterion.md)

## Proof depends on

None.

## Sources

- J. W. Miles, *On the stability of heterogeneous shear flows*, Journal of Fluid Mechanics 10 (1961).
- L. N. Howard, *Note on a paper of John W. Miles*, Journal of Fluid Mechanics 10 (1961).
- G. I. Taylor, *Effect of variation in density on the stability of superposed streams of fluid*, Proceedings of the Royal Society of London, Series A 132 (1931).
- S. Goldstein, *On the stability of superposed streams of fluids of different densities*, Proceedings of the Royal Society of London, Series A 132 (1931).
- P. G. Drazin and W. H. Reid, *Hydrodynamic Stability*, 2nd ed., Cambridge University Press (2004).
