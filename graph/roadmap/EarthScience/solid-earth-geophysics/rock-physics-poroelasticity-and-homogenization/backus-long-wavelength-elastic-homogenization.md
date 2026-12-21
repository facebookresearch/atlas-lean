# Backus long-wavelength elastic homogenization

At wavelengths much longer than the layer thickness, a finely layered stack of isotropic elastic layers behaves as a homogeneous transversely isotropic medium whose five stiffnesses are explicit thickness averages.

Let $\lambda(\zeta)$, $\mu(\zeta)$ and $\rho(\zeta)$ be bounded measurable functions of one variable, periodic with period $1$, with $\mu\ge\mu_*>0$, $\lambda+\frac23\mu\ge\kappa_*>0$ and $\rho\ge\rho_*>0$. Write $\langle g\rangle=\int_0^1g(\zeta)\,d\zeta$ for the thickness average. For $\epsilon>0$, consider the isotropic layered medium with properties $\lambda(z/\epsilon)$, $\mu(z/\epsilon)$, $\rho(z/\epsilon)$, where the layering normal is the $z$-axis. Define, in Voigt notation with $3=z$,

$$C_{33}=\Big\langle\frac{1}{\lambda+2\mu}\Big\rangle^{-1},\qquad C_{13}=\Big\langle\frac{\lambda}{\lambda+2\mu}\Big\rangle C_{33},\qquad C_{44}=\Big\langle\frac1\mu\Big\rangle^{-1},\qquad C_{66}=\langle\mu\rangle,$$

$$C_{11}=\Big\langle\frac{4\mu(\lambda+\mu)}{\lambda+2\mu}\Big\rangle+\Big\langle\frac{\lambda}{\lambda+2\mu}\Big\rangle^2C_{33},\qquad C_{12}=C_{11}-2C_{66},\qquad \bar\rho=\langle\rho\rangle.$$

Then:

1. The constants define a transversely isotropic stiffness tensor $C^{\mathrm{eff}}$ with symmetry axis $z$, and it is positive definite on symmetric matrices.

2. (Homogenization) Let $\Omega\subset\mathbb{R}^3$ be a bounded Lipschitz domain, let $f\in L^2(\Omega\times(0,T))^3$, and let $u^\epsilon$ be the weak solution of the layered elastodynamic system with zero initial data and a clamped boundary. Then $u^\epsilon\to u^0$ weakly-star in $L^\infty(0,T;H^1_0(\Omega)^3)$ and strongly in $L^2(\Omega\times(0,T))^3$ as $\epsilon\to0$, where $u^0$ solves the same problem for the homogeneous medium with stiffness $C^{\mathrm{eff}}$ and density $\bar\rho$.

3. (Long-wave speeds) In particular, plane waves with wavelength much longer than $\epsilon$ that travel normal to the layering have speeds $\sqrt{C_{33}/\bar\rho}$ (P) and $\sqrt{C_{44}/\bar\rho}$ (S). Fine layering of isotropic layers therefore produces apparent anisotropy, and $C_{66}\ge C_{44}$, with equality only when $\mu$ is constant.

## Depends on

- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)
- [Squared P-wave speed of an isotropic elastic solid](../p-and-s-wave-speeds/elastic-p-wave-speed-sq.md)

## Proof depends on

- [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md)

## Sources

- G. E. Backus, Long-wave elastic anisotropy produced by horizontal layering, *Journal of Geophysical Research* 67 (1962), pp. 4427–4440, [DOI:10.1029/jz067i011p04427](https://doi.org/10.1029/jz067i011p04427), credited for the effective VTI constants (item 1) and long-wave speeds and $C_{66}\ge C_{44}$ (item 3), as presented in G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §4.13, pp. 210–215 (not read; unverified).
- A. Bensoussan, J.-L. Lions and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*, North-Holland (1978), reprinted by AMS Chelsea Publishing (2011), [DOI:10.1090/chel/374](https://doi.org/10.1090/chel/374), Chapter 1 (homogenized coefficients) and Chapter 2 (evolution problems), for the limit $\epsilon\to 0$ in item 2 (not read; unverified).
- G. Mavko, T. Mukerji and J. Dvorkin, *The Rock Physics Handbook*, 2nd ed., Cambridge University Press (2009), [DOI:10.1017/CBO9780511626753](https://doi.org/10.1017/CBO9780511626753), §4.13, pp. 210–215, for items 1 and 3 (not read; unverified).
