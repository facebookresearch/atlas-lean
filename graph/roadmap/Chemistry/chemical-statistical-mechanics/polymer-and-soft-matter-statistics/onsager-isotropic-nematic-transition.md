# Onsager Isotropic-Nematic Transition of Hard Rods

For thin hard rods, Onsager's second-virial free-energy functional of the orientation distribution has the isotropic state as a critical point at every density; it loses linear stability exactly at reduced density $c=4$, and the functional has a first-order isotropic-nematic transition with coexisting densities $c_I\approx 3.290$ and $c_N\approx 4.191$.

Consider rods of length $L$ and diameter $D$ at number density $\rho$, and set $b=\pi L^2D/4$ and $c=b\rho\ge 0$. Let $\mathcal{P}$ be the set of probability densities $f$ on the unit sphere $S^2$ (with respect to the surface measure $d\Omega$) with $f\ln f$ integrable. The Onsager functional, per particle in units of $k_BT$ and omitting the $f$-independent ideal term, is

$$
\mathcal{F}_c[f]=\int_{S^2}f(u)\ln\big(4\pi f(u)\big)\,d\Omega(u)+\frac{4c}{\pi}\int_{S^2}\int_{S^2}f(u)f(u')\,|u\times u'|\,d\Omega(u)\,d\Omega(u').
$$

The second term is $\rho/2$ times the thin-rod excluded volume $2L^2D|u\times u'|$. Let $f_0=1/(4\pi)$ be the isotropic density. Then:

1. For every $c\ge 0$, $f_0$ is a critical point of $\mathcal{F}_c$ on $\mathcal{P}$, and $\mathcal{F}_c[f_0]=c$.

2. For smooth perturbations $g$ with $\int g\,d\Omega=0$, the second variation at $f_0$ is

    $$
    \delta^2\mathcal{F}_c[f_0](g)=4\pi\int g^2\,d\Omega+\frac{8c}{\pi}\int\int g(u)g(u')\,|u\times u'|\,d\Omega\,d\Omega' ,
    $$

    which on spherical harmonics of degree $\ell$ equals $\big(4\pi+\frac{8c}{\pi}\kappa_\ell\big)\int g^2\,d\Omega$ with $\kappa_\ell=2\pi\int_{-1}^1\sqrt{1-t^2}\,P_\ell(t)\,dt$. One has $\kappa_\ell=0$ for odd $\ell$, $\kappa_2=-\pi^2/8$, and $|\kappa_\ell|<|\kappa_2|$ for even $\ell\ge 4$. Hence $\delta^2\mathcal{F}_c[f_0]$ is positive definite for $c<4$ and is negative on the degree-2 harmonics for $c>4$; at $c=4$ a branch of uniaxial nematic critical points bifurcates from $f_0$.

3. Minimizing the free energy per volume $\rho\big(\ln\rho-1+\min_{f}\mathcal{F}_{b\rho}[f]\big)$ (up to an additive linear term) over $f$ and applying the equal-pressure, equal-chemical-potential conditions yields a first-order isotropic-nematic transition with coexisting reduced densities $c_I=3.290$ and $c_N=4.191$ (to three decimals), the nematic orientation distribution at coexistence having order parameter $\langle P_2(u\cdot n)\rangle\approx 0.78$.

## Context

Onsager's theory was the first demonstration that purely entropic, repulsive interactions can produce orientational order, and in the limit $L/D\to\infty$ the second-virial truncation becomes exact for this model. It underlies the modern theory of lyotropic liquid crystals such as rodlike viruses and colloids.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Euler-Lagrange equation is $\ln(4\pi f)+\frac{8c}{\pi}\int|u\times u'|f(u')\,d\Omega'=\text{const}$, and the convolution of a constant with $|u\times u'|$ is constant, so $f_0$ solves it; the value $\mathcal{F}_c[f_0]=c$ uses $\int\int|u\times u'|\,d\Omega\,d\Omega'=4\pi^3$. The second variation is diagonalized by the Funk-Hecke theorem, and the Legendre integrals give $\kappa_2=-\pi^2/8$ and decreasing $|\kappa_\ell|$ for even $\ell$, so the first instability occurs at $c=4$; a Crandall-Rabinowitz bifurcation argument in the space of axially symmetric densities produces the nematic branch. The coexistence values come from solving the Euler-Lagrange equation for the nematic branch (numerically, e.g. by Legendre expansion) and the common-tangent construction. Prerequisites: Funk-Hecke on $S^2$, existence and regularity of minimizers of entropy-plus-interaction functionals, a bifurcation theorem, and a verified numerical solution for the coexistence constants.

## Sources

- L. Onsager, The effects of shape on the interaction of colloidal particles, Ann. N. Y. Acad. Sci. 51 (1949) 627-659, [doi:10.1111/j.1749-6632.1949.tb27296.x](https://doi.org/10.1111/j.1749-6632.1949.tb27296.x)
- R. F. Kayser and H. J. Raveche, Bifurcation in Onsager's model of the isotropic-nematic transition, Phys. Rev. A 17 (1978) 2067-2072, [doi:10.1103/PhysRevA.17.2067](https://doi.org/10.1103/PhysRevA.17.2067)
