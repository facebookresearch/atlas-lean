# Ewald Summation and the de Leeuw-Perram-Smith Surface Term

For a charge-neutral periodic system, the spherically summed lattice Coulomb energy in a medium of dielectric constant $\varepsilon'$ equals the Ewald energy plus the surface term $2\pi|M|^2/((2\varepsilon'+1)V)$, which vanishes for conducting boundaries.

Let $a_1,a_2,a_3\in\mathbb{R}^3$ be linearly independent, let $\Lambda=\{n_1a_1+n_2a_2+n_3a_3 : n_i\in\mathbb{Z}\}$ be the lattice they generate, and let $V=|\det(a_1,a_2,a_3)|>0$ be the cell volume. Let $\Lambda^{\ast}=\{k\in\mathbb{R}^3 : k\cdot n\in 2\pi\mathbb{Z}\text{ for all }n\in\Lambda\}$ be the reciprocal lattice. Fix $N\ge 1$ charges $q_1,\dots,q_N\in\mathbb{R}$ at fixed representative positions $r_1,\dots,r_N\in\mathbb{R}^3$, with $r_i-r_j\notin\Lambda$ for $i\ne j$ and with charge neutrality $\sum_{i=1}^N q_i=0$. Write $r_{ij}=r_i-r_j$, $M=\sum_{i=1}^N q_i r_i$ for the cell dipole, and $S(k)=\sum_{j=1}^N q_j e^{\mathrm{i}k\cdot r_j}$ for the structure factor. A prime on a sum over $n\in\Lambda$ and pairs $(i,j)$ means that the terms with $n=0$ and $i=j$ are omitted.

For $R>0$ define the spherical partial sum

$$
E_R=\frac12\sum_{n\in\Lambda,\ |n|\le R}{\sum_{i,j=1}^N}'\frac{q_iq_j}{|r_{ij}+n|}.
$$

For $\alpha>0$ define the Ewald energy

$$
E_{\mathrm{Ew}}=\frac12\sum_{n\in\Lambda}{\sum_{i,j=1}^N}'q_iq_j\frac{\operatorname{erfc}(\alpha|r_{ij}+n|)}{|r_{ij}+n|}+\frac{2\pi}{V}\sum_{k\in\Lambda^{\ast}\setminus\{0\}}\frac{e^{-|k|^2/(4\alpha^2)}}{|k|^2}|S(k)|^2-\frac{\alpha}{\sqrt{\pi}}\sum_{i=1}^N q_i^2 ,
$$

where both lattice sums converge absolutely.

**Theorem.** (a) $E_{\mathrm{Ew}}$ does not depend on $\alpha>0$. (b) The limit $E_{\mathrm{vac}}=\lim_{R\to\infty}E_R$ exists and

$$
E_{\mathrm{vac}}=E_{\mathrm{Ew}}+\frac{2\pi}{3V}|M|^2 .
$$

(c) If the macroscopic sphere of radius $R$ is surrounded by a homogeneous dielectric continuum of dielectric constant $\varepsilon'\in[1,\infty)$, then in the limit $R\to\infty$ the reaction field acting on the central cell is $\frac{8\pi}{3V}\frac{\varepsilon'-1}{2\varepsilon'+1}M$, and the energy per cell including its reaction-field energy is

$$
E(\varepsilon')=E_{\mathrm{Ew}}+\frac{2\pi}{(2\varepsilon'+1)V}|M|^2 .
$$

In particular $E(1)=E_{\mathrm{vac}}$, and $E(\varepsilon')\to E_{\mathrm{Ew}}$ as $\varepsilon'\to\infty$ (conducting, or tin-foil, boundary conditions).

## Context

The lattice Coulomb sum of a periodic neutral system is only conditionally convergent, so its value depends on the order of summation and on the surrounding medium. The de Leeuw-Perram-Smith analysis identifies this shape and boundary dependence exactly as a dipolar surface term, which is the basis of every Ewald-type electrostatics method in molecular simulation.

## Depends on

None.

## Proof depends on

None.

## Expansion

Split $1/r=\operatorname{erfc}(\alpha r)/r+\operatorname{erf}(\alpha r)/r$; the first part gives an absolutely convergent real-space sum. The smooth part is a sum of Gaussian charge clouds, and applying Poisson summation over $\Lambda$ to it with a convergence factor such as $e^{-s|n|^2}$, $s\downarrow 0$, gives the reciprocal sum together with a singular $k\to 0$ contribution. Over expanding balls, that contribution evaluates to the depolarization energy $2\pi|M|^2/(3V)$ of a uniformly polarized sphere, while the $i=j$ terms give the self-energy $-\alpha\pi^{-1/2}\sum q_i^2$. The dielectric case adds the classical reaction field of a dipole at the centre of a spherical cavity in a continuum of dielectric constant $\varepsilon'$. Prerequisites: Poisson summation for Gaussians on general three-dimensional lattices, theta-function identities for $\operatorname{erfc}$, convergence of dipole-tensor sums over expanding balls (with control of lattice-point boundary fluctuations), and the reaction-field solution of the Laplace equation for a sphere in a dielectric.

## Sources

- S. W. de Leeuw, J. W. Perram, E. R. Smith, Simulation of electrostatic systems in periodic boundary conditions. I. Lattice sums and dielectric constants, Proc. R. Soc. Lond. A 373 (1980) 27-56. [doi:10.1098/rspa.1980.0135](https://doi.org/10.1098/rspa.1980.0135)
- P. P. Ewald, Die Berechnung optischer und elektrostatischer Gitterpotentiale, Ann. Phys. 369 (1921) 253-287. [doi:10.1002/andp.19213690304](https://doi.org/10.1002/andp.19213690304)
