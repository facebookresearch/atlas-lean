# Lieb-Solovej-Yngvason Heavy Atoms in Strong Magnetic Fields

As the nuclear charge $Z\to\infty$ with $N/Z$ fixed and field strength $B\ll Z^3$, the quantum ground-state energy of an atom in a homogeneous magnetic field is asymptotically equal to the magnetic Thomas-Fermi energy; stronger fields require a lowest-Landau-band density-matrix theory.

Use units $\hbar=2m=e=1$. For $B\ge 0$ let $A(x)=\frac12\mathbf{B}\times x$ with $\mathbf{B}=(0,0,B)$, and for integers $N,Z\ge 1$ let

$$
H_{N,Z,B}=\sum_{i=1}^{N}\Big[\big(\boldsymbol{\sigma}_i\cdot(p_i+A(x_i))\big)^2-\frac{Z}{|x_i|}\Big]+\sum_{1\le i<j\le N}\frac{1}{|x_i-x_j|}
$$

on $\bigwedge^NL^2(\mathbb{R}^3;\mathbb{C}^2)$, with ground-state energy $E^{Q}(N,Z,B)=\inf\sigma(H_{N,Z,B})$. The magnetic Thomas-Fermi pressure is $P_B(w)=\frac{B}{3\pi^2}\sum_{\nu\ge 0}d_\nu\,(w-2\nu B)_+^{3/2}$ for $w\in\mathbb{R}$, with $d_0=1$ and $d_\nu=2$ for $\nu\ge 1$ (and $P_0(w)=\frac{2}{15\pi^2}w_+^{5/2}$, the $B\to 0$ limit). Let $\tau_B(\rho)=\sup_{w}\big(\rho w-P_B(w)\big)$ for $\rho\ge 0$ and

$$
\mathcal{E}^{\mathrm{MTF}}_{Z,B}(\rho)=\int_{\mathbb{R}^3}\tau_B(\rho(x))\,dx-\int_{\mathbb{R}^3}\frac{Z\rho(x)}{|x|}\,dx+\frac12\iint\frac{\rho(x)\rho(y)}{|x-y|}\,dx\,dy,
$$

$$
E^{\mathrm{MTF}}(N,Z,B)=\inf\Big\{\mathcal{E}^{\mathrm{MTF}}_{Z,B}(\rho):\ \rho\ge 0,\ \rho\in L^1\cap L^{5/3},\ \int\rho\le N\Big\}.
$$

**Theorem.** Fix $\lambda>0$. Along any sequence $Z\to\infty$, $N=N(Z)$ with $N/Z\to\lambda$, and $B=B(Z)\ge 0$ with $B/Z^3\to 0$,

$$
\lim\frac{E^{Q}(N,Z,B)}{E^{\mathrm{MTF}}(N,Z,B)}=1 .
$$

Moreover $E^{\mathrm{MTF}}(N,Z,B)=Z^{7/3}\,e(\lambda,B/Z^{4/3})$ for a function $e$, which distinguishes the regimes $B\ll Z^{4/3}$, $B\sim Z^{4/3}$ and $Z^{4/3}\ll B\ll Z^3$.

## Context

Atoms on neutron-star surfaces experience fields in which magnetic energies rival Coulomb energies. This theorem, with its companion result for $B\gtrsim Z^3$, gives a complete map of five asymptotic regimes and shows that a semiclassical theory with Landau-level-resolved pressure is exact for $B\ll Z^3$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The upper bound uses a trial density matrix built from coherent states localized in a magnetic phase space, with Landau-level structure transverse to the field and semiclassical motion along it, together with the Lieb variational principle to pass from density matrices to wave functions. The lower bound combines the Lieb-Oxford inequality, which reduces the electron-electron repulsion to the classical Coulomb energy minus a controlled error, with a magnetic semiclassical estimate for the sum of negative eigenvalues of the Pauli operator $(\boldsymbol{\sigma}\cdot(p+A))^2-\phi_{\mathrm{TF}}$, obtained from magnetic Lieb-Thirring inequalities and localization on scales adapted to the Thomas-Fermi potential. The scaling identity follows by dilating $\rho$. Prerequisites are magnetic coherent states and Landau-level projections, magnetic Lieb-Thirring and Lieb-Oxford inequalities, existence and properties of magnetic Thomas-Fermi minimizers, and convexity of $\tau_B$.

## Sources

- [E. H. Lieb, J. P. Solovej and J. Yngvason, Asymptotics of heavy atoms in high magnetic fields: I. Lowest Landau band regions, Commun. Pure Appl. Math. 47 (1994) 513-591](https://doi.org/10.1002/cpa.3160470406)
- [E. H. Lieb, J. P. Solovej and J. Yngvason, Asymptotics of heavy atoms in high magnetic fields: II. Semiclassical regions, Commun. Math. Phys. 161 (1994) 77-124](https://doi.org/10.1007/BF02099414)
