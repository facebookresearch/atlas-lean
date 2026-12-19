# Relativistic Scott Correction for Heavy Atoms

For heavy neutral atoms described by the Brown-Ravenhall no-pair Hamiltonian with $\gamma=Z/c$ fixed below the critical coupling, the ground-state energy is the Thomas-Fermi term plus a Scott term $(\frac12-s(\gamma))Z^2$ with an explicit positive spectral shift $s(\gamma)$.

Use Hartree units $\hbar=m=e=1$, so $c$ is the speed of light. Let $D_c=c\,\boldsymbol{\alpha}\cdot p+\beta c^2$ on $L^2(\mathbb{R}^3;\mathbb{C}^4)$ and $\Lambda_c=\mathbf{1}_{(0,\infty)}(D_c)$. For an integer $Z\ge 1$ the Brown-Ravenhall operator of the neutral atom is

$$
H_{Z,c}=\Lambda_c^{\otimes Z}\Big[\sum_{i=1}^{Z}\Big(D_{c,i}-c^2-\frac{Z}{|x_i|}\Big)+\sum_{1\le i<j\le Z}\frac{1}{|x_i-x_j|}\Big]\Lambda_c^{\otimes Z}
$$

on antisymmetric functions in $\bigwedge^{Z}\Lambda_cL^2(\mathbb{R}^3;\mathbb{C}^4)$, defined as a quadratic form, with ground-state energy $E(Z,c)$. Let $\gamma_c=2/(\pi/2+2/\pi)$ as in [Brown-Ravenhall Operator Critical Coupling](brown-ravenhall-critical-charge.md). For $0<\gamma<\gamma_c$ let $e^{\mathrm{BR}}_n(\gamma)$ be the eigenvalues below $1$ of the one-electron Brown-Ravenhall operator $B_\gamma$ of that page (units $m=c=1$) minus $1$, and $e^{\mathrm{S}}_n(\gamma)$ the negative eigenvalues of $-\frac12\Delta-\gamma/|x|$ on $L^2(\mathbb{R}^3;\mathbb{C}^2)$, each listed increasingly with multiplicity. Define

$$
s(\gamma)=\frac{1}{\gamma^2}\sum_{n\ge 1}\big(e^{\mathrm{S}}_n(\gamma)-e^{\mathrm{BR}}_n(\gamma)\big).
$$

Let $e_{\mathrm{TF}}<0$ be the Thomas-Fermi energy of the neutral atom with $Z=1$ and two spin states, so that the Thomas-Fermi energy of charge $Z$ is $e_{\mathrm{TF}}Z^{7/3}$.

**Theorem.** For each fixed $\gamma\in(0,\gamma_c)$ the series defining $s(\gamma)$ converges, $s(\gamma)>0$, and with $c=Z/\gamma$,

$$
E(Z,Z/\gamma)=e_{\mathrm{TF}}Z^{7/3}+\Big(\frac12-s(\gamma)\Big)Z^2+o(Z^2)\qquad(Z\to\infty).
$$

## Context

The Scott correction $Z^2/2$ accounts for the innermost electrons, which are exactly those for which relativity matters in heavy elements. This result shows that relativistic kinematics changes the second term of the large-$Z$ energy expansion by a computable amount, quantifying relativistic lowering of total atomic energies.

## Depends on

- [Brown-Ravenhall Operator Critical Coupling](brown-ravenhall-critical-charge.md)

## Proof depends on

- [Brown-Ravenhall Operator Critical Coupling](brown-ravenhall-critical-charge.md)

## Expansion

The upper bound uses a trial density matrix that places electrons in the low-lying one-electron Brown-Ravenhall Coulomb orbitals near the nucleus and in semiclassical Thomas-Fermi states farther out, so that the inner region contributes the hydrogenic sum and the outer region the Thomas-Fermi energy. The lower bound reduces the many-body problem to a one-body one by the Lieb-Oxford inequality and a correlation estimate, then splits the one-body operator by a partition of unity at distance of order $1/Z$ from the nucleus. Near the nucleus the Coulomb-Brown-Ravenhall operator is compared with its nonrelativistic counterpart, which produces the shift $s(\gamma)$; away from it relativistic effects are negligible at order $Z^2$ and the nonrelativistic Scott analysis applies. Prerequisites are the one-electron Brown-Ravenhall spectral theory and boundedness at $\gamma<\gamma_c$, localization errors for nonlocal operators, the Lieb-Oxford inequality, and the nonrelativistic Scott correction for the Schrodinger atom.

## Sources

- [R. L. Frank, H. Siedentop and S. Warzel, The ground state energy of heavy atoms: relativistic lowering of the leading energy correction, Commun. Math. Phys. 278 (2008) 549-566](https://doi.org/10.1007/s00220-007-0397-x)
