# Fefferman–Seco and Dirac–Schwinger $Z^{5/3}$ atomic energy asymptotic theorem

The ground state energy of an atom of nuclear charge $Z$ has a three-term expansion in powers $Z^{7/3}$, $Z^2$ and $Z^{5/3}$ (the Thomas–Fermi, Scott and Dirac–Schwinger terms), with an error $O(Z^{5/3-1/2835})$.

Units and model. Following Fefferman and Seco, take the kinetic energy of an electron to be $-\Delta$ (units with $\hbar^2/2m=1$ and unit charge) and let electrons have $q\ge1$ spin states. For integers $Z\ge1$, $N\ge1$ and a map $\mathrm{spin}:\{1,\dots,N\}\to\{1,\dots,q\}$, let $\mathcal H$ be the space of square-integrable complex functions $\Psi(x_1,\dots,x_N)$, $x_k\in\mathbb R^3$, with $\Psi(x_{\sigma1},\dots,x_{\sigma N})=(\operatorname{sgn}\sigma)\Psi(x_1,\dots,x_N)$ for every permutation $\sigma$ that preserves spin, and on $\mathcal H$, with form domain $\mathcal H\cap H^1(\mathbb R^{3N})$, let

$$H=\sum_{k=1}^N\Big(-\Delta_{x_k}-\frac Z{|x_k|}\Big)+\sum_{1\le i < j\le N}\frac1{|x_i-x_j|}$$

(one nucleus of charge $Z$ clamped at the origin). Let $E(Z,q,N,\mathrm{spin})$ be the infimum of the spectrum of $H$, and let the ground-state energy $E(Z,q)$ be the infimum of $E(Z,q,N,\mathrm{spin})$ over all $N\ge1$ and all maps $\mathrm{spin}$; thus $E(Z,q)$ is minimized over the number of electrons, not taken at $N=Z$.

Thomas–Fermi and Dirac constants. Let $V_1 < 0$ and $\rho_1 > 0$ be the radial functions on $\mathbb R^3\setminus\{0\}$ solving, for $x\ne0$,

$$V_1(x)=-\frac1{|x|}+\int_{\mathbb R^3}\frac{\rho_1(y)}{|x-y|}\,dy,\qquad \rho_1(x)=\frac1{6\pi^2}|V_1(x)|^{3/2},$$

let $c_{\mathrm{TF}}=\frac35(6\pi^2)^{2/3}$ and $c_{\mathrm D}=\big(\frac{81}{32\pi}\big)^{1/3}$, and define $c_0$ and $c_1$ by

$$-c_0=c_{\mathrm{TF}}\int_{\mathbb R^3}\rho_1^{5/3}\,dx-\int_{\mathbb R^3}\frac{\rho_1(x)}{|x|}\,dx+\frac12\iint_{\mathbb R^3\times\mathbb R^3}\frac{\rho_1(x)\rho_1(y)}{|x-y|}\,dx\,dy,\qquad c_1=c_{\mathrm D}\int_{\mathbb R^3}\rho_1^{4/3}\,dx.$$

Theorem. For each $q\ge1$ there are constants $C_q$ and $Z_q$ such that for all integers $Z\ge Z_q$

$$\Big|E(Z,q)-\Big(-c_0\,q^{2/3}Z^{7/3}+\frac q8Z^2-\Big(1+\frac q9\Big)q^{1/3}c_1Z^{5/3}\Big)\Big|\le C_q\,Z^{5/3-1/2835}.$$

## Context

Research. All constants here are in Fefferman and Seco's normalization, with kinetic energy $-\Delta$. For spinless electrons ($q=1$) the theorem reads

$$E(Z,1)=-c_0Z^{7/3}+\frac18Z^2-\frac{10}9c_1Z^{5/3}+O(Z^{5/3-1/2835}).$$

This is the form of their introduction, where they neglect electron spin (footnote 1) and write Schwinger's formula as $E(Z)\approx-c_0Z^{7/3}+\frac18Z^2-c_1'Z^{5/3}$ (their Eq. (3), with the Theorem that follows it) for explicit positive constants that they do not write out there; comparing with the case $q=1$ of the Main Theorem identifies their $Z^{5/3}$ coefficient as $c_1'=\frac{10}9c_1$ in the notation of this page. They prove the result with $q$ spin states as the Main Theorem of the section "Computation of the Ground-State Energy". Schwinger derived his correction for the binding energy of real neutral atoms, whose electrons have $q=2$ spin states; in this normalization that case reads $E(Z,2)=-2^{2/3}c_0Z^{7/3}+\frac14Z^2-\frac{11}9\,2^{1/3}c_1Z^{5/3}+O(Z^{5/3-1/2835})$. In their Eq. (93) Fefferman and Seco identify the Scott, Schwinger and Dirac corrections to the Thomas–Fermi energy, and they compute that Schwinger's term equals $\frac q9$ times Dirac's exchange term $-q\,c_{\mathrm D}\int\rho_{\mathrm{TF}}^{4/3}$, where $\rho_{\mathrm{TF}}$ is the Thomas–Fermi density of one spin state; this gives the factor $1+\frac q9$. The $Z^2$ term is the Scott correction of the [Scott correction theorem](scott-correction-for-heavy-atoms-and-molecules.md), here in the normalization with kinetic energy $-\Delta$. The upper bound comes from a Hartree–Fock trial state; the lower bound splits the Coulomb repulsion into long-range and short-range parts and reduces the problem to semiclassical eigenvalue sums for a radial potential.

## Depends on

None.

## Proof depends on

- [Lieb's variational principle for Hartree–Fock theory](../hartree-fock-theory/lieb-variational-principle-for-hartree-fock.md)

## Expansion

Upper bound: a Hartree–Fock trial determinant built from the eigenfunctions of $-\Delta+V_{\mathrm{TF}}$ for the Thomas–Fermi potential $V_{\mathrm{TF}}$, with each spin state occupied by the same orbitals, evaluated using the exchange term. Lower bound: break up $\sum_{i < j}|x_i-x_j|^{-1}$ into a long-range part, bounded below by direct and exchange terms of a one-particle density matrix, and a short-range part; this reduces the problem to the sum of negative eigenvalues of $-\Delta+V$ for a radial mean-field potential $V$. Fefferman and Seco then prove that this sum equals its semiclassical value plus Scott and Schwinger corrections up to $O(Z^{5/3-\varepsilon})$, by a detailed analysis of the radial WKB problem in each angular momentum channel. Missing prerequisites: the Thomas–Fermi atom and its scaling $V_{\mathrm{TF}}(x)=q^{2/3}Z^{4/3}V_1(q^{2/3}Z^{1/3}x)$, a correlation inequality for Coulomb systems at the exchange scale, and semiclassical eigenvalue asymptotics for radial Schrödinger operators with Coulomb singularity.

## Sources

- Charles L. Fefferman and Luis A. Seco, *On the Dirac and Schwinger corrections to the ground-state energy of an atom*, Advances in Mathematics 107 (1994), no. 1, 1–185: Introduction, Eqs. (1)–(4), the unnumbered Theorem and footnote 1; and the section "Computation of the Ground-State Energy", Eq. (1) with the definition of $E(Z,q)$, Eqs. (93)–(96) and the Main Theorem. Numbers and section titles from the authors' version hosted by L. A. Seco, <https://seco.risklab.ca/wp-content/uploads/2023/01/Dirac-Schwinger-correction.pdf>. <https://doi.org/10.1006/aima.1994.1060>
- Julian Schwinger, *Thomas-Fermi model: The second correction*, Physical Review A 24 (1981), no. 5, 2353–2361; abstract. <https://doi.org/10.1103/physreva.24.2353>
- Charles L. Fefferman and Luis A. Seco, *On the energy of a large atom*, Bulletin of the American Mathematical Society 23 (1990), no. 2, 525–530, the announcement of the result. <https://doi.org/10.1090/s0273-0979-1990-15969-5>
