# Fefferman–Seco and Dirac–Schwinger $Z^{5/3}$ atomic energy asymptotic theorem

The ground state energy of a neutral atom of nuclear charge $Z$ has the three-term expansion $-c_{\mathrm{TF}}Z^{7/3}+\frac12Z^2-c_{\mathrm{DS}}Z^{5/3}+O(Z^{5/3-\varepsilon})$ in Hartree units, with the Thomas–Fermi, Scott and Dirac–Schwinger terms.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$) and $q=2$ spin states. For integers $Z\ge1$ let

$$H_Z=\sum_{i=1}^Z\Big(-\tfrac12\Delta_i-\frac Z{|x_i|}\Big)+\sum_{1\le i < j\le Z}\frac1{|x_i-x_j|}$$

on $L^2_{\mathrm{as}}((\mathbb R^3\times\{1,2\})^Z)$ (neutral atom, clamped nucleus at the origin) and $E(Z)=\inf\operatorname{spec}H_Z$. Let $\rho_1$ be the minimizer of the neutral Thomas–Fermi functional for $Z=1$ with constant $\gamma_2=\frac3{10}(3\pi^2)^{2/3}$, $c_{\mathrm{TF}}=-E^{\mathrm{TF}}(Z=1)\approx0.7687$, $c_{\mathrm D}=\frac34(3/\pi)^{1/3}$ the Dirac exchange constant, and

$$c_{\mathrm{DS}}=\frac{11}9\,c_{\mathrm D}\int_{\mathbb R^3}\rho_1^{4/3}\,dx\approx0.2699.$$

Theorem. There is $\varepsilon > 0$ such that, as $Z\to\infty$,

$$E(Z)=-c_{\mathrm{TF}}Z^{7/3}+\frac12Z^2-c_{\mathrm{DS}}Z^{5/3}+O(Z^{5/3-\varepsilon}).$$

## Context

Research. The $Z^{5/3}$ term combines Dirac's exchange energy $-c_{\mathrm D}\int\rho_{\mathrm{TF}}^{4/3}=-c_{\mathrm D}Z^{5/3}\int\rho_1^{4/3}$ with Schwinger's semiclassical kinetic correction, which equals $\frac29$ of the exchange term; hence the factor $\frac{11}9$. The Scott coefficient $\frac12$ is $\frac q4$ for $q=2$ with kinetic energy $-\frac12\Delta$; with kinetic energy $-\Delta$ all three coefficients are halved. Fefferman and Seco state their expansion in the $-\Delta$ spinless normalization (where the Scott term is $+\frac18Z^2$); converting to $q=2$ spin states doubles it to $+\frac14Z^2$, and switching to the Hartree $-\frac12\Delta$ convention doubles it again to the $+\frac12Z^2$ used here.

## Depends on

- [Scott correction theorem for heavy atoms and molecules](scott-correction-for-heavy-atoms-and-molecules.md)

## Proof depends on

- [Scott correction theorem for heavy atoms and molecules](scott-correction-for-heavy-atoms-and-molecules.md)
- [Lieb's variational principle for Hartree–Fock theory](lieb-variational-principle-for-hartree-fock.md)

## Expansion

Upper bound: a Hartree–Fock-type trial determinant built from the eigenfunctions of a one-body operator with a Thomas–Fermi-type mean-field potential, evaluated using the exchange term. Lower bound: a correlation estimate (Graf–Solovej type) bounds the electron repulsion from below by the direct and exchange terms of a one-particle density matrix up to $o(Z^{5/3})$, reducing the problem to the sum of negative eigenvalues of $-\frac12\Delta-\phi$ for a radial mean-field potential $\phi$. Fefferman and Seco then prove that this sum equals its two-term semiclassical value plus Scott and Schwinger corrections up to $O(Z^{5/3-\varepsilon})$, by a detailed analysis of the radial WKB problem in each angular momentum channel, including exponential-sum estimates for the eigenvalue counting. Missing prerequisites: the Thomas–Fermi atom and its scaling, a correlation inequality for Coulomb systems at the exchange scale, and semiclassical eigenvalue asymptotics for radial Schrödinger operators with Coulomb singularity.

## Sources

- Charles L. Fefferman and Luis A. Seco, *On the energy of a large atom*, Bulletin of the American Mathematical Society 23 (1990), no. 2, 525–530. <https://doi.org/10.1090/s0273-0979-1990-15969-5>
