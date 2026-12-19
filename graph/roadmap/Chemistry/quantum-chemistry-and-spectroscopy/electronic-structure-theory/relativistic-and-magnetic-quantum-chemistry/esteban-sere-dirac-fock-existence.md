# Esteban-Sere Existence of Dirac-Fock Solutions

For an atom or molecule with $N$ electrons and total nuclear charge $Z$, if $N<Z+1$ and both $\alpha Z$ and $\alpha N$ lie below $2/(\pi/2+2/\pi)$, the Dirac-Fock equations have infinitely many distinct solutions, all with orbital energies strictly between $0$ and the electron rest energy.

Work in units $\hbar=m=c=1$, so the fine-structure constant $\alpha>0$ is the coupling constant. Let $\boldsymbol{\alpha}=(\alpha_1,\alpha_2,\alpha_3)$ and $\beta$ be the $4\times 4$ Dirac matrices and $D_0=-i\boldsymbol{\alpha}\cdot\nabla+\beta$ the free Dirac operator on $L^2(\mathbb{R}^3;\mathbb{C}^4)$. Fix $M\ge 1$ nuclei at positions $R_1,\dots,R_M\in\mathbb{R}^3$ with charges $Z_1,\dots,Z_M>0$, put $Z=\sum_k Z_k$, and let

$$
V(x)=-\sum_{k=1}^{M}\frac{Z_k}{|x-R_k|}.
$$

For orthonormal $\psi_1,\dots,\psi_N\in H^{1/2}(\mathbb{R}^3;\mathbb{C}^4)$ let $\gamma(x,y)=\sum_{j=1}^N\psi_j(x)\psi_j(y)^{*}$ and $\rho(x)=\operatorname{tr}_{\mathbb{C}^4}\gamma(x,x)$, and define the mean-field operator

$$
D_{\gamma}\psi=D_0\psi+\alpha V\psi+\alpha\Big(\rho*\frac{1}{|x|}\Big)\psi-\alpha\int_{\mathbb{R}^3}\frac{\gamma(x,y)\psi(y)}{|x-y|}\,dy .
$$

The Dirac-Fock equations are $D_{\gamma}\psi_k=\varepsilon_k\psi_k$ for $k=1,\dots,N$, with $\langle\psi_k,\psi_l\rangle=\delta_{kl}$.

**Theorem.** Let $N\ge 1$ be an integer with $N<Z+1$, and assume $\max(\alpha Z,\alpha N)<2/(\pi/2+2/\pi)$. Then there is a sequence $(\psi_1^{(j)},\dots,\psi_N^{(j)})_{j\ge 1}$ of solutions of the Dirac-Fock equations, with pairwise distinct Dirac-Fock energies, whose multipliers satisfy $0<\varepsilon_1^{(j)}\le\dots\le\varepsilon_N^{(j)}<1$ for every $j$.

## Context

The Dirac-Fock model is the relativistic analogue of Hartree-Fock theory and underlies four-component self-consistent-field computations for heavy elements. Because the Dirac operator is unbounded below, its solutions cannot be found by minimization; this theorem gives them as critical points of a min-max problem on the positive-energy part of the spectrum.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Dirac-Fock functional is strongly indefinite, so one first constructs, for each admissible density matrix, a nonlinear retraction onto the positive spectral subspace of the self-consistent operator $D_\gamma$, using that this projector depends smoothly on $\gamma$ when the coupling constants are below the stated bound. On that constrained manifold the reduced functional is bounded below, and a Ljusternik-Schnirelmann or genus argument, combined with Palais-Smale sequences carrying Morse-index information, yields infinitely many critical points. The condition $N<Z+1$ is used to show that the multipliers stay strictly below $1$, which prevents loss of compactness at the threshold of the essential spectrum. Prerequisites include the distinguished Dirac-Coulomb operator and its Kato-Hardy bounds, smoothness of spectral projectors in the density matrix, concentration-compactness for Palais-Smale sequences in $H^{1/2}$, and a min-max critical point theorem for strongly indefinite functionals.

## Sources

- [M. J. Esteban and E. Sere, Solutions of the Dirac-Fock equations for atoms and molecules, Commun. Math. Phys. 203 (1999) 499-530](https://doi.org/10.1007/s002200050032)
