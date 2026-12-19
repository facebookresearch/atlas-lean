# Teller-Redlich Isotopic Product Rule

For two isotopologues sharing the same equilibrium geometry and force field, the product of frequency ratios within each symmetry species depends only on masses and geometry, through the ratio of determinants of the kinetic matrices.

Let two isotopologues have the same equilibrium configuration, the same point group $\mathcal G$, and the same harmonic force-constant matrix $F$ in a common set of symmetry-adapted internal coordinates (Born-Oppenheimer isotope invariance), and let their kinetic matrices be $G$ and $G'$ as in [Wilson GF-Matrix Secular Equation](wilson-gf-matrix-secular-equation.md). Fix an irreducible species $\Gamma$ of $\mathcal G$ and let $G_\Gamma, G'_\Gamma, F_\Gamma$ be the corresponding $n_\Gamma \times n_\Gamma$ diagonal blocks (one row of each degenerate set). Assume $F_\Gamma$ is positive definite, so all harmonic angular frequencies $\omega_1, \dots, \omega_{n_\Gamma}$ and $\omega'_1, \dots, \omega'_{n_\Gamma}$ of species $\Gamma$ are positive. Then

$$
\prod_{i=1}^{n_\Gamma} \frac{\omega'_i}{\omega_i} = \left( \frac{\det G'_\Gamma}{\det G_\Gamma} \right)^{1/2} .
$$

Equivalently, in Redlich's explicit form,

$$
\prod_{i=1}^{n_\Gamma} \frac{\omega'_i}{\omega_i} = \left[ \prod_j \left( \frac{m_j}{m'_j} \right)^{\alpha_j} \left( \frac{M'}{M} \right)^{t} \prod_{x} \left( \frac{I'_x}{I_x} \right)^{\delta_x} \right]^{1/2},
$$

where $j$ runs over sets of symmetry-equivalent atoms with masses $m_j, m'_j$, $\alpha_j$ is the number of Cartesian displacement symmetry coordinates of species $\Gamma$ carried by set $j$, $M, M'$ are the total masses, $t$ is the number of translations of species $\Gamma$, $I_x, I'_x$ are principal moments of inertia, and $\delta_x = 1$ if the rotation about axis $x$ belongs to $\Gamma$ and $\delta_x = 0$ otherwise.

## Context

The product rule is the basic consistency test for vibrational assignments of isotopologues and for force-field fits, since it holds independently of the unknown force constants. It also underlies the harmonic part of isotope-effect partition-function ratios.

## Depends on

- [Wilson GF-Matrix Secular Equation](wilson-gf-matrix-secular-equation.md)

## Proof depends on

- [Wilson GF-Matrix Secular Equation](wilson-gf-matrix-secular-equation.md)

## Expansion

Symmetry adaptation block-diagonalizes $G$ and $F$ by Schur's lemma, so the eigenvalues $\lambda_i = \omega_i^2$ of species $\Gamma$ are those of $G_\Gamma F_\Gamma$. Hence $\prod_i \lambda_i = \det(G_\Gamma F_\Gamma) = \det G_\Gamma \det F_\Gamma$, and dividing the primed by the unprimed identity cancels $\det F_\Gamma \ne 0$; taking positive square roots gives the determinant form. The explicit form follows by working in Cartesian symmetry coordinates, where the full kinetic matrix is diagonal in inverse masses, and removing the external (translation and rotation) coordinates of species $\Gamma$, whose kinetic factors are $1/M$ and $1/I_x$. Prerequisites: symmetry-adapted block decomposition, invariance of eigenvalue products under similarity, and the factorization of the Cartesian kinetic determinant into internal and external parts.

## Sources

- O. Redlich, Eine allgemeine Beziehung zwischen den Schwingungsfrequenzen isotoper Molekeln, Z. Phys. Chem. B 28, 371-382 (1935), [doi:10.1515/zpch-1935-2834](https://doi.org/10.1515/zpch-1935-2834)
