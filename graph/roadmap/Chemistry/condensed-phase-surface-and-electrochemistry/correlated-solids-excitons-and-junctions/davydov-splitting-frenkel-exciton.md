# Davydov Factor-Group Splitting and Frenkel Exciton Dispersion

In a molecular crystal with $h$ molecules per unit cell, Bloch's theorem reduces the one-exciton Frenkel Hamiltonian to $h\times h$ Hermitian matrices giving $h$ exciton bands; for two equivalent molecules a molecular transition splits at $k=0$ into two Davydov components with sum and difference dipoles.

Let $\{R_n\}\subset\mathbb R^{3}$ be a Bravais lattice and let the unit cell contain molecules $\alpha=1,\dots,h$, each with a nondegenerate excited state of excitation energy $\varepsilon_\alpha$. The one-exciton space has orthonormal basis $|n\alpha\rangle$ (molecule $\alpha$ in cell $n$ excited), and the Frenkel Hamiltonian is

$$
H=\sum_{n,\alpha}\varepsilon_\alpha|n\alpha\rangle\langle n\alpha|+\sum_{(n,\alpha)\neq(m,\beta)}J_{\alpha\beta}(R_m-R_n)\,|n\alpha\rangle\langle m\beta| ,
$$

with translation-invariant transfer integrals satisfying $J_{\beta\alpha}(-R)=\overline{J_{\alpha\beta}(R)}$ and absolute summability $\sum_{R}|J_{\alpha\beta}(R)|<\infty$. For $k$ in the Brillouin zone define

$$
L_{\alpha\beta}(k)=\sum_{R}{}'J_{\alpha\beta}(R)\,e^{ik\cdot R},
$$

where the prime omits the term $R=0$ when $\alpha=\beta$.

**Theorem.** (i) On a periodic crystal of $N$ cells, the states $|k\alpha\rangle=N^{-1/2}\sum_n e^{ik\cdot R_n}|n\alpha\rangle$ reduce $H$ to the Hermitian matrices $\mathcal H_{\alpha\beta}(k)=\varepsilon_\alpha\delta_{\alpha\beta}+L_{\alpha\beta}(k)$, whose eigenvalues $E_1(k)\le\dots\le E_h(k)$ are the $h$ exciton bands. (ii) Let $h=2$ with equivalent molecules, $\varepsilon_1=\varepsilon_2=\varepsilon$ and $L_{11}(0)=L_{22}(0)$, and assume $L_{12}(0)$ is real and nonzero. Then the two $k=0$ exciton energies are

$$
E_{\pm}=\varepsilon+L_{11}(0)\pm L_{12}(0),
$$

separated by the Davydov splitting $2|L_{12}(0)|$, with eigenvectors $(|0,1\rangle\pm|0,2\rangle)/\sqrt2$ in the $k=0$ basis. If $\mathbf d_1,\mathbf d_2$ are the molecular transition dipoles, the transition dipoles of these states per unit cell are $(\mathbf d_1\pm\mathbf d_2)/\sqrt2$, which are mutually orthogonal when $|\mathbf d_1|=|\mathbf d_2|$.

## Context

Davydov splitting explains the multiplet and polarization structure of absorption bands of molecular crystals such as anthracene and is the basis of exciton models for aggregates and organic semiconductors; assigning the components to irreducible representations of the factor group gives the optical selection rules.

## Depends on

None.

## Proof depends on

None.

## Expansion

Translation invariance of $J$ implies that $H$ commutes with lattice translations, so the Fourier states $|k\alpha\rangle$ span invariant subspaces and a direct computation gives the matrix $\mathcal H(k)$; absolute summability makes each $L_{\alpha\beta}(k)$ continuous and the Hermiticity relation makes $\mathcal H(k)$ Hermitian. For $h=2$ the stated equalities give a real symmetric $2\times2$ matrix with equal diagonal entries, whose eigenpairs are explicit. The transition dipole of a one-exciton state is linear in its coefficients, and $(\mathbf d_1+\mathbf d_2)\cdot(\mathbf d_1-\mathbf d_2)=|\mathbf d_1|^{2}-|\mathbf d_2|^{2}$. Prerequisites are the finite periodic-crystal setup and its thermodynamic limit, the factor-group representation theory for general $h$, and a treatment of conditionally convergent dipole–dipole sums, which are excluded here by the absolute-summability hypothesis.

## Sources

- A. S. Davydov, The theory of molecular excitons, Sov. Phys. Usp. 7 (1964) 145–178. [doi:10.1070/PU1964v007n02ABEH003659](https://doi.org/10.1070/PU1964v007n02ABEH003659)
