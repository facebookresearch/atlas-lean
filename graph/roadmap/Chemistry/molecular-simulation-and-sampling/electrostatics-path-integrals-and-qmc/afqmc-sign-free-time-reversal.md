# Sufficient Condition for Sign-Free Auxiliary-Field QMC

If, for every auxiliary-field configuration, all one-body propagators commute with one antiunitary operator $\Theta$ satisfying $\Theta^2=-1$, then the fermion determinant is real and nonnegative, so determinant QMC has no sign problem. This covers attractive Hubbard models at any filling and the repulsive model at half filling on bipartite lattices.

Let $\mathcal{V}$ be a finite-dimensional complex inner-product space (the single-particle space, of dimension $D$), and let $\Theta:\mathcal{V}\to\mathcal{V}$ be antiunitary, meaning antilinear with $\langle\Theta u,\Theta v\rangle=\overline{\langle u,v\rangle}$, and satisfying $\Theta^2=-I$. Determinant quantum Monte Carlo writes the grand-canonical partition function, after Trotter splitting into $L_\tau$ slices and a Hubbard-Stratonovich decoupling, as

$$
Z=\sum_{\mathbf{s}}c(\mathbf{s})\det\bigl(I+B_{L_\tau}(\mathbf{s})\cdots B_1(\mathbf{s})\bigr),
$$

where the sum (or integral) runs over auxiliary-field configurations $\mathbf{s}$, each $c(\mathbf{s})\ge0$ is the field weight, and each $B_l(\mathbf{s})$ is an invertible linear map on $\mathcal{V}$, the matrix of a one-body propagator $e^{-\hat h_l(\mathbf{s})}$.

**Theorem.** (a) *Kramers positivity.* If $X:\mathcal{V}\to\mathcal{V}$ is linear and $\Theta X=X\Theta$, then $D$ is even, $\det X\in\mathbb{R}$ and $\det X\ge0$. Moreover the eigenvalues of $X$ occur in complex-conjugate pairs $\lambda,\bar\lambda$ counted with multiplicity, and every real eigenvalue has even algebraic multiplicity.

(b) *Sign-free weights.* If $\Theta B_l(\mathbf{s})=B_l(\mathbf{s})\Theta$ for all $l$ and all $\mathbf{s}$, then every Monte Carlo weight $c(\mathbf{s})\det(I+B_{L_\tau}(\mathbf{s})\cdots B_1(\mathbf{s}))$ is real and nonnegative.

(c) *Hubbard models.* Hypothesis (b) holds, for a suitable $\Theta$, in the following cases. First, the attractive Hubbard model $U<0$ with real spin-independent hopping and arbitrary chemical potential, decoupled in the charge channel with real fields, where $\Theta=(\mathrm{i}\sigma_y)\mathcal{K}$ and $\mathcal{K}$ is complex conjugation in the site basis. Second, the repulsive Hubbard model $U>0$ with real nearest-neighbor hopping on a bipartite lattice at half filling ($\mu=0$ in particle-hole symmetric form), decoupled in the spin channel by Hirsch's transformation and followed by a particle-hole transformation of the spin-down electrons, where $\Theta$ is the corresponding antiunitary map combining the spin exchange, the bipartite sign $(-1)^{\text{sublattice}}$ and $\mathcal{K}$.

## Context

Identifying sign-free models is essential because the general sign problem cannot be removed efficiently. This Kramers-type criterion unifies the classical sign-free cases of the Hubbard model and guides the design of sign-free models for quantum criticality and superconductivity.

## Depends on

- [Hubbard-Stratonovich Exactness of Auxiliary-Field QMC](afqmc-hubbard-stratonovich.md)

## Proof depends on

- [Hubbard-Stratonovich Exactness of Auxiliary-Field QMC](afqmc-hubbard-stratonovich.md)

## Expansion

An antiunitary $\Theta$ with $\Theta^2=-I$ makes $\mathcal{V}$ a quaternionic vector space with $j$ acting as $\Theta$. A $\mathbb{C}$-linear map commuting with $\Theta$ is quaternion-linear, and in a quaternionic basis its complex matrix is similar to its complex conjugate. Hence the characteristic polynomial has real coefficients, and the Jordan structure pairs $v$ with $\Theta v$, which are always linearly independent since $\Theta v=cv$ would give $-v=|c|^2v$. This is the Kramers degeneracy, and it yields $\det X=\prod(\text{conjugate pairs }|\lambda|^2)\cdot\prod(\text{real eigenvalues, even multiplicity})\ge0$. Applying (a) to $X=I+B_{L_\tau}\cdots B_1$, which commutes with $\Theta$, gives (b). For (c), one checks that each slice propagator is real and spin-symmetric (attractive case), or after the particle-hole transformation maps to a block form commuting with the stated $\Theta$ (repulsive half-filled bipartite case). Prerequisites: the quaternionic structure induced by an antiunitary square root of $-I$, nonnegativity of the complex determinant of quaternion-linear maps, and the explicit particle-hole and Hirsch transformations of the Hubbard model.

## Sources

- C. Wu, S.-C. Zhang, Sufficient condition for absence of the sign problem in the fermionic quantum Monte Carlo algorithm, Phys. Rev. B 71 (2005) 155115. [doi:10.1103/PhysRevB.71.155115](https://doi.org/10.1103/PhysRevB.71.155115)
