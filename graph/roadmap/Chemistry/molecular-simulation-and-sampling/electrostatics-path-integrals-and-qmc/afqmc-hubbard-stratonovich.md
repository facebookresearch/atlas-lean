# Hubbard-Stratonovich Exactness of Auxiliary-Field QMC

The Gaussian Hubbard-Stratonovich identity, or Hirsch's discrete Ising version for the Hubbard $U$, writes each Trotter factor of $e^{-\tau\hat H}$ exactly as an average of one-body propagators over auxiliary fields. Since one-body propagators map Slater determinants to Slater determinants, projected energies become exact integrals of determinant expressions.

Let $\mathcal{F}$ be the fermionic Fock space over $M$ orthonormal spin-orbitals with creation operators $c_1^\dagger,\dots,c_M^\dagger$. For a complex $M\times M$ matrix $h$ write $\hat h=\sum_{i,j}h_{ij}c_i^\dagger c_j$. For an integer $1\le N\le M$ and a rank-$N$ matrix $\Phi\in\mathbb{C}^{M\times N}$, the Slater determinant is $|\Phi\rangle=\prod_{j=1}^N\bigl(\sum_i\Phi_{ij}c_i^\dagger\bigr)|0\rangle$. Let

$$
\hat H=\hat K-\frac12\sum_{g=1}^G\hat v_g^2 ,
$$

where $K$ and $v_1,\dots,v_G$ are Hermitian $M\times M$ matrices, and let $\varphi(x)=(2\pi)^{-1/2}e^{-x^2/2}$.

**Theorem.** (a) *Gaussian identity.* For every Hermitian operator $\hat v$ on $\mathcal{F}$ and every $s>0$,

$$
e^{s\hat v^2/2}=\int_{\mathbb{R}}\varphi(x)\,e^{x\sqrt{s}\,\hat v}\,dx ,
$$

with the integral converging absolutely in operator norm.

(b) *Discrete identity (Hirsch).* For $U\ge0$, $\tau>0$, $n_\sigma=c_\sigma^\dagger c_\sigma$ on one site, and $\lambda\ge0$ defined by $\cosh\lambda=e^{\tau U/2}$,

$$
e^{-\tau U(n_\uparrow-\frac12)(n_\downarrow-\frac12)}=\frac{e^{-\tau U/4}}{2}\sum_{s=\pm1}e^{\lambda s(n_\uparrow-n_\downarrow)} .
$$

(c) *Thouless.* For every $M\times M$ matrix $h$, $e^{\hat h}|\Phi\rangle=|e^h\Phi\rangle$, and $\langle\Phi_L|\Phi_R\rangle=\det(\Phi_L^\dagger\Phi_R)$.

(d) *Exact field representation.* For $\tau>0$ let

$$
\hat B_\tau=e^{-\tau\hat K/2}\Bigl(\prod_{g=1}^{G}e^{\tau\hat v_g^2/4}\Bigr)\Bigl(\prod_{g=G}^{1}e^{\tau\hat v_g^2/4}\Bigr)e^{-\tau\hat K/2},
$$

a positive definite operator with $\hat B_\tau=e^{-\tau\hat H}+O(\tau^3)$. By (a), $\hat B_\tau=\int_{\mathbb{R}^{2G}}\prod_r\varphi(x_r)\,\hat B(\mathbf{x})\,d\mathbf{x}$, where each $\hat B(\mathbf{x})$ is a product of exponentials of one-body operators with matrix $B(\mathbf{x})$. Hence, for Slater determinants $\Phi_T,\Phi_I$ and $n\ge1$,

$$
\frac{\langle\Phi_T|\hat H\hat B_\tau^n|\Phi_I\rangle}{\langle\Phi_T|\hat B_\tau^n|\Phi_I\rangle}=\frac{\int\prod\varphi\;\det\bigl(\Phi_T^\dagger B_X\Phi_I\bigr)\,E_L(X)\,dX}{\int\prod\varphi\;\det\bigl(\Phi_T^\dagger B_X\Phi_I\bigr)\,dX},\qquad B_X=B(\mathbf{x}^{(n)})\cdots B(\mathbf{x}^{(1)}),
$$

whenever the denominator is nonzero, where $E_L(X)=\langle\Phi_T|\hat H|B_X\Phi_I\rangle/\langle\Phi_T|B_X\Phi_I\rangle$ is evaluated by Wick's theorem. If the $N$-particle ground state $\Psi_0$ of $\hat H$ is nondegenerate with energy $E_0$ and $\langle\Phi_T|\Psi_0\rangle\langle\Psi_0|\Phi_I\rangle\ne0$, then the left side tends to $E_0$ as $n\to\infty$ followed by $\tau\to0$.

## Context

Auxiliary-field quantum Monte Carlo, in its determinant (finite-temperature) and projector (ground-state) forms, is a leading method for lattice models and ab initio electronic structure. Its exactness, apart from Trotter error and statistics, rests on these identities.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (a) follows by the spectral theorem from the scalar Gaussian integral $\int\varphi(x)e^{xy}dx=e^{y^2/2}$ applied to each eigenvalue of $\sqrt{s}\,\hat v$. Part (b) is checked on the four occupation states, where $(n_\uparrow-\frac12)(n_\downarrow-\frac12)=\pm\frac14$. For (c), $e^{\hat h}c_j^\dagger e^{-\hat h}=\sum_i(e^h)_{ij}c_i^\dagger$ by the commutator $[\hat h,c_j^\dagger]=\sum_ih_{ij}c_i^\dagger$, and $e^{\hat h}|0\rangle=|0\rangle$. The overlap formula is the Cauchy-Binet expansion of anticommuting products. For (d), the symmetric product is Hermitian positive definite and equals $e^{-\tau H_\tau}$ with $H_\tau=H+O(\tau^2)$ by symmetric Baker-Campbell-Hausdorff. The power method gives convergence to the ground state of $H_\tau$, and nondegenerate perturbation theory gives convergence to $E_0$ as $\tau\to0$. Prerequisites: Fock-space operator algebra for fermions, the spectral theorem in finite dimensions, generalized Wick's theorem for nonorthogonal determinants, and the power-method convergence lemma.

## Sources

- J. E. Hirsch, Discrete Hubbard-Stratonovich transformation for fermion lattice models, Phys. Rev. B 28 (1983) 4059-4061. [doi:10.1103/PhysRevB.28.4059](https://doi.org/10.1103/PhysRevB.28.4059)
- R. Blankenbecler, D. J. Scalapino, R. L. Sugar, Monte Carlo calculations of coupled boson-fermion systems. I, Phys. Rev. D 24 (1981) 2278-2286. [doi:10.1103/PhysRevD.24.2278](https://doi.org/10.1103/PhysRevD.24.2278)
