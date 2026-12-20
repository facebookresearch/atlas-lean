# N-representability of electron densities

Every nonnegative density with integral $N$ and finite von Weizsäcker kinetic energy is the one-particle density of an $N$-electron Slater determinant with finite kinetic energy.

Let $N\ge1$ and $\rho:\mathbb R^3\to[0,\infty)$ be measurable with $\int\rho=N$ and $\sqrt\rho\in H^1(\mathbb R^3)$, that is $\sqrt\rho\in L^2$ with weak gradient in $L^2$. Then there exist orthonormal functions $\phi_1,\dots,\phi_N$, with real and imaginary parts in $H^1(\mathbb R^3)$, such that

$$
\sum_{k=1}^{N}|\phi_k(r)|^2=\rho(r)\quad\text{for almost every }r .
$$

Assigning spin up to every $\phi_k$, the Slater determinant of the spin-orbitals $\phi_k\otimes\uparrow$ is an antisymmetric wave function with density $\rho$ and finite kinetic energy. Conversely, the density of every normalized antisymmetric state of finite kinetic energy has $\sqrt\rho\in H^1$ (Hoffmann-Ostenhof inequality), so these are exactly the densities of normalized antisymmetric states with finite kinetic energy (finite-kinetic $N$-representability). No claim is made about finiteness of Coulomb pair integrals of the constructed determinant.

## Context

Graduate. Due to Lieb, following Gilbert and Harriman; it shows that the constrained-search functional is defined on every physically reasonable density.

## Depends on

- [Slater determinant](../slater-determinants-and-second-quantization/slater-determinant.md)
- [Sobolev space $H^1(U)$](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md)

## Proof depends on


- [Sobolev embedding theorem (Morrey regime)](../../../Analysis/function-spaces/sobolev-embedding-theorem/sobolev-embedding.md)
- [Overlap of two Slater determinants](../slater-determinants-and-second-quantization/overlap-of-two-slater-determinants.md), for normalization of the determinant of the constructed orthonormal orbitals.
- [Harriman–Lieb orbitals](harriman-lieb-orbitals.md)
- [Orthonormality of Harriman–Lieb orbitals](harriman-lieb-orbital-orthonormality.md)
- [Hoffmann–Ostenhof inequality for electron wavefunctions](hoffmann-ostenhof-inequality.md)

## Expansion

Use the [Harriman–Lieb orbitals](harriman-lieb-orbitals.md). Each squared modulus is $\rho/N$, so their sum is $\rho$. The [orthonormality lemma](harriman-lieb-orbital-orthonormality.md) comes from integrating out $y,z$ to obtain $N^{-1}\int_{\mathbb R}m(x)e^{i(k-\ell)\theta(x)}\,dx$. The pushforward of $m(x)\,dx$ by $\theta$ is $N/(2\pi)$ times Lebesgue measure on $[0,2\pi)$, so substituting $u=\theta(x)$ gives the Fourier integral $\delta_{k\ell}$ without requiring invertibility on flat portions.

For orbital regularity, the weak derivative estimate for the $L^2(\mathbb R^2)$ norm of $\sqrt{\rho}(x,\cdot)$ gives $\sqrt m\in H^1(\mathbb R)$. The linked Sobolev embedding with $n=k=1$, $p=2$, $r=0$, and $\alpha=1/4$ gives a Hölder continuous representative. Uniform continuity and square integrability imply boundedness of $\sqrt m$, so $m$ is essentially bounded and $\theta$ is Lipschitz. The weak product rule and the chain rule for the Lipschitz phase give $\phi_k\in H^1$ and

$$
\nabla\phi_k=e^{ik\theta}\left(\nabla\sqrt{\rho/N}+ik\theta'(x)\sqrt{\rho/N}\,e_x\right),
$$

where $e_x$ is the unit vector in the first coordinate direction. Assign spin up to every orbital. The linked determinant overlap formula gives norm one because the Gram matrix is the identity. The one-particle density of this determinant is the sum of the squared orbital moduli. Its finite kinetic energy uses the weak tensor-product derivative rule.

The converse uses the [Hoffmann–Ostenhof inequality](hoffmann-ostenhof-inequality.md). In the norm-map argument for that inequality, write $\rho_i(r_i)=\sum_s\int|\Psi_s|^2\prod_{j\ne i}dr_j$ for $1\le i\le N$, with $s$ ranging over all spin tuples. The weak derivative bound for the $L^2$ norm in the other spatial variables and all spin variables gives $|\nabla\sqrt{\rho_i}|^2\le\sum_s\int|\nabla_{r_i}\Psi_s|^2\prod_{j\ne i}dr_j$ almost everywhere. Taking the Euclidean norm of $(\sqrt{\rho_1},\ldots,\sqrt{\rho_N})$ gives $\sqrt\rho$ for $\rho=\sum_i\rho_i$; the corresponding norm derivative bound gives $\int_{\mathbb R^3}|\nabla\sqrt\rho|^2\le\sum_i\int_{\mathbb R^3}|\nabla\sqrt{\rho_i}|^2\le 2T$, where $T=\tfrac12\sum_{i=1}^N\sum_s\int_{\mathbb R^{3N}}|\nabla_{r_i}\Psi_s|^2$.

The remaining graph prerequisites are the weak derivatives of the $L^2$ and Euclidean norm maps, the weak product and Lipschitz-phase chain rules, and the weak tensor-product derivative rule.

## Sources

- Mathieu Lewin, Elliott H. Lieb and Robert Seiringer, *Universal Functionals in Density Functional Theory*, chapter in *Density Functional Theory — Modeling, Mathematical Analysis, Computational Methods, and Applications*; numbers from arXiv:1912.10424v4, §2.1, Theorem 1 with Eqs. (4)–(6), and §4.3, Eqs. (43)–(44) (explicit phases). <https://arxiv.org/abs/1912.10424v4>
- Erik Tellgren, Simen Kvaal and Trygve Helgaker, *Fermion N-representability for prescribed density and paramagnetic current density*, arXiv:1310.1246v2, §I (density-only result and references). <https://arxiv.org/abs/1310.1246v2>
