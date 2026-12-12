# Lowdin-Shull Natural Expansion of Two-Electron Singlets

Every real, normalized two-electron singlet spatial wavefunction is a diagonal sum $\Psi(x,y) = \sum_k c_k \phi_k(x) \phi_k(y)$ over its real natural orbitals, so the natural occupations are fixed by the squared coefficients $c_k^2$.

Let $\Psi \in L^2(\mathbb{R}^3 \times \mathbb{R}^3)$ be real-valued with $\Psi(x,y) = \Psi(y,x)$ for almost every $(x,y)$ and $\lVert \Psi \rVert_{L^2} = 1$; the full singlet state is $\Psi(x_1,x_2) \cdot \frac{1}{\sqrt{2}}(\alpha(1)\beta(2) - \beta(1)\alpha(2))$. Then:

(a) there exist a countable index set $K$, an orthonormal family $(\phi_k)_{k \in K}$ of real-valued functions in $L^2(\mathbb{R}^3)$ and real numbers $c_k \ne 0$ with $\sum_{k \in K} c_k^2 = 1$ such that, with convergence in $L^2(\mathbb{R}^6)$,

$$
\Psi(x,y) = \sum_{k \in K} c_k \phi_k(x) \phi_k(y);
$$

(b) the spin-summed one-particle density matrix $\rho_1(x,x') = 2 \int_{\mathbb{R}^3} \Psi(x,y) \Psi(x',y) \, dy$, normalized to $\int \rho_1(x,x) \, dx = 2$, equals $\sum_{k \in K} 2 c_k^2 \phi_k(x) \phi_k(x')$; thus the $\phi_k$ are natural orbitals with spatial occupations $2 c_k^2$, and each spin-orbital $\phi_k \alpha$ and $\phi_k \beta$ has occupation $c_k^2$;

(c) if moreover $K$ is finite, every $\phi_k$ lies in $H^1(\mathbb{R}^3)$, and $v \in L^{3/2}(\mathbb{R}^3) + L^{\infty}(\mathbb{R}^3)$ is real, then for $H = \sum_{i=1}^{2} \big(-\tfrac{1}{2}\Delta_{x_i} + v(x_i)\big) + |x_1 - x_2|^{-1}$ one has

$$
\langle \Psi, H \Psi \rangle = 2 \sum_{k} c_k^2 h_{kk} + \sum_{k,l} c_k c_l \iint \frac{\phi_k(x)\phi_l(x)\phi_k(y)\phi_l(y)}{|x-y|} \, dx \, dy,
$$

where $h_{kk} = \frac{1}{2}\lVert \nabla \phi_k \rVert^2 + \int v \phi_k^2$; the energy is therefore an explicit functional of the natural orbitals and the signed coefficients $c_k$.

## Context

Lowdin and Shull showed that natural orbitals bring two-electron wavefunctions to a diagonal form, which made natural orbitals the preferred basis for rapidly convergent configuration interaction in helium-like systems. The energy formula is the prototype of natural-orbital functionals, and its dependence on the signs of the $c_k$ is the origin of phase dilemmas in such functionals.

## Depends on

None.

## Proof depends on

None.

## Expansion

The integral operator $(T f)(x) = \int \Psi(x,y) f(y) \, dy$ is Hilbert-Schmidt with $\lVert T \rVert_{HS} = 1$, and it is self-adjoint and real because $\Psi$ is real and symmetric. The spectral theorem for compact self-adjoint operators gives real eigenvalues $c_k$ and an orthonormal eigenbasis, which can be chosen real since $T$ commutes with complex conjugation; expanding the kernel gives (a), and $\sum c_k^2 = \lVert T \rVert_{HS}^2 = 1$. Part (b) is the computation $\int \Psi(x,y)\Psi(x',y)\,dy = (T^2)(x,x')$. Part (c) uses orthonormality to collapse the one-body terms and Hardy-type bounds to make every integral finite. Prerequisites are Hilbert-Schmidt integral operators on $L^2$, the compact spectral theorem with real eigenfunctions, $H^1$ form bounds for Coulomb and $L^{3/2} + L^{\infty}$ potentials, and spin-singlet bookkeeping.

## Sources

- [P.-O. Lowdin and H. Shull, Natural orbitals in the quantum theory of two-electron systems, Phys. Rev. 101 (1956) 1730-1739](https://doi.org/10.1103/PhysRev.101.1730)
