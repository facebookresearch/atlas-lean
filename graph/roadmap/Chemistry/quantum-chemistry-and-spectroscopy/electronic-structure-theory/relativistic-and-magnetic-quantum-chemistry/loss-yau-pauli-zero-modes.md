# Loss-Yau Zero Modes of the Three-Dimensional Pauli Operator

There is an explicit smooth vector potential on $\mathbb{R}^3$, square integrable with square-integrable magnetic field, for which the Weyl-Dirac operator $\boldsymbol{\sigma}\cdot(p-A)$ has a nonzero square-integrable kernel, so the corresponding Pauli operator has a zero-energy bound state.

Let $p=-i\nabla$ on $L^2(\mathbb{R}^3;\mathbb{C}^2)$ and let $\boldsymbol{\sigma}=(\sigma_1,\sigma_2,\sigma_3)$ be the Pauli matrices. Fix a unit spinor $\varphi_0\in\mathbb{C}^2$ and put $w=\langle\varphi_0,\boldsymbol{\sigma}\varphi_0\rangle\in\mathbb{R}^3$, a unit vector. Define

$$
\psi(x)=\frac{1}{(1+|x|^2)^{3/2}}\,\big(\mathbf{1}+i\,\boldsymbol{\sigma}\cdot x\big)\varphi_0,
$$

$$
A(x)=\frac{3}{(1+|x|^2)^2}\Big((1-|x|^2)\,w+2(w\cdot x)\,x+2\,w\times x\Big).
$$

**Theorem.** $\psi\in C^\infty\cap H^1(\mathbb{R}^3;\mathbb{C}^2)$ is nonzero, $A\in C^\infty(\mathbb{R}^3;\mathbb{R}^3)\cap L^2(\mathbb{R}^3;\mathbb{R}^3)$ with $B=\operatorname{curl}A\in L^2(\mathbb{R}^3;\mathbb{R}^3)$, and

$$
\boldsymbol{\sigma}\cdot(p-A)\,\psi=0 .
$$

Consequently $\psi$ is a zero-energy eigenfunction of the Pauli operator $\big(\boldsymbol{\sigma}\cdot(p-A)\big)^2$, and the field energy $\int|B|^2$ is finite.

## Context

Zero modes of the Pauli operator are the mechanism behind magnetic instability of atoms when $Z\alpha^2$ is large: they let an electron collapse onto a nucleus at zero kinetic cost. Their existence shows that the critical value of $Z\alpha^2$ in the one-electron magnetic stability problem is finite.

## Depends on

None.

## Proof depends on

None.

## Expansion

A direct computation using $\boldsymbol{\sigma}\cdot\nabla(\boldsymbol{\sigma}\cdot x)=3$ and $\nabla(1+|x|^2)^{-3/2}=-3x(1+|x|^2)^{-5/2}$ gives $\boldsymbol{\sigma}\cdot p\,\psi=\frac{3}{1+|x|^2}\psi$. For any nonzero spinor $\chi$ one has $(\boldsymbol{\sigma}\cdot\langle\chi,\boldsymbol{\sigma}\chi\rangle)\chi=|\chi|^2\chi$, so choosing $A=\frac{3}{1+|x|^2}\langle\psi,\boldsymbol{\sigma}\psi\rangle/|\psi|^2$ gives $\boldsymbol{\sigma}\cdot A\,\psi=\frac{3}{1+|x|^2}\psi$ and hence the zero-mode equation; expanding $\langle(\mathbf{1}+i\boldsymbol{\sigma}\cdot x)\varphi_0,\boldsymbol{\sigma}(\mathbf{1}+i\boldsymbol{\sigma}\cdot x)\varphi_0\rangle$ yields the displayed formula. The decay $|\psi|\sim|x|^{-2}$, $|A|\sim|x|^{-2}$ and $|B|\sim|x|^{-3}$ gives the integrability claims. Prerequisites are Pauli-matrix identities ($\sigma_j\sigma_k=\delta_{jk}+i\epsilon_{jkl}\sigma_l$ and the spinor identity above) and elementary integrability of power-law decaying smooth functions on $\mathbb{R}^3$.

## Sources

- [M. Loss and H.-T. Yau, *Stability of Coulomb systems with magnetic fields: III. Zero energy bound states of the Pauli operator*, Commun. Math. Phys. 104 (1986), 283–290](https://doi.org/10.1007/BF01211595)
