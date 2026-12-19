# Frohlich-Lieb-Loss Stability of the Magnetic One-Electron Atom

For one Pauli electron bound to a nucleus of charge $Z$ in an arbitrary magnetic field, with the field energy included, the total energy is bounded below exactly when $Z\alpha^2$ lies below a critical value, which is positive and becomes finite as soon as the Pauli operator has a zero mode.

Use units $\hbar=2m=e=1$, so the fine-structure constant is $\alpha=1/c$. For a vector potential $A\in L^2_{\mathrm{loc}}(\mathbb{R}^3;\mathbb{R}^3)$ with $B=\operatorname{curl}A\in L^2(\mathbb{R}^3;\mathbb{R}^3)$ and a normalized spinor $\psi\in H^1(\mathbb{R}^3;\mathbb{C}^2)$ with $|A|\psi\in L^2$, define

$$
\mathcal{E}_{Z,\alpha}(\psi,A)=\big\|\boldsymbol{\sigma}\cdot(p+A)\psi\big\|^2-Z\Big\langle\psi,\frac{1}{|x|}\psi\Big\rangle+\frac{1}{8\pi\alpha^2}\int_{\mathbb{R}^3}|B|^2\,dx,
$$

where $p=-i\nabla$, $\boldsymbol{\sigma}$ are the Pauli matrices and $Z>0$. Let $e(Z,\alpha)=\inf_{\psi,A}\mathcal{E}_{Z,\alpha}(\psi,A)\in[-\infty,0]$.

**Theorem.**

1. Whether $e(Z,\alpha)>-\infty$ depends only on $Z\alpha^2$; more precisely $e(tZ,\alpha/\sqrt{t})=t^2e(Z,\alpha)$ for all $t>0$.
2. There is $z_c\in(0,\infty]$ such that $e(Z,\alpha)>-\infty$ whenever $Z\alpha^2<z_c$ and $e(Z,\alpha)=-\infty$ whenever $Z\alpha^2>z_c$.
3. If there exist $\psi_0$ with $\|\psi_0\|=1$ and $A_0$ as above with $\boldsymbol{\sigma}\cdot(p+A_0)\psi_0=0$, then $z_c\le\|B_0\|_2^2\big/\big(8\pi\langle\psi_0,|x|^{-1}\psi_0\rangle\big)<\infty$, where $B_0=\operatorname{curl}A_0$.

## Context

Spin couples electrons to magnetic fields so strongly that, without the field energy, a hydrogen-like atom has no lower bound. This theorem identifies $Z\alpha^2$ as the controlling parameter and links instability to zero modes of the Pauli operator, the first step of the stability-of-matter program in magnetic fields.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part 1 uses the joint dilation $\psi\mapsto\lambda^{3/2}\psi(\lambda\,\cdot)$, $A\mapsto\lambda A(\lambda\,\cdot)$, under which the kinetic term scales like $\lambda^2$ and both the Coulomb and field terms like $\lambda$; optimizing in $\lambda$ gives $\inf_\lambda=-(\text{linear terms})_-^2/(4\cdot\text{kinetic})$, which yields the homogeneity. Part 2 follows from monotonicity in $Z$ and the FLL lower bound, obtained by combining a Sobolev-type estimate for $\|\boldsymbol{\sigma}\cdot(p+A)\psi\|^2$ that involves $\int|B|^2$ with Hardy's inequality, valid for small $Z\alpha^2$. Part 3 inserts a zero mode: the kinetic term vanishes, so $\mathcal{E}(\lambda)=\lambda\big(\frac{1}{8\pi\alpha^2}\|B_0\|^2-Z\langle|x|^{-1}\rangle\big)\to-\infty$ when the bracket is negative. Prerequisites are the Lichnerowicz formula $(\boldsymbol{\sigma}\cdot(p+A))^2=(p+A)^2+\boldsymbol{\sigma}\cdot B$, magnetic Sobolev and Hardy inequalities, and scaling lemmas for the energy functional.

## Sources

- [J. Fröhlich, E. H. Lieb and M. Loss, Stability of Coulomb systems with magnetic fields I. The one-electron atom, Commun. Math. Phys. 104 (1986) 251-270](https://doi.org/10.1007/BF01211593)
