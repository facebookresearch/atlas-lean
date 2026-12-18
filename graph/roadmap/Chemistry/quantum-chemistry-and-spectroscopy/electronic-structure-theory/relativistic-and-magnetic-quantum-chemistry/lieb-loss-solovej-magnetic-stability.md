# Lieb-Loss-Solovej Stability of Matter in Magnetic Fields

For $N$ Pauli electrons and $K$ static nuclei in an arbitrary magnetic field, with the field energy added, the total energy is at least $-C(N+K)$ uniformly in the field and nuclear positions, provided $\alpha$ and $Z\alpha^2$ are below explicit constants.

Use units $\hbar=2m=e=1$, so $\alpha=1/c$. Let $N,K\ge 1$, nuclear charges $0<Z_1,\dots,Z_K\le Z$ at distinct positions $R_1,\dots,R_K\in\mathbb{R}^3$, and a vector potential $A\in L^2_{\mathrm{loc}}(\mathbb{R}^3;\mathbb{R}^3)$ with $B=\operatorname{curl}A\in L^2$. Let

$$
H_{N}=\sum_{i=1}^{N}\big(\boldsymbol{\sigma}_i\cdot(p_i+A(x_i))\big)^2+V_C,
$$

$$
V_C=-\sum_{i=1}^{N}\sum_{k=1}^{K}\frac{Z_k}{|x_i-R_k|}+\sum_{1\le i<j\le N}\frac{1}{|x_i-x_j|}+\sum_{1\le k<l\le K}\frac{Z_kZ_l}{|R_k-R_l|},
$$

acting on antisymmetric $\psi\in\bigwedge^N L^2(\mathbb{R}^3;\mathbb{C}^2)$ in its form domain.

**Theorem.** There are explicit constants $\alpha_c>0$ and $\kappa_c>0$ and, for each $Z>0$, a constant $C<\infty$ depending only on $Z$ and $\alpha$, such that if $\alpha\le\alpha_c$ and $Z\alpha^2\le\kappa_c$, then for all $N,K$, all positions $R_k$, all such $A$ and all normalized antisymmetric $\psi$,

$$
\langle\psi,H_N\psi\rangle+\frac{1}{8\pi\alpha^2}\int_{\mathbb{R}^3}|B|^2\,dx\ge-C\,(N+K).
$$

## Context

Ordinary matter is stable even when electrons with spin interact with arbitrarily strong, self-generated magnetic fields, provided the fine-structure constant and $Z\alpha^2$ are small. This extends the Dyson-Lenard and Lieb-Thirring stability theory to magnetic fields and explains why both $\alpha$ and $Z\alpha^2$ must be bounded.

## Depends on

None.

## Proof depends on

None.

## Expansion

The proof splits the kinetic energy into a part used for a Lieb-Thirring inequality and a part used for a Hardy-type bound near the nuclei. The key new ingredient is a magnetic Lieb-Thirring inequality for the Pauli operator, bounding $\sum_j|e_j|$ for negative eigenvalues of $(\boldsymbol{\sigma}\cdot(p+A))^2-U$ by $\int U^{5/2}$ plus a term $(\int|B|^2)^{3/4}(\int U^4)^{1/4}$, which the field energy absorbs. Electrostatic inequalities reduce the many-body Coulomb potential to a one-body potential concentrated near nuclei, and a localization near each nucleus uses the one-electron magnetic stability to control the singularity, requiring $Z\alpha^2$ small. Prerequisites are the magnetic Lieb-Thirring inequality, the Lieb-Yau electrostatic inequality, IMS localization, and Birman-Schwinger bounds for the Pauli operator.

## Sources

- [E. H. Lieb, M. Loss and J. P. Solovej, Stability of matter in magnetic fields, Phys. Rev. Lett. 75 (1995) 985-989](https://doi.org/10.1103/PhysRevLett.75.985)
