# Thomas–Fermi functional and energy

The Thomas–Fermi energy at a given electron number is the infimum of the Thomas–Fermi functional, with the kinetic constant $\gamma_q$ of Hartree atomic units, over the electron densities $\rho$ on $\mathbb R^3$ of that total mass.

Units and data. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$) and $q\ge1$ spin states, with the Thomas–Fermi constant

$$\gamma_q=\frac3{10}\Big(\frac{6\pi^2}q\Big)^{2/3},$$

so that $\gamma_2=\frac3{10}(3\pi^2)^{2/3}$ for real electrons. Fix $K\ge1$ nuclei with charges $Z_1,\dots,Z_K > 0$ at distinct positions $R_1,\dots,R_K\in\mathbb R^3$, and put $Z=\sum_kZ_k$,

$$V(x)=\sum_{k=1}^K\frac{Z_k}{|x-R_k|},\qquad D(f,g)=\frac12\iint_{\mathbb R^3\times\mathbb R^3}\frac{f(x)\,g(y)}{|x-y|}\,dx\,dy,\qquad U=\sum_{1\le k < l\le K}\frac{Z_kZ_l}{|R_k-R_l|}.$$

Definition. The functional is the [Thomas–Fermi energy functional](../../../StatisticalMechanics/quantum-statistical-mechanics/stability-of-matter/thomas-fermi-energy-functional.md) $\mathcal E^{\mathrm{TF}}_\gamma$ with kinetic constant $\gamma=\gamma_q$. In the notation above, for $\rho\ge0$ in $L^1(\mathbb R^3)\cap L^{5/3}(\mathbb R^3)$,

$$\mathcal E^{\mathrm{TF}}(\rho)=\gamma_q\int_{\mathbb R^3}\rho^{5/3}\,dx-\int_{\mathbb R^3}V\rho\,dx+D(\rho,\rho)+U.$$

That page takes the infimum over all admissible densities. Here the mass is fixed: for $\lambda\ge0$ the Thomas–Fermi energy with $\lambda$ electrons is

$$E^{\mathrm{TF}}(\lambda)=E^{\mathrm{TF}}(\lambda;Z_1,\dots,Z_K;R_1,\dots,R_K)=\inf\Big\{\mathcal E^{\mathrm{TF}}(\rho):\rho\ge0,\ \rho\in L^1\cap L^{5/3},\ \int_{\mathbb R^3}\rho\,dx=\lambda\Big\}.$$

The neutral energy is $E^{\mathrm{TF}}(Z)$, the case $\lambda=Z$, and the neutral atomic energy is $e(Z)=E^{\mathrm{TF}}(Z;Z;0)$ ($K=1$, one nucleus of charge $Z$ at the origin).

Scaling. For $\mu > 0$ the substitution $\rho_\mu(x)=\mu^2\rho(\mu^{1/3}x)$ is a bijection of admissible densities with $\int\rho_\mu=\mu\int\rho$, and each of the four terms of the functional for the charges $\mu Z_k$ at the positions $\mu^{-1/3}R_k$, evaluated at $\rho_\mu$, is $\mu^{7/3}$ times the corresponding term for $Z_k$, $R_k$ at $\rho$. Hence

$$E^{\mathrm{TF}}(\mu\lambda;\mu Z_1,\dots,\mu Z_K;\mu^{-1/3}R_1,\dots,\mu^{-1/3}R_K)=\mu^{7/3}E^{\mathrm{TF}}(\lambda;Z_1,\dots,Z_K;R_1,\dots,R_K),$$

and in particular $e(Z)=e(1)\,Z^{7/3}$.

## Context

Graduate/research. The kinetic term is the energy of a free Fermi gas of density $\rho$ with $q$ spin states, and the remaining terms are the attraction of the nuclei, the classical (direct) Coulomb repulsion of the electron cloud and the repulsion of the nuclei. This is the functional studied by Lieb and Simon and surveyed by Lieb in his 1981 review, whose Section II treats Thomas–Fermi theory; with kinetic energy $-\Delta$ instead of $-\frac12\Delta$, $\gamma_q$ doubles. The pages of this topic use it in Teller's no-binding theorem, the Lieb–Simon asymptotic exactness theorem and the Thomas–Fermi–von Weizsäcker theory of Benguria, Brezis and Lieb.

## Depends on

- [Thomas–Fermi energy functional](../../../StatisticalMechanics/quantum-statistical-mechanics/stability-of-matter/thomas-fermi-energy-functional.md)

## Proof depends on

None.

## Expansion

A formalization takes $\rho$ in the cone of nonnegative functions in $L^1\cap L^{5/3}(\mathbb R^3)$, the Coulomb kernel $|x-y|^{-1}$, and the infimum over the slice $\int\rho=\lambda$ as an extended real. The scaling identity is a change of variables $x=\mu^{-1/3}y$ in each integral: $\int\rho_\mu^{5/3}=\mu^{7/3}\int\rho^{5/3}$, $\int\mu Z_k|x-\mu^{-1/3}R_k|^{-1}\rho_\mu(x)\,dx=\mu^{7/3}\int Z_k|y-R_k|^{-1}\rho(y)\,dy$, $D(\rho_\mu,\rho_\mu)=\mu^{7/3}D(\rho,\rho)$ and the nuclear repulsion scales the same way.

## Sources

- Elliott H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, Reviews of Modern Physics 53 (1981), no. 4, 603–641, §II. <https://doi.org/10.1103/revmodphys.53.603>
- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>
