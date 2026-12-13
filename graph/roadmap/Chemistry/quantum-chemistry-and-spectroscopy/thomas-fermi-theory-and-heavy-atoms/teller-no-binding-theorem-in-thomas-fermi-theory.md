# Teller's no-binding theorem in Thomas–Fermi theory

In Thomas–Fermi theory no molecule is stable: the neutral Thomas–Fermi energy of any configuration of two or more nuclei, including nuclear repulsion, is strictly larger than the sum of the neutral Thomas–Fermi energies of the separated atoms.

Units and functional. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$) and $q\ge1$ spin states, with the Thomas–Fermi constant $\gamma_q=\frac3{10}\big(\frac{6\pi^2}q\big)^{2/3}$ (for $q=2$, $\gamma_2=\frac3{10}(3\pi^2)^{2/3}$). For charges $Z_1,\dots,Z_K > 0$ at distinct $R_1,\dots,R_K\in\mathbb R^3$ put $V(x)=\sum_kZ_k/|x-R_k|$, $D(f,g)=\frac12\iint f(x)g(y)|x-y|^{-1}dx\,dy$, $U=\sum_{k < l}Z_kZ_l/|R_k-R_l|$, and for $\rho\ge0$ in $L^1\cap L^{5/3}(\mathbb R^3)$

$$\mathcal E^{\mathrm{TF}}(\rho)=\gamma_q\int\rho^{5/3}-\int V\rho+D(\rho,\rho)+U.$$

Let $E^{\mathrm{TF}}(Z_1,\dots,Z_K;R_1,\dots,R_K)=\inf\{\mathcal E^{\mathrm{TF}}(\rho):\int\rho=\sum_kZ_k\}$ be the neutral energy, and $e(Z)=E^{\mathrm{TF}}(Z;0)$ the neutral atomic energy, so $e(Z)=e(1)Z^{7/3}$.

Theorem. For every $K\ge2$, all $Z_k > 0$ and all distinct $R_k$,

$$E^{\mathrm{TF}}(Z_1,\dots,Z_K;R_1,\dots,R_K) > \sum_{k=1}^Ke(Z_k).$$

## Context

Graduate/research. Teller's argument was made rigorous by Lieb and Simon, who also proved that the neutral minimizer exists and is unique. The theorem shows Thomas–Fermi theory cannot describe chemical bonding, but it is a key input in the Lieb–Thirring proof of the stability of matter, where it reduces the molecular problem to atoms.

## Depends on

None.

## Proof depends on

None.

## Expansion

Existence and uniqueness of the neutral minimizer $\rho$ follow from strict convexity and weak lower semicontinuity of $\mathcal E^{\mathrm{TF}}$; it satisfies the Thomas–Fermi equation $\frac53\gamma_q\rho^{2/3}=\phi$, where $\phi=V-|\cdot|^{-1}*\rho\ge0$ is the Thomas–Fermi potential. A Feynman–Hellmann argument gives $\partial E^{\mathrm{TF}}/\partial Z_K=\lim_{x\to R_K}\big(\phi(x)-Z_K/|x-R_K|\big)$. The maximum principle for $-\Delta\phi+4\pi(\frac3{5\gamma_q})^{3/2}\phi^{3/2}=4\pi\sum_kZ_k\delta_{R_k}$ shows that $\phi$ is strictly increasing in each nuclear charge, so near $R_K$ the molecular potential strictly exceeds the potential of the isolated atom $K$ with the same charge. Integrating $\partial/\partial Z_K$ from $0$ to $Z_K$ gives $E^{\mathrm{TF}}(\text{all }K)-E^{\mathrm{TF}}(\text{first }K-1) > e(Z_K)$, and induction on $K$ finishes the proof. Missing prerequisites: the Thomas–Fermi functional and its minimizer, the Thomas–Fermi equation, and a comparison principle for the semilinear equation above.

## Sources

- Edward Teller, *On the Stability of Molecules in the Thomas-Fermi Theory*, Reviews of Modern Physics 34 (1962), no. 4, 627–631. <https://doi.org/10.1103/revmodphys.34.627>
- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>
