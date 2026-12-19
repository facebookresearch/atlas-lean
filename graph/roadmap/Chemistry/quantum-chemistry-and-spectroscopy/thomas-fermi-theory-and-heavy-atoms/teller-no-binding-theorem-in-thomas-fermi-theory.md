# Teller's no-binding theorem in Thomas–Fermi theory

In Thomas–Fermi theory no molecule is stable: the neutral Thomas–Fermi energy of any configuration of two or more nuclei, including nuclear repulsion, is strictly larger than the sum of the neutral Thomas–Fermi energies of the separated atoms.

Units and functional. Use Hartree atomic units $\hbar=m_e=e=1$ (kinetic energy $-\frac12\Delta$), $q\ge1$ spin states, and the Thomas–Fermi functional $\mathcal E^{\mathrm{TF}}$ with constant $\gamma_q$, nuclear potential $V$, nuclear repulsion $U$ and energy $E^{\mathrm{TF}}(\lambda;Z_1,\dots,Z_K;R_1,\dots,R_K)$ of the linked Thomas–Fermi functional page. Write

$$E^{\mathrm{TF}}(Z_1,\dots,Z_K;R_1,\dots,R_K)=E^{\mathrm{TF}}\Big(\sum_kZ_k;Z_1,\dots,Z_K;R_1,\dots,R_K\Big)$$

for the neutral energy, and $e(Z)$ for the neutral atomic energy, so that $e(Z)=e(1)Z^{7/3}$ by the scaling identity on that page.

Theorem. For every $K\ge2$, all $Z_k > 0$ and all distinct $R_k$,

$$E^{\mathrm{TF}}(Z_1,\dots,Z_K;R_1,\dots,R_K) > \sum_{k=1}^Ke(Z_k).$$

## Context

Graduate/research. Teller's argument was made rigorous by Lieb and Simon, who also proved that the neutral minimizer exists and is unique. The theorem shows Thomas–Fermi theory cannot describe chemical bonding, but it is a key input in the Lieb–Thirring proof of the stability of matter, where it reduces the molecular problem to atoms.

## Depends on

- [Thomas–Fermi functional and energy](thomas-fermi-functional-and-energy.md)

## Proof depends on

None.

## Expansion

Existence and uniqueness of the neutral minimizer $\rho$ follow from strict convexity and weak lower semicontinuity of $\mathcal E^{\mathrm{TF}}$; it satisfies the Thomas–Fermi equation $\frac53\gamma_q\rho^{2/3}=\phi$, where $\phi=V-|\cdot|^{-1}*\rho\ge0$ is the Thomas–Fermi potential. A Feynman–Hellmann argument gives $\partial E^{\mathrm{TF}}/\partial Z_K=\lim_{x\to R_K}\big(\phi(x)-Z_K/|x-R_K|\big)$. The maximum principle for $-\Delta\phi+4\pi(\frac3{5\gamma_q})^{3/2}\phi^{3/2}=4\pi\sum_kZ_k\delta_{R_k}$ shows that $\phi$ is strictly increasing in each nuclear charge, so near $R_K$ the molecular potential strictly exceeds the potential of the isolated atom $K$ with the same charge. Integrating $\partial/\partial Z_K$ from $0$ to $Z_K$ gives $E^{\mathrm{TF}}(\text{all }K)-E^{\mathrm{TF}}(\text{first }K-1) > e(Z_K)$, and induction on $K$ finishes the proof. Missing prerequisites: existence and uniqueness of the neutral Thomas–Fermi minimizer, the Thomas–Fermi equation, and a comparison principle for the semilinear equation above.

## Sources

- Edward Teller, *On the Stability of Molecules in the Thomas-Fermi Theory*, Reviews of Modern Physics 34 (1962), no. 4, 627–631. <https://doi.org/10.1103/revmodphys.34.627>
- Elliott H. Lieb and Barry Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, Advances in Mathematics 23 (1977), no. 1, 22–116. <https://doi.org/10.1016/0001-8708(77)90108-6>
