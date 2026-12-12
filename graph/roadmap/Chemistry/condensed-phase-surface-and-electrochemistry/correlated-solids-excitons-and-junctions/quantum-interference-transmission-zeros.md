# Orbital and Graphical Rules for Quantum-Interference Transmission Zeros

For a Hückel molecule weakly coupled to leads at atoms $r$ and $s$, the transmission is governed by the Green's-function element $G_{rs}(E)$, which vanishes exactly when the $(r,s)$ cofactor of $E-H$ vanishes; for alternant hydrocarbons, same-sublattice attachment gives a zero at the Fermi energy.

Let $H$ be a real symmetric $n\times n$ Hückel (tight-binding) matrix with orthonormal eigenvectors $C_{\cdot k}$ and eigenvalues $\varepsilon_k$, and let $E\in\mathbb R$ not be an eigenvalue of $H$. Put $G(E)=(E-H)^{-1}$. Attach wide-band leads at atoms $r\neq s$ with couplings $\gamma_L,\gamma_R>0$, so that $\Gamma_L=\gamma_Le_re_r^{\mathsf T}$, $\Gamma_R=\gamma_Re_se_s^{\mathsf T}$ and $G^{r}(E)=(E-H+\tfrac i2(\Gamma_L+\Gamma_R))^{-1}$, and let $T(E)=\mathrm{Tr}[\Gamma_LG^{r}\Gamma_RG^{a}]$.

**Theorem.** (i) $T(E)=\gamma_L\gamma_R|G^{r}_{rs}(E)|^{2}$ exactly, and

$$
\lim_{\gamma_L,\gamma_R\to0}\frac{T(E)}{\gamma_L\gamma_R}=|G_{rs}(E)|^{2},\qquad G_{rs}(E)=\frac{\operatorname{adj}(E-H)_{rs}}{\det(E-H)}=\sum_{k=1}^{n}\frac{C_{rk}C_{sk}}{E-\varepsilon_k} .
$$

Hence the leading-order transmission vanishes if and only if the cofactor $\operatorname{adj}(E-H)_{rs}$ vanishes, equivalently if and only if the orbital contributions $C_{rk}C_{sk}/(E-\varepsilon_k)$ cancel. (ii) Suppose the atoms split into two sets of equal size such that $H_{xy}=0$ whenever $x,y$ lie in the same set (an alternant hydrocarbon with all Coulomb integrals set to the reference energy $0$), and $\det H\neq0$. If $r$ and $s$ lie in the same set, then $G_{rs}(0)=0$, so the leading-order transmission at $E=0$ vanishes.

## Context

These rules explain the large conductance difference between meta- and para-connected benzene junctions and guide the design of molecular wires and switches by destructive interference; Tsuji and Hoffmann related the same zeros to the existence of Kekulé structures and diradical character after attaching the leads.

## Depends on

- [Landauer–Büttiker Formula and Fisher–Lee Transmission Relation](landauer-buttiker-fisher-lee.md)

## Proof depends on

- [Landauer–Büttiker Formula and Fisher–Lee Transmission Relation](landauer-buttiker-fisher-lee.md)

## Expansion

With rank-one $\Gamma_L,\Gamma_R$ the Fisher–Lee trace collapses to $\gamma_L\gamma_R|G^{r}_{rs}|^{2}$. Since $E$ is not an eigenvalue, $E-H$ is invertible and matrix inversion is continuous, so $G^{r}(E)\to G(E)$ as the couplings vanish; Cramer's rule gives the cofactor formula and the spectral theorem gives the orbital sum. For (ii), ordering the atoms by set writes $H=\begin{pmatrix}0&B\\B^{\mathsf T}&0\end{pmatrix}$ with $B$ square and invertible, and then $H^{-1}=\begin{pmatrix}0&(B^{\mathsf T})^{-1}\\B^{-1}&0\end{pmatrix}$, whose same-set blocks vanish. Prerequisites are the wide-band Fisher–Lee specialization, Cramer's rule and the spectral decomposition of real symmetric matrices, and block inversion for bipartite matrices; the Kekulé-structure reformulation requires additional combinatorial determinant identities.

## Sources

- K. Yoshizawa, T. Tada, A. Staykov, Orbital views of the electron transport in molecular devices, J. Am. Chem. Soc. 130 (2008) 9406–9413. [doi:10.1021/ja800638t](https://doi.org/10.1021/ja800638t)
- Y. Tsuji, R. Hoffmann, M. Strange, G. C. Solomon, Close relation between quantum interference in molecular conductance and diradical existence, Proc. Natl. Acad. Sci. USA 113 (2016) E413–E419. [doi:10.1073/pnas.1518206113](https://doi.org/10.1073/pnas.1518206113)
