# Ruskai–Sigal finiteness theorem for negative molecular ions

For fixed nuclei, only finitely many electrons can be bound: there is $N_c < \infty$ such that for every $N\ge N_c$ the clamped-nuclei Hamiltonian of $N$ electrons has no eigenvalue below its essential spectrum, so $E_N=E_{N-1}$.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$ with electron kinetic energy $-\frac12\Delta$. Fix $q\ge1$ spin states and $K\ge1$ nuclei with charges $Z_k > 0$ at distinct positions $R_k$. For $M\ge1$ let $H_M$ be the clamped-nuclei electronic Hamiltonian (nuclear repulsion included) on $H^2\cap L^2_{\mathrm{as}}((\mathbb R^3\times\{1,\dots,q\})^M)$, $E_M=\inf\operatorname{spec}H_M$, and $E_0$ the nuclear repulsion, so that $\sigma_{\mathrm{ess}}(H_M)=[E_{M-1},\infty)$.

Theorem. There is an integer $N_c=N_c(Z_1,\dots,Z_K,R_1,\dots,R_K) < \infty$ such that for all $N\ge N_c$,

$$\operatorname{spec}(H_N)\cap(-\infty,E_{N-1})=\varnothing,\qquad\text{equivalently}\qquad E_N=E_{N-1}.$$

Consequently the sequence $E_N$ is nonincreasing and eventually constant.

## Context

Graduate/research. Ruskai and Sigal proved finiteness of the number of electrons an atom can bind, by different localization methods. For fermionic electrons and molecules, finiteness also follows from Lieb's excess-charge bound $N < 2Z_{\mathrm{tot}}+K$ for the existence of a ground state, which gives the explicit choice $N_c=\lceil2Z_{\mathrm{tot}}+K\rceil$. The two formulations are equivalent: if no eigenvalue lies below $E_{N-1}$, then $E_N=\inf\operatorname{spec}H_N=\inf\sigma_{\mathrm{ess}}=E_{N-1}$, and conversely.

## Depends on

- [HVZ essential spectrum theorem for molecular Hamiltonians](hvz-essential-spectrum-theorem-for-molecules.md)

## Proof depends on

- [HVZ essential spectrum theorem for molecular Hamiltonians](hvz-essential-spectrum-theorem-for-molecules.md)
- [Kato–Rellich essential self-adjointness of molecular Coulomb Hamiltonians](kato-rellich-self-adjointness-of-molecular-hamiltonians.md)
- [Lieb's $N < 2Z+K$ excess-charge bound for atoms and molecules](lieb-excess-charge-bound-for-molecules.md)

## Expansion

Localize configuration space with a partition of unity according to which electron is farthest from the nuclei and how far it is relative to the others. In the region where the outermost electron is at distance $r$, the repulsion from the other $N-1$ electrons, which lie mostly inside radius $r$, exceeds the attraction $Z_{\mathrm{tot}}/r$ once $N$ is large compared with $Z_{\mathrm{tot}}$; the IMS localization error is of order $r^{-2}$ and is dominated for large $r$. In the complementary regions, compactness arguments as in the HVZ theorem apply. Together these show $H_N\ge E_{N-1}$ for $N$ large. Alternatively, Lieb's excess-charge bound shows directly that $E_N$ is not an eigenvalue for $N\ge2Z_{\mathrm{tot}}+K$, hence $E_N=E_{N-1}$ there. Missing prerequisites: the IMS localization formula, partitions of unity adapted to the farthest electron, and Persson's characterization of the bottom of the essential spectrum.

## Sources

- Mary Beth Ruskai, *Absence of discrete spectrum in highly negative ions*, Communications in Mathematical Physics 82 (1982), no. 4, 457–469. <https://doi.org/10.1007/bf01961235>
- I. M. Sigal, *Geometric methods in the quantum many-body problem. Nonexistence of very negative ions*, Communications in Mathematical Physics 85 (1982), 309–324. <https://doi.org/10.1007/bf01254462>
- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2009. <https://doi.org/10.1017/cbo9780511819681>
