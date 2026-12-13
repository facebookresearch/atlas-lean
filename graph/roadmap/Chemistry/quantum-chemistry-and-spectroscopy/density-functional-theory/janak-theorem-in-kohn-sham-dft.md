# Janak's theorem in Kohn–Sham density-functional theory

In Kohn–Sham theory with fractional occupation numbers, the derivative of the total energy with respect to the occupation of an orbital, at fixed orbitals, is the expectation of the effective Hamiltonian in that orbital. If the orbitals are self-consistent it equals the orbital's eigenvalue, $\partial E/\partial n_i=\varepsilon_i$, and the same formula holds along $C^1$ self-consistent families with occupations strictly between $0$ and $1$.

Setting (finite-dimensional discretization), as on the page [Kohn–Sham energy with fractional occupations](fractional-occupation-kohn-sham-functional.md). Let $\mathfrak h=\mathbb C^d$ be a one-particle space (a finite orbital basis or real-space grid), $h$ a Hermitian operator on $\mathfrak h$ (the discretized $-\frac12\Delta$ plus external potential, in Hartree atomic units), and $G$ a real $C^1$ function on Hermitian $d\times d$ matrices (for Kohn–Sham, $G(\gamma)=J(\rho_\gamma)+E_{\mathrm{xc}}(\rho_\gamma)$, Hartree plus exchange–correlation energy of the density $\rho_\gamma$, a linear function of $\gamma$). Write $\nabla G(\gamma)$ for the Hermitian matrix with $\frac d{dt}G(\gamma+tA)|_{t=0}=\operatorname{tr}(\nabla G(\gamma)A)$, and $h_\gamma=h+\nabla G(\gamma)$ for the effective (Kohn–Sham) Hamiltonian. For $M\le d$, occupations $n\in[0,1]^M$ and an orthonormal family $\varphi_1,\dots,\varphi_M$ put

$$\gamma=\sum_{i=1}^Mn_i|\varphi_i\rangle\langle\varphi_i|,\qquad E(n,\varphi)=\sum_{i=1}^Mn_i\langle\varphi_i,h\varphi_i\rangle+G(\gamma).$$

Theorem.

1. For fixed $\varphi$, $\dfrac{\partial E}{\partial n_i}(n,\varphi)=\langle\varphi_i,h_\gamma\varphi_i\rangle$.
2. If $\varphi$ is self-consistent, $h_\gamma\varphi_i=\varepsilon_i\varphi_i$ for all $i$, then $\dfrac{\partial E}{\partial n_i}(n,\varphi)=\varepsilon_i$.
3. If $U\subset(0,1)^M$ is open and $n\mapsto\varphi(n)$ is a $C^1$ map into orthonormal families that are self-consistent for every $n\in U$, with eigenvalues $\varepsilon_i(n)$, then $\mathcal E(n)=E(n,\varphi(n))$ satisfies $\dfrac{\partial\mathcal E}{\partial n_i}(n)=\varepsilon_i(n)$ on $U$.

## Context

Graduate. Janak's theorem gives Kohn–Sham eigenvalues an exact meaning as occupation derivatives, the density-functional analogue of [Koopmans' theorem](../hartree-fock-theory/koopmans-theorem.md) in Hartree–Fock theory. For the exact functional, the energy at fractional electron number is the lower convex envelope of the integer energies, hence linear between consecutive integers when these energies are convex ([Perdew–Parr–Levy–Balduz](pplb-fractional-electron-derivative-discontinuity.md)), and the abstract of Perdew, Parr, Levy and Balduz states that as the electron number increases through an integer $M$ the highest occupied Kohn–Sham orbital energy jumps from $E_M-E_{M-1}$ to $E_{M+1}-E_M$. For finite bound systems, with the usual choice of a potential that vanishes at infinity, the eigenvalue of the uppermost occupied orbital is minus the exact ionization energy, $\varepsilon_{\mathrm{HOMO}}=-I$ (for the hydrogen atom $-\frac12$, with $I=\frac12$); this is the relation proved by Almbladh and von Barth, up to their sign convention; Perdew and Levy draw the consequences of the derivative discontinuity for band gaps (abstract of their paper).

## Depends on

- [Kohn–Sham equations](kohn-sham-equations.md)
- [Kohn–Sham energy with fractional occupations](fractional-occupation-kohn-sham-functional.md)

## Proof depends on

None.

## Expansion

Part 1: $\gamma$ depends linearly on $n$ with $\partial\gamma/\partial n_i=|\varphi_i\rangle\langle\varphi_i|$, so the chain rule gives $\langle\varphi_i,h\varphi_i\rangle+\operatorname{tr}(\nabla G(\gamma)|\varphi_i\rangle\langle\varphi_i|)=\langle\varphi_i,h_\gamma\varphi_i\rangle$. Part 2 follows from part 1 and $\|\varphi_i\|=1$. Part 3: by the chain rule $\partial_i\mathcal E=\partial_{n_i}E+\sum_jD_{\varphi_j}E[\partial_i\varphi_j]$, and the orbital derivative is $D_{\varphi_j}E[\delta]=2n_j\operatorname{Re}\langle\delta,h_\gamma\varphi_j\rangle=2n_j\varepsilon_j\operatorname{Re}\langle\delta,\varphi_j\rangle$ by self-consistency; differentiating $\|\varphi_j(n)\|^2=1$ gives $\operatorname{Re}\langle\partial_i\varphi_j,\varphi_j\rangle=0$, so the orbital terms vanish and $\partial_i\mathcal E=\varepsilon_i$ by part 2.

## Sources

- J. F. Janak, *Proof that $\partial E/\partial n_i=\varepsilon_i$ in density-functional theory*, Physical Review B 18 (1978), no. 12, 7165–7168; the abstract states the theorem. <https://doi.org/10.1103/physrevb.18.7165>
- John P. Perdew, Robert G. Parr, Mel Levy and Jose L. Balduz, *Density-Functional Theory for Fractional Particle Number: Derivative Discontinuities of the Energy*, Physical Review Letters 49 (1982), no. 23, 1691–1694; abstract. <https://doi.org/10.1103/physrevlett.49.1691>
- John P. Perdew and Mel Levy, *Physical Content of the Exact Kohn-Sham Orbital Energies: Band Gaps and Derivative Discontinuities*, Physical Review Letters 51 (1983), no. 20, 1884–1887. <https://doi.org/10.1103/physrevlett.51.1884>
- C.-O. Almbladh and U. von Barth, *Exact results for the charge and spin densities, exchange-correlation potentials, and density-functional eigenvalues*, Physical Review B 31 (1985), no. 6, 3231–3244; abstract. <https://doi.org/10.1103/physrevb.31.3231>
