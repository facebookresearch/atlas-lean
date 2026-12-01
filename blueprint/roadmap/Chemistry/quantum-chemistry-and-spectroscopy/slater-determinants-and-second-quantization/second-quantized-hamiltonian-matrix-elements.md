# Matrix elements of the second-quantized Hamiltonian

On each sector with $N\ge1$ particles, the second-quantized electronic Hamiltonian of smooth, rapidly decaying orthonormal orbitals has the matrix elements of the electronic Hamiltonian between the corresponding Slater determinants. The full energy-form statement for admissible orbitals, under Expansion, remains mandatory for this page.

The operator statement below is its source-facing specialization and does not by itself complete the page.

Fix nuclei and a finite orthonormal family $\varphi_1,\dots,\varphi_M$ of spin-orbitals whose spin components are Schwartz functions on $\mathbb R^3$, and let $\hat H$ be the second-quantized electronic Hamiltonian built from them (without $V_{NN}$). For $1\le N\le M$ and an occupation vector $n$ with $\sum_jn_j=N$, let $\Phi_n$ be the Slater determinant of the occupied orbitals in increasing order. Then for all such $n,n'$

$$
\langle n|\hat H|n'\rangle=\langle\Phi_n,\hat H_{\mathrm{el}}\Phi_{n'}\rangle,
$$

where $\hat H_{\mathrm{el}}$ is the clamped-nuclei electronic Hamiltonian. The determinants $\Phi_n$ form an orthonormal basis of their span $V_N$, so the restriction of $\hat H$ to the $N$-particle sector of $\mathcal F_M$ is unitarily equivalent to the compression of $\hat H_{\mathrm{el}}$ to $V_N$. It identifies only this compression, not an invariant subspace of the continuum problem. If $V_{NN}$ is added, it is added on both sides.

## Context

Undergraduate/graduate. This justifies replacing the electronic problem in a finite basis by a finite matrix problem on qubits. The configuration-interaction and Møller–Plesset pages use the required form-domain statement under Expansion for general admissible orbital families.

## Depends on

- [Second-quantized electronic Hamiltonian](second-quantized-electronic-hamiltonian.md)
- [Clamped-nuclei electronic Hamiltonian](../molecular-hamiltonian-and-born-oppenheimer/clamped-nuclei-electronic-hamiltonian.md)
- [Energy form of Slater determinants](energy-form-of-slater-determinants.md)

## Proof depends on

- [Canonical anticommutation relations](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/canonical-anticommutation-relations.md)

## Expansion

Orthonormality of the $\Phi_n$: the overlap of two determinants is the determinant of orbital overlaps, which is $1$ for equal occupation sets and has a zero row otherwise. Compute $\langle n|a_p^\dagger a_q|n'\rangle$ and $\langle n|a_p^\dagger a_q^\dagger a_ra_s|n'\rangle$ with the anticommutation relations: they vanish unless $n'$ differs from $n$ in at most one, respectively two, occupied orbitals. In the surviving cases the parity signs from moving operators past occupied lower modes equal the signs from sorting the replaced rows of the determinant into increasing order, and with $h_{pqrs}=g_{pqsr}$ and the pair factor $\frac12$ the coefficients reproduce the Slater–Condon expressions of the energy-form page with $h_{pq}$ and $g_{pqrs}$. The operator statement then follows from the operator statement of the energy-form page, since for Schwartz orbitals the one-electron form $h_{pq}$ of the second-quantized Hamiltonian equals the operator integral by integration by parts.

### Required form-domain statement retained for expansion

This statement is part of this page and is required. A formalization that proves only the operator statement above, or any Schwartz-only version, does not complete this page and does not acquire credit for it; it may be linked as this page only once the following statement is proved. The configuration-interaction and Møller–Plesset pages use it for general admissible orbital families.

Fix nuclei and a finite orthonormal family $\varphi_1,\dots,\varphi_M$ of admissible spin-orbitals with finite pair integrals, and let $\hat H$ be the second-quantized electronic Hamiltonian built from them (without $V_{NN}$). For $1\le N\le M$ and an occupation vector $n$ with $\sum_jn_j=N$, let $\Phi_n$ be the Slater determinant of the occupied orbitals in increasing order. Then for all such $n,n'$

$$
\langle n|\hat H|n'\rangle=\mathcal E_R(\Phi_n,\Phi_{n'}),
$$

where $\mathcal E_R$ is the electronic energy form. The determinants $\Phi_n$ form an orthonormal basis of their span $V_N$, so the restriction of $\hat H$ to the $N$-particle sector of $\mathcal F_M$ is unitarily equivalent to the matrix of $\mathcal E_R$ on $V_N$ (the finite compression of the form). It identifies only this compression, not an invariant subspace of the continuum problem. If $V_{NN}$ is added, it is added on both sides.

For Schwartz orbitals $\mathcal E_R$ is the operator pairing, so the operator statement is the instance of this statement for Schwartz orbitals; it does not imply this one.

Proof: the same sign bookkeeping, with the coefficients taken from the required form-domain statement of the energy-form page.

Provenance: the lecture notes show that the second-quantized one-electron operator has the same matrix elements between determinants as the first-quantized one and state the two-electron analogue, leaving its proof as an exercise; Cao and coauthors give the finite-basis Hamiltonian in their Eq. (101) with integrals as in their Eq. (103), the kinetic sign being that of their Eqs. (6) and (100) and of Whitfield and coauthors' Eq. (3), not the plus sign printed in their Eq. (102). The operator statement is that correspondence on a precise class of orbitals; the form-domain statement, for admissible orbitals in the form sense, is this page's translation of it, obtained with the required form-domain statement of the energy-form page as above.

## Sources

- Krzysztof Szalewicz et al., *Advanced Molecular Science: Electronic Structure Theory*, lecture notes, University of Delaware (dated December 17, 2017), §V.C (pp. 30–31), the paragraph concluding that the second-quantized form of $\hat F$ gives the same matrix elements as the first-quantized form. [physics.udel.edu/~szalewic/teach/838-17/lectures.pdf](https://www.physics.udel.edu/~szalewic/teach/838-17/lectures.pdf)
- Yudong Cao, Jonathan Romero, Jonathan P. Olson, Matthias Degroote, Peter D. Johnson, Mária Kieferová, Ian D. Kivlichan, Tim Menke, Borja Peropadre, Nicolas P. D. Sawaya, Sukin Sim, Libor Veis and Alán Aspuru-Guzik, *Quantum Chemistry in the Age of Quantum Computing*, Chem. Rev. 119 (2019) 10856–10915, <https://doi.org/10.1021/acs.chemrev.8b00803>; numbers from arXiv:1812.09976v2, Appendix C.2, Eq. (101). <https://arxiv.org/abs/1812.09976v2>
