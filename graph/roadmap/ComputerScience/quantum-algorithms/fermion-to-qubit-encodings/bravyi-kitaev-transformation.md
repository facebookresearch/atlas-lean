# Bravyi–Kitaev transformation

The Bravyi–Kitaev transformation encodes occupation numbers into qubits that store parities of dyadic blocks of modes, given by a recursively defined binary matrix.

Define binary matrices $\beta_r$ of size $2^{r-1}\times2^{r-1}$ over $\mathbb F_2$ by $\beta_1=(1)$ and

$$
\beta_{r+1}=\begin{pmatrix}\beta_r&0\\E_r&\beta_r\end{pmatrix},
$$

where $E_r$ is the $2^{r-1}\times2^{r-1}$ matrix whose last row is all ones and whose other rows are zero. For $M=2^{r-1}$ modes the Bravyi–Kitaev encoding sends the occupation vector $n\in\mathbb F_2^M$ to $b=\beta_rn$, that is $b_k=\sum_{l=1}^{k}[\beta_r]_{kl}n_l\bmod2$, a sum over the modes $l\le k$, and the Bravyi–Kitaev map is the unitary $\Phi_{\mathrm{BK}}:|n_1\cdots n_M\rangle\mapsto|b_1\rangle\otimes\cdots\otimes|b_M\rangle$; fermionic operators are transported as $\Phi_{\mathrm{BK}}a_j^\dagger\Phi_{\mathrm{BK}}^{-1}$. Each $\beta_r$ is lower unitriangular, hence invertible over $\mathbb F_2$, so $\Phi_{\mathrm{BK}}$ permutes the computational basis. In this ordering $b_M$ is the total parity; for $M=1$ the encoding is the identity on occupations.

## Context

Graduate. Bravyi and Kitaev introduced the encoding; Seeley, Richard and Love worked it out for electronic-structure Hamiltonians, where each transported creation or annihilation operator acts nontrivially on $O(\log M)$ qubits as $M\to\infty$, compared with $O(M)$ for Jordan–Wigner (an asymptotic statement proved there with parity, update and flip sets, not part of this definition). The four-qubit hydrogen-molecule Hamiltonian of the review of Cao, Aspuru-Guzik and coauthors (Eqs. (104)–(107)) is written in this encoding: term by term, its Pauli strings are those of Eq. (79) of Seeley, Richard and Love with every qubit index raised by one. The encoding is canonical fermion-to-qubit algebra.

## Depends on

- [Fermionic creation and annihilation operators](../../../Physics/quantum-mechanics/finite-fermionic-fock-space/fermionic-creation-and-annihilation-operators.md)

## Proof depends on

None.

## Expansion

A definition. Unitriangularity holds by induction from the block form. Seeley, Richard and Love count orbitals and qubits from $0$, sum over all columns (Eq. (23)) and label matrices by dimension: mode $j$, qubit $k$ and $\beta_r$ here are orbital $j-1$, qubit $k-1$ and $\beta_{2^{r-1}}$ there, and with this shift $\Phi_{\mathrm{BK}}$ is the map of that article, whose creation operators (its Eqs. (1)–(4)) carry the same sign $(-1)^{\sum_{l<j}n_l}$ as the operators $a_j^\dagger$ transported here. The article writes kets, tensor products and arrays with the highest index first (Eqs. (1), (8) and (29)), so in Fig. 2 the ones of $E_r$ fill the first row of the upper right block. The arrays of Eqs. (98)–(99) of arXiv:1812.09976v2 are those of Fig. 2 and Eq. (29); read with the highest index first, the sum after Eq. (96), printed over $l\le k$, is the sum above. A correction to arXiv:1812.09976v2: its displayed $8\times8$ example, labelled $\beta_3$, is the fourth matrix of the stated recursion.

## Sources

- Jacob T. Seeley, Martin J. Richard and Peter J. Love, *The Bravyi-Kitaev transformation for quantum computation of electronic structure*, J. Chem. Phys. 137 (2012) 224109; numbers from arXiv:1208.5986v1, §II, Eqs. (1)–(4) and (8), §III.B, Eq. (23) and Fig. 2, §§IV–V with Eq. (29), and §VII.B, Eq. (79). <https://arxiv.org/abs/1208.5986v1>
- Yudong Cao, Jonathan Romero, Jonathan P. Olson, Matthias Degroote, Peter D. Johnson, Mária Kieferová, Ian D. Kivlichan, Tim Menke, Borja Peropadre, Nicolas P. D. Sawaya, Sukin Sim, Libor Veis and Alán Aspuru-Guzik, *Quantum Chemistry in the Age of Quantum Computing*, Chem. Rev. 119 (2019) 10856–10915, <https://doi.org/10.1021/acs.chemrev.8b00803>; numbers from arXiv:1812.09976v2, Appendix B.2, Eqs. (96)–(99), and Appendix C.3, Eqs. (104)–(107). <https://arxiv.org/abs/1812.09976v2>
