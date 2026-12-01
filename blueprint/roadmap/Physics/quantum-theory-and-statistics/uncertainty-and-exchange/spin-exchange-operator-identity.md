# Spin-exchange operator identity

On two spins one-half, the operator that swaps the spins equals $\tfrac12(1 + \sigma_1 \cdot \sigma_2)$. So $\sigma_1 \cdot \sigma_2$ is $+1$ on the three symmetric (triplet) states and $-3$ on the antisymmetric (singlet) state, and a coupling $-J\, S_1 \cdot S_2$ splits them by $J\hbar^2$.

**Theorem.** Let $\sigma^{(1)}, \sigma^{(2)}, \sigma^{(3)}$ be the Pauli matrices $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$, $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$, and on $\mathbb C^2 \otimes \mathbb C^2$ let $P_{12}(u \otimes v) = v \otimes u$ and $\sigma_1 \cdot \sigma_2 = \sum_{a=1}^{3} \sigma^{(a)} \otimes \sigma^{(a)}$. Then:

1. $P_{12} = \tfrac12\,(1 \otimes 1 + \sigma_1 \cdot \sigma_2)$, equivalently $\sigma_1 \cdot \sigma_2 = 2P_{12} - 1$.
2. $\sigma_1 \cdot \sigma_2$ has eigenvalue $1$ on the symmetric subspace, of dimension $3$, spanned by $e_\uparrow \otimes e_\uparrow$, $e_\downarrow \otimes e_\downarrow$ and $e_\uparrow \otimes e_\downarrow + e_\downarrow \otimes e_\uparrow$, and eigenvalue $-3$ on the antisymmetric line spanned by $e_\uparrow \otimes e_\downarrow - e_\downarrow \otimes e_\uparrow$.
3. With $S_j = \tfrac\hbar2 \sigma_j$ and $S = S_1 + S_2$, $S_1 \cdot S_2 = \tfrac{\hbar^2}{4}(2P_{12} - 1)$ and $S \cdot S = \hbar^2 (1 + P_{12})$, which is $2\hbar^2 = 1(1+1)\hbar^2$ on the symmetric subspace and $0$ on the antisymmetric line.
4. For $J \in \mathbb R$ the operator $-J\, S_1 \cdot S_2$ has eigenvalue $-J\hbar^2/4$ on the symmetric subspace and $3J\hbar^2/4$ on the antisymmetric line.
5. On $(\mathbb C^2)^{\otimes N}$, for sites $i \ne j$, $\sigma_i \cdot \sigma_j = 2P_{ij} - 1$, where $P_{ij}$ swaps the factors $i$ and $j$; hence any Heisenberg Hamiltonian $-\sum_{i < j} J_{ij}\, \sigma_i \cdot \sigma_j$ is a real combination of transpositions and the identity, and commutes with every permutation that preserves the couplings $J_{ij}$.

The identity lets a spin-independent Hamiltonian's exchange symmetry be written as a spin operator; [the direct and exchange energies of two electrons](direct-and-exchange-energies-of-two-electrons.md) uses it to turn an orbital exchange integral into a spin coupling. That the coupling in a given magnetic material has a particular sign is an empirical matter.

## Depends on

None.

## Proof depends on

None.

## Expansion

Both sides of part 1 are linear, so it suffices to check them on the four basis products. On $e_\uparrow \otimes e_\uparrow$ the $\sigma^{(1)}$ and $\sigma^{(2)}$ terms give $e_\downarrow \otimes e_\downarrow$ and $-e_\downarrow \otimes e_\downarrow$, which cancel, and the $\sigma^{(3)}$ term gives $e_\uparrow \otimes e_\uparrow$, so the right side is $e_\uparrow \otimes e_\uparrow$. On $e_\uparrow \otimes e_\downarrow$ the $\sigma^{(1)}$ and $\sigma^{(2)}$ terms each give $e_\downarrow \otimes e_\uparrow$ and the $\sigma^{(3)}$ term gives $-e_\uparrow \otimes e_\downarrow$, so the right side is $e_\downarrow \otimes e_\uparrow$. The other two products follow by exchanging the roles of up and down. Part 2 follows because $P_{12}$ is $\pm1$ on the symmetric and antisymmetric subspaces, part 3 from $(\sigma^{(a)})^2 = 1$, and part 4 from part 3. Part 5 applies part 1 on the factors $i, j$ and the identity elsewhere. In Physlib at the linked revision, the Pauli matrices are `pauliMatrix` in [`Physlib/Relativity/PauliMatrices/Basic.lean`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/Relativity/PauliMatrices/Basic.lean), with `pauliMatrix_mul_self` and `pauliMatrix_selfAdjoint`; the tensor factors can be taken as `Matrix.kronecker` products.

## Sources

Support (read for this page):

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume III, New Millennium Edition, Basic Books, 2010, Section 12-2, Table 12-1 and Eq. (12.16), and Section 12-3, Eqs. (12.19)–(12.25); free online edition, California Institute of Technology, [Chapter 12](https://www.feynmanlectures.caltech.edu/III_12.html): for two spin-one-half particles, with the Pauli operators of Table 12-1, $\boldsymbol\sigma^{\mathrm e} \cdot \boldsymbol\sigma^{\mathrm p} = 2P_{\text{spin exch}} - 1$, where $P_{\text{spin exch}}$ interchanges the spin directions of the two particles on the four base states $|{+}{+}\rangle, |{+}{-}\rangle, |{-}{+}\rangle, |{-}{-}\rangle$; and $\boldsymbol\sigma^{\mathrm e} \cdot \boldsymbol\sigma^{\mathrm p}$ has eigenvalue $1$ on $|{+}{+}\rangle$, $|{-}{-}\rangle$ and $(|{+}{-}\rangle + |{-}{+}\rangle)/\sqrt2$ and eigenvalue $-3$ on $(|{+}{-}\rangle - |{-}{+}\rangle)/\sqrt2$ (the energies $A$ and $-3A$ of $H = A\, \boldsymbol\sigma^{\mathrm e} \cdot \boldsymbol\sigma^{\mathrm p}$).
- C. Yu, lecture notes for Physics 214A, Lecture 17, "Ferromagnetism" (2009), Eqs. (57)–(64) ([HTML version](https://webapps.ps.uci.edu/~cyu/p214A/LectureNotes/Lecture17/html_version/)): the spin exchange operator $P^\sigma = \tfrac12(1 + \vec\sigma_1 \cdot \vec\sigma_2)$ exchanges the spin coordinates of two spin-one-half particles, with $\vec\sigma_1 \cdot \vec\sigma_2$ equal to $1$ on the triplet and $-3$ on the singlet (spins $\mathbf S = \vec\sigma/2$, in units with $\hbar = 1$).
- "Pauli matrices", *Wikipedia*, revision 1385026714, section "Relation with the permutation operator" ([permanent link](https://en.wikipedia.org/w/index.php?title=Pauli_matrices&oldid=1385026714)): $P_{jk} = \tfrac12(\vec\sigma_j \cdot \vec\sigma_k + 1)$ on $\mathbb C^2 \otimes \mathbb C^2$ and its eigenvalues.

Attribution (originals were not consulted; cited for attribution only):

- P. A. M. Dirac, "Quantum mechanics of many-electron systems", *Proceedings of the Royal Society of London A* 123 (1929), 714–733, [doi:10.1098/rspa.1929.0094](https://doi.org/10.1098/rspa.1929.0094)
- W. Heisenberg, "Zur Theorie des Ferromagnetismus", *Zeitschrift für Physik* 49 (1928), 619–636, [doi:10.1007/BF01328601](https://doi.org/10.1007/BF01328601)

Scope: parts 3 to 5 (total spin, the two-spin coupling and the $N$-site form) are consequences derived on this page from part 1.
