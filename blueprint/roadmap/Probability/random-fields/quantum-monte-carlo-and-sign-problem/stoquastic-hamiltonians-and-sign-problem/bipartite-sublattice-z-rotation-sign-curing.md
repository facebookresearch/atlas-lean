# Bipartite local Z-sublattice rotation and odd-cycle obstruction to Z-sublattice sign curing

On any bipartite graph (such as the 4-cycle), a local $Z$-sublattice rotation converts the antiferromagnetic $XX$ (or $XY$) Hamiltonian into a stoquastic, sign-free Hamiltonian, whereas odd cycles create a $\mathbb{Z}_2$-frustration invariant obstructing $Z$-sublattice curing.

Let $G = (V, E)$ be a finite simple graph and consider the antiferromagnetic $XX$ Hamiltonian (or $XY$ Hamiltonian $H_G^{XY} = +\frac{1}{2}\sum_{\{i,j\}\in E}(X_i X_j + Y_i Y_j)$) on $(\mathbb{C}^2)^{\otimes |V|}$:

$$
H_G := +\frac{1}{2} \sum_{\{i, j\} \in E} X_i X_j.
$$

1. (Bipartite sign curing / Marshall sign rule) If $G$ is bipartite with bipartition $V = A \sqcup B$ (for example, the 4-cycle $C_4$ with $A = \{1, 3\}$ and $B = \{2, 4\}$), let $U_A := \bigotimes_{v \in A} Z_v$. Then $U_A$ is a local diagonal unitary ($U_A = U_A^\dagger = U_A^{-1}$) and

$$
U_A H_G U_A^\dagger = -\frac{1}{2} \sum_{\{i, j\} \in E} X_i X_j,
$$

whose every off-diagonal matrix element in the computational $Z$-basis is $-1/2$ or $0$. Hence $U_A H_G U_A^\dagger$ is termwise stoquastic and completely sign-free ($Z(\beta) = Z_{\mathrm{bos}}(\beta)$, $\langle S \rangle = 1$), and every closed worldline loop on $G$ has even length $2k$, carrying positive matrix-element product $(-1/2)^{2k} > 0$ (SSE term weight $\frac{\beta^{2k}}{(2k)!}(-1/2)^{2k} > 0$). The same unitary $U_A$ simultaneously cures $H_G^{XY}$ while preserving any $Z_i Z_j$ interactions.
2. (Odd-cycle obstruction under $Z$-sublattice rotations) For any subset $S \subseteq V$ and corresponding local diagonal unitary $U_S = \bigotimes_{v \in S} Z_v$, the transformed edge coupling signs $\sigma_e(S) = (-1)^{|e \cap S|}$ satisfy $\prod_{e \in C} \sigma_e(S) = +1$ around every cycle $C$ of $G$. Therefore, if $G$ contains an odd cycle (such as the 3-spin triangle $C_3$), no $U_S$ can make every edge coupling negative (since $(-1)^{|C|} = -1 \ne +1$).

## Proof sketch

From the Pauli anticommutation relation $Z X Z = -X$ (and $Z Y Z = -Y$, $Z Z Z = Z$), conjugating $X_i X_j$ by $U_S = \bigotimes_{v \in S} Z_v$ multiplies it by $(-1)^{|\{i,j\} \cap S|}$. When $G = (A \sqcup B, E)$ is bipartite, every edge $\{i, j\} \in E$ has $|\{i, j\} \cap A| = 1$, flipping every $+1/2$ to $-1/2$ and producing a termwise stoquastic Hamiltonian with identical spectrum. Conversely, around any cycle $C = (v_0, v_1, \dots, v_L = v_0)$, each vertex $v_k$ belongs to exactly two edges of $C$, so $\sum_{e \in C} |e \cap S| = 2 |V(C) \cap S|$ is even and $\prod_{e \in C} (-1)^{|e \cap S|} = +1$, ruling out all-negative signs when $L$ is odd.

## Depends on

- [Negative 3-hop worldline loop and exact average sign of the antiferromagnetic 3-spin triangle](antiferromagnetic-triangle-negative-worldline-loop.md)
- [Sign-free worldline positivity for stoquastic Hamiltonians](stoquastic-sign-free-worldline-positivity.md)
- [Pauli strings and the Pauli group modulo $i$ as a Heisenberg group](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)

## Proof depends on

- [Negative 3-hop worldline loop and exact average sign of the antiferromagnetic 3-spin triangle](antiferromagnetic-triangle-negative-worldline-loop.md)
- [Sign-free worldline positivity for stoquastic Hamiltonians](stoquastic-sign-free-worldline-positivity.md)
- [Pauli strings and the Pauli group modulo $i$ as a Heisenberg group](../../../../QuantumInformation/quantum-foundations/pauli-groups-and-clifford-observables/pauli-group-modulo-i.md)
- [Unitary evolution and elementary gates](../../../../QuantumInformation/quantum-foundations/unitary-evolution-and-elementary-gates.md)

## Sources

- W. Marshall, *Antiferromagnetism*, Proceedings of the Royal Society of London A 232(1188) (1955), 48–68, §2, [DOI:10.1098/rspa.1955.0200](https://doi.org/10.1098/rspa.1955.0200).
- E. Lieb and D. Mattis, *Ordering energy levels of interacting spin systems*, Journal of Mathematical Physics 3(4) (1962), 749–751, [DOI:10.1063/1.1724276](https://doi.org/10.1063/1.1724276).
- P. Henelius and A. W. Sandvik, *Sign problem in Monte Carlo simulations of frustrated quantum spin systems*, Physical Review B 62(2) (2000), 1102–1113, §II, [DOI:10.1103/PhysRevB.62.1102](https://doi.org/10.1103/PhysRevB.62.1102).
