# Graph closure commutes with reducing blocks

Let $A$ be a densely defined closable operator on the separable complex Hilbert space $H=\bigoplus_j H_j$. Closability means that the closure of the graph of $A$ in $H\times H$ is the graph of an operator $\overline A$. Suppose each orthogonal projection $P_j$ maps $D(A)$ into itself and $AP_j=P_jA$ on $D(A)$. Write $A_j$ for the part of $A$ in $H_j$, with domain $D(A)\cap H_j$.

Each $P_j$ preserves $D(\overline A)$ and commutes with $\overline A$ on that domain. The operators $A_j$ are closable in their respective Hilbert spaces, and their graph closures satisfy

$$\overline A=\bigoplus_j\overline{A_j}.$$

The equality includes the domains; on the right the image sequence $(\overline{A_j}u_j)_j$ must be square summable.

## Depends on

- [Domain of a countable orthogonal sum of operators](domain-of-a-countable-orthogonal-sum-of-operators.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Closedness of a partial linear map](../closed-partial-linear-map.md)
- [Orthogonal projection](../../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)

## Proof depends on

- [Restriction to reducing summands](restriction-to-reducing-summands.md): project both entries of any convergent graph sequence: continuity of $P_j$ and $AP_j=P_jA$ give a graph sequence for $A_j$ converging to the projected pair. Conversely a limit of graph pairs in $H_j$ also belongs to the closure of the full graph.
- [Reconstruction of a closed operator from its blocks](reconstruction-of-a-closed-operator-from-its-blocks.md): after identifying the closed parts on the individual summands, apply closed-operator reconstruction to $\overline A$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=102), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.2, graph closure, p. 72; §2.5, Lemma 2.25, (2.101)–(2.102), projection of graph approximants in the last paragraph of the proof, p. 90.
- Pinned Mathlib: [mem_closure_iff_seq_limit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sequences.lean#L108-L110 "mem_closure_iff_seq_limit") gives the sequence criterion for the graph closures in these Hilbert products.
- Pinned Mathlib: [LinearPMap.IsClosable.graph_closure_eq_closure_graph](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/LinearPMap.lean#L103-L104 "LinearPMap.IsClosable.graph_closure_eq_closure_graph") identifies the graph of the closure when a partial map is closable; it does not decompose it into summands.
