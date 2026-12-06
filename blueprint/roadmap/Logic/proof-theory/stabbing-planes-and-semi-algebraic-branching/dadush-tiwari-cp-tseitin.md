# Dadush–Tiwari: quasi-polynomially many cutting planes cuts suffice for bounded-degree Tseitin formulas

Let $H = (V, E)$ be a graph with $n$ vertices and maximum degree $\Delta$, and let $\ell : V \to \{0,1\}$ be a charge function of odd total weight. The Tseitin formula of $(H, \ell)$ is the CNF of the parity constraints $\sum_{e \ni v} x_e \equiv \ell(v) \pmod 2$, with one variable per edge.

Let $K \subseteq [0,1]^E$ be the polytope defined by the clause inequalities of this CNF and by $0 \le x_e \le 1$. A cutting planes refutation of length $N$ is a list of $N$ vectors $a_1, \ldots, a_N \in \mathbb{Z}^E$ such that applying the Chvátal–Gomory cuts $a_i \cdot x \le \lfloor \max a_i \cdot x \rfloor$ to $K$ one after another, each maximum taken over the current set, leaves the empty set.

**Theorem.** The Tseitin formula of $(H, \ell)$ has a cutting planes refutation of length $2^{\Delta} (n\Delta)^{O(\log n)}$.

For bounded-degree graphs this length is quasi-polynomial. This refutes the conjecture that Tseitin formulas are exponentially hard for cutting planes.

## Expansion

- *Length, not bit size.* The theorem counts cuts. The source notes that, for a rational polytope, a recompilation theorem of Cook, Coullard and Turán turns such a list into a certified refutation of the same length whose bit size is polynomial in the length and in the size of the input. That recompilation is not reproduced here.
- *Disconnected graphs.* Some connected component has odd total charge, and refuting the Tseitin formula of that component refutes the whole formula within the same bound.

## Depends on

Finite graphs, CNF formulas, and Chvátal–Gomory cuts, as defined above.

## Proof sketch

The quasi-polynomial stabbing planes refutation of Tseitin formulas can be written as an enumerative branching proof. It halves the current set of vertices, branches on all possible values of the number of true edges crossing each relevant cut, and at the end branches on the values of the edges at a single vertex. This tree has $2^{\Delta}(n\Delta)^{O(\log n)}$ nodes. Serializing it into Chvátal–Gomory cuts gives a cutting planes refutation whose length is at most twice its number of nodes.

## Proof depends on

- [Stabbing planes refute Tseitin formulas in quasi-polynomial size](sp-tseitin-quasipoly.md). That page describes the same recursion with threshold queries organized as binary searches, for connected graphs. The enumerative form used here, which branches on all values of each cut sum, is the description in Section 4.1 of the source.
- [Dadush–Tiwari: enumerative branching proofs serialize into Chvátal–Gomory cuts](enumerative-branching-proofs-to-cg-cuts.md)

## Sources

- D. Dadush, S. Tiwari, "On the complexity of branching proofs", CCC (2020), LIPIcs 169, Art. 34, doi:10.4230/LIPIcs.CCC.2020.34:
  - Chvátal–Gomory cuts and cutting planes proofs as lists of cuts, including the recompilation remark, pp. 34:4–34:5;
  - the conjecture, p. 34:6;
  - Theorem 3, p. 34:9;
  - Section 4.1, the proof of Theorem 3, pp. 34:33–34:34.

  In arXiv:2006.04124v1, Theorem 3 is Theorem 1.3.
