# Gabriel’s finite-type criterion

Fix a field $k$ and a finite quiver $Q$ whose underlying undirected graph is nonempty and connected. Then there are only finitely many isomorphism classes of indecomposable finite-dimensional $k$-representations of $Q$ if and only if this graph is $A_n$ ($n\ge 1$), $D_n$ ($n\ge 4$), $E_6$, $E_7$ or $E_8$. The underlying graph forgets directions but keeps each edge, including loops and parallel edges.

## Depends on

- [Finite Quiver](../../../AlgebraicGeometry/not-yet-classified/quiver-git/finite-quiver.md)
- [Representations](../../../CategoryTheory/not-yet-classified/derived-quiver-stability/representations.md)
- [Indecomposable quiver representations](indecomposable.md)
- [Classification of the simply laced Dynkin diagrams](dynkin-diagrams.md)

## Proof depends on

- [The Tits form of a quiver](tits-form.md)
- [Gabriel’s positive-root correspondence](gabriel-positive-roots.md)

## Expansion

Attach the obstruction for non-Dynkin graphs over an arbitrary field: a Euclidean subquiver has infinitely many indecomposables (Krause, Theorem 5.3.1 and Proposition 5.3.2, pp. 17–19). Etingof's Problem 6.1.5 gives this obstruction only over an algebraically closed field. (not read; unverified)

- Prove that if the underlying graph of $Q$ is a simply laced Dynkin diagram ($A_n$ with $n \ge 1$, $D_n$ with $n \ge 4$, $E_6$, $E_7$, or $E_8$), then there are only finitely many isomorphism classes of indecomposable finite-dimensional $k$-representations of $Q$ ([Gabriel’s positive-root correspondence](gabriel-positive-roots.md)).
- Prove that if the underlying graph of a nonempty connected finite quiver $Q$ is not a simply laced Dynkin diagram, then $Q$ contains a subquiver $Q'$ whose underlying graph is a Euclidean diagram ($\tilde{A}_m$ with $m \ge 0$, $\tilde{D}_m$ with $m \ge 4$, $\tilde{E}_6$, $\tilde{E}_7$, or $\tilde{E}_8$) (stated without proof in Krause, 2010, arXiv:0804.1428v2, Section 5.3, proof of Corollary 5.3.3, p. 19).
- Prove that every orientation of a Euclidean diagram of type $\tilde{D}_m$ ($m \ge 4$), $\tilde{E}_6$, $\tilde{E}_7$, or $\tilde{E}_8$ has no oriented cycles (used without proof in Krause, 2010, arXiv:0804.1428v2, Section 5.3, proof of Corollary 5.3.3, p. 19).
- Prove that every finite quiver $Q'$ without oriented cycles whose underlying graph is a Euclidean diagram has infinitely many pairwise non-isomorphic indecomposable finite-dimensional $k$-representations (Krause, 2010, arXiv:0804.1428v2, Section 5.3, Theorem 5.3.1, pp. 18–19).
- Prove that every quiver $Q'$ of Euclidean type $\tilde{A}_m$ ($m \ge 0$, with any orientation) has infinitely many pairwise non-isomorphic indecomposable finite-dimensional $k$-representations (Krause, 2010, arXiv:0804.1428v2, Section 5.3, Proposition 5.3.2, p. 19).
- Prove that extending a representation $X$ of a subquiver $Q'$ of $Q$ by setting $X_i = 0$ for vertices $i \notin Q'_0$ and $X_\alpha = 0$ for arrows $\alpha \notin Q'_1$ preserves indecomposability (used without proof in Krause, 2010, arXiv:0804.1428v2, Section 5.3, proof of Corollary 5.3.3, p. 19).
- Prove that two representations of a subquiver $Q'$ of $Q$ are isomorphic over $Q'$ if and only if their zero-extensions to $Q$ are isomorphic over $Q$ (used without proof in Krause, 2010, arXiv:0804.1428v2, Section 5.3, proof of Corollary 5.3.3, p. 19).

## Sources

- P. Etingof et al., *Introduction to Representation Theory*, Student Mathematical Library 59, authors’ book copy, §2.1, Theorem 2.1.2 and footnote 1, pp. 7–8 (including the field convention for this criterion); §6.1, Problem 6.1.5 and its displayed theorem, pp. 152–153. (not read; unverified)
- H. Krause, [*Representations of quivers via reflection functors*](https://arxiv.org/pdf/0804.1428v2), Bielefeld course notes, arXiv:0804.1428v2, §5.3, Corollary 5.3.3, p. 19; the base field is arbitrary (§1, p. 1).
