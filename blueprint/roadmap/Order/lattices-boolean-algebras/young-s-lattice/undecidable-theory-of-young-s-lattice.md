# The elementary theory of Young's lattice is undecidable

The first-order theory of Young's lattice, as an ordered set, is undecidable; with the constant [1]+[1] added, already its Σ₄ part is undecidable.

Let $\mathcal P$ be the set of all integer partitions, including the empty partition, ordered by containment of their Young diagrams as on the page for [Young's lattice](young-s-lattice.md); this is Wires's notation (Section 2 of the source).

**Theorem (Wires).** The elementary (first-order) theory of [Young's lattice](young-s-lattice.md) $\mathbf Y = \langle \mathcal P, \le \rangle$ in the language of the order relation is undecidable (Theorem 3.16 of the source).

The proof goes through a sharper result: with $\mathbf Y^\ast = \langle \mathcal P, \le, [1] + [1] \rangle$, Young's lattice with a constant for the partition $(1, 1)$, the set of $\Sigma_4$ sentences true in $\mathbf Y^\ast$ is undecidable (Theorem 3.15).

Theorem 3.16 also states that this theory is "inherently non-finitely axiomatizable", a property the source derives from results of Tarski, Mostowski and Robinson on interpretations of arithmetic without defining it; that clause is left out of the statement above. Here a $\Sigma_n$ sentence is one equivalent to a prenex sentence with $n$ alternating blocks of quantifiers beginning with an existential block. The constant is needed to break the symmetry of conjugation, since $[2]^\partial = [1] + [1]$. The same paper shows that $\mathbf Y^\ast$ has the maximal definability property: its definable relations are exactly the arithmetically definable ones under a suitable coding of partitions by natural numbers (Theorem 4.4). It conjectures that the $\Sigma_1$ theory of $\mathbf Y$ is NP-complete (Conjecture 5.1) and that the $\Sigma_1$ theory with constants for all partitions is undecidable (Conjecture 5.3).

## Depends on

- [Young's lattice](young-s-lattice.md)
- [Complete theory of a first-order structure](../../../Logic/first-order-logic/theory-of-structure.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../TheoryOfComputation/models-of-computation-and-computability/classical-undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- [Halting is undecidable](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Expansion

The proof interprets $\langle \mathbb N, +, \times \rangle$ in $\mathbf Y^\ast$: the partitions $[n]$ with a single part represent the natural numbers, and the ternary relations of addition and multiplication restricted to them are defined by $\Pi_3$ formulas. Undecidability of the positive existential theory of $\langle \mathbb N, +, \times \rangle$, which follows from the Davis–Putnam–Robinson–Matiyasevich theorem together with the undecidability of the halting problem, then gives the undecidability of the $\Sigma_4$ theory of $\mathbf Y^\ast$. Since the elementary theory of a fixed structure is complete, general results on interpretations of arithmetic (Tarski, Mostowski and Robinson) transfer this to undecidability of the theory of $\mathbf Y$. A good expansion links those interpretation results and the definability of addition and multiplication on single-part partitions.

## Sources

- Alexander Wires, "Complexity in Young's lattice", *Annals of Pure and Applied Logic* 173(4), 2022, article 103075, doi:[10.1016/j.apal.2021.103075](https://doi.org/10.1016/j.apal.2021.103075); read as arXiv:1907.13360v1, <https://arxiv.org/abs/1907.13360v1>, whose numbering is used: Section 2 (prenex classes $\Sigma_n$), Theorem 3.15 and Theorem 3.16 in Section 3 ("Arithmetic"), Theorem 4.4 in Section 4, and Conjectures 5.1 and 5.3 in Section 5.
