# Finite satisfiability with global Presburger counts is undecidable

Fix either of two graph classes: all finite nonempty directed graphs, or only those with symmetric edge relation. Loops are allowed in both classes. For each choice, no multi-stack machine decides the following predicate on lists of integers.

The input must encode an $\mathrm{MP}^2$ formula $\varphi(x)$ over $n$ colors. The answer is yes exactly when some $n$-graph $G$ in the chosen class has a vertex $v$ with $G\models\varphi(v)$. The number of colors varies with the input. As coding conventions, use the prefix format of [Modal formulas with local and global Presburger counts](modal-presburger-counts.md), the standard primitive recursive list encoding, and reject malformed inputs, including lists with unused entries.

## Depends on

- [Modal formulas with local and global Presburger counts](modal-presburger-counts.md)
- [NGraph](ngraph.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The simpler Hilbert's tenth problem SHTP](../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem.md)
- [The simpler Hilbert's tenth problem SHTP is undecidable](../../../Logic/first-order-logic/undecidable-fragments-of-first-order-logic/two-variable-logic-and-its-extensions/percentage-quantifiers/simpler-hilbert-s-tenth-problem-is-undecidable.md)
- [Mapping reductions are computed by multi-stack machines](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Use the SHTP predicate on $\mathbb N$ that holds exactly for codes of solvable systems. With the computable coding and validity test of SHTP, construct a total map from natural numbers to integer lists. Send invalid codes to the empty list, rejected by the formula predicate, and valid codes to the prefix code of the formula below, using truth for the empty system. For each graph class, verify the equivalence of the two predicates on every input. Show that a multi-stack machine computes the map on binary codes and use the machine characterization of many-one reductions before transferring decidability.

As this page's own convention, use pairwise distinct variables in each sum or product, as in SHTP; ICALP Definition 30 does not require this. For $r$ variables and $m$ equations the formula uses $r+m$ colors. In each equation slice $P_t$, the sizes of $P_t\cap U_j$ must give the same variable values as in every other slice. Check disjointness of each two distinct colors within each family, not coverage of the graph; ICALP's displayed test repeats one color, and the distinct-color test is again this page's convention.

For $a=1$ check the size of the $a$-class in that slice. For $a=b+c$ check the matching from the union of the $b$- and $c$-classes to the $a$-class. For $a=bc$ check that every $b$-vertex has as many outgoing neighbors in the $a$-class as there are $c$-vertices, and every $a$-vertex has exactly one incoming neighbor in the $b$-class. Verify both directions, including zero values, a system with no equations, nonempty witnesses and the effect of adding reverse edges in the symmetric case.

## Sources

- M. Benedikt, C.-H. Lu, B. Motik and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.4230/LIPIcs.ICALP.2024.127), ICALP 2024, LIPIcs 297, article 127, §3.2, Theorem 29, Definition 30 and Lemma 31, pp. 127:10–11 (directed case; the construction is given but verification is omitted), and §3.3, pp. 127:11–12, Theorem 37 (symmetric case).
- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, [*On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics*](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36), FSTTCS 2021, LIPIcs 213, article 36, §3.1, Definition 2 and the preceding paragraph, p. 36:6 (undecidability with distinct variables).
- M. Benedikt, C.-H. Lu and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://arxiv.org/abs/2404.18151v4), arXiv:2404.18151v4 (2025), an unrefereed preprint of the journal version, cited for proof details only and settling nothing on this page: §4.2, Theorem 4.16, Definition 4.17 and Lemma 4.18, and Appendix A.2, Lemma A.4 and Theorem A.5 (details of the slice construction; Definition 4.17 requires distinct indices, and the disjointness test on p. A:17 uses two different variable colors where the display on p. 127:11 repeats the first).
