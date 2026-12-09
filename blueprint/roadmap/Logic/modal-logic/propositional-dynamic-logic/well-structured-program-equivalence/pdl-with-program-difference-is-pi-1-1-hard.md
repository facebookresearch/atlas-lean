# Validity in PDL with program difference is Π¹₁-hard

PDL with program difference adds to the [PDL programs](../propositional-dynamic-logic-pdl/program.md) the programs $p - q$, for programs $p$ and $q$. In a [PDL model](../propositional-dynamic-logic-pdl/model.md), $p - q$ denotes $\{(a, b) \mid (a, b) \in R_p \text{ and } (a, b) \notin R_q\}$, and the other programs and the [formulas](../propositional-dynamic-logic-pdl/formula.md) are interpreted as in [PDL](../propositional-dynamic-logic-pdl/sat.md), with the [relations of PDL programs](../propositional-dynamic-logic-pdl/prog-rel.md). The page assumes that the sets of atomic programs and atomic propositions are countably infinite. Formulas are identified with natural numbers through a computable coding, and a set of formulas is *$\Pi^1_1$-hard* when every set in $\Pi^1_1$, a class of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), many-one reduces to it, as in [Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md). Then the set of formulas of PDL with program difference valid over all PDL models is $\Pi^1_1$-hard. The same holds for PDL with program complementation, whose programs $\overline{p}$ denote $(W \times W) \setminus R_p$ in a model with set of worlds $W$.

## Proof sketch

The source's proof (p. 6): "First observe that program intersection can be expressed from program difference: $p \cap q = p - (p - q)$. Now observe that $\mathrm{fix}(p) = (\langle p \rangle \mathsf{T}) \land ([p - (p \cap \mathsf{skip})]\mathsf{F})$." Theorem 4.1 then applies. For complementation, the source notes: "Program difference can be expressed in terms of program complementation" (p. 6).

## Remarks

The source states: "Corollary 4.3. PDL with program difference (whence with program complementation) is $\Pi^1_1$-hard." (p. 6). The page reads this, as in Theorem 4.1, as the hardness of the set of valid formulas. The source does not name its reductions; the page states hardness under many-one reductions.

The proof of Theorem 4.1, on which the corollary rests, uses one atomic proposition for each tile and four atomic programs: "For $i = 0, 1, \dots, k - 1$ we let $\alpha_i$ denote an atomic proposition variable which we think of as corresponding to the placement of tile $T_i$. In order to produce our $\omega \times \omega$ grid we introduce four atomic program variables: $\mathsf{E}$, $\mathsf{W}$, $\mathsf{S}$ and $\mathsf{N}$." (p. 4). The page adds the hypothesis that the sets of atomic programs and atomic propositions are countably infinite.

## Depends on

- [PDL programs](../propositional-dynamic-logic-pdl/program.md)
- [PDL formulas](../propositional-dynamic-logic-pdl/formula.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Relation denoted by a PDL program](../propositional-dynamic-logic-pdl/prog-rel.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic-pdl/sat.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Validity in well-structured PDL with the fixed-point test is Π¹₁-hard](validity-with-fix-is-pi-1-1-hard.md)
- [The fixed-point test](fixed-point-test.md)
- [Guarded while loop in PDL](../partial-correctness-and-loop-invariants-for-pdl/while-do.md)

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 4, pp. 4 and 6 (the atomic propositions and programs of the encoding, program difference, Corollary 4.3 and its proof).
