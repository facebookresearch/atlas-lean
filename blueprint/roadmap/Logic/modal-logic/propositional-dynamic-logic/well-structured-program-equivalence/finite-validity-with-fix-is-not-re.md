# Finite validity in well-structured PDL with the fixed-point test is not recursively enumerable

Consider [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md). The page assumes that the sets of atomic programs and atomic propositions are countably infinite. Then the set of formulas valid over all finite [PDL models](../propositional-dynamic-logic-pdl/model.md) is not [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Remarks

The source states the theorem for every language that can express these constructions, and adds a consequence: "Theorem 4.4. Fix any variation VPDL of PDL capable of expressing the usual connectives on propositions, program composition, while-do, modal operators and fix. The set of VPDL propositions valid over finite relational models of VPDL is not recursively enumerable, whence there is no axiomatisation for VPDL over finite models." (pp. 6–7). The page states it for the language built from exactly those constructions.

The proof uses the propositions of the proof of Theorem 4.1, which has one atomic proposition for each tile and four atomic programs: "For $i = 0, 1, \dots, k - 1$ we let $\alpha_i$ denote an atomic proposition variable which we think of as corresponding to the placement of tile $T_i$. In order to produce our $\omega \times \omega$ grid we introduce four atomic program variables: $\mathsf{E}$, $\mathsf{W}$, $\mathsf{S}$ and $\mathsf{N}$." (p. 4). The page adds the hypothesis that the sets of atomic programs and atomic propositions are countably infinite.

## Depends on

- [Well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Boxed iteration as a while loop](boxed-iteration-as-a-while-loop.md)
- [Recursively Inseparable](../../../model-theory/undecidable-theories/recursively-inseparable.md)

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 3, p. 3 (Tiling Fact 2, the recursive inseparability of the tile sets that tile $\mathbb{Z} \times \mathbb{Z}$ periodically from those that cannot tile the plane, credited to E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, Theorem 3.1.7, as cited by the source), and Section 4, pp. 4 and 6–7 (the atomic propositions and programs of the encoding, Theorem 4.4 and its proof).
