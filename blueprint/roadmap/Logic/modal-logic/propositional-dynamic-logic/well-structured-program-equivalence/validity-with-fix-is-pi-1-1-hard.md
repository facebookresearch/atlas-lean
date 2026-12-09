# Validity in well-structured PDL with the fixed-point test is Π¹₁-hard

Consider [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md). The page assumes that the sets of atomic programs and atomic propositions are countably infinite. Formulas are identified with natural numbers through a computable coding, and a set of formulas is *$\Pi^1_1$-hard* when every set in $\Pi^1_1$, a class of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), many-one reduces to it, as in [Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md). Then the set of formulas valid over all [PDL models](../propositional-dynamic-logic-pdl/model.md) is $\Pi^1_1$-hard, and so is the set of formulas valid over the PDL models in which every atomic program denotes a partial function.

## Remarks

The source states the theorem for every language that can express these constructions: "Theorem 4.1. Fix any variation VPDL of PDL capable of expressing the usual connectives on propositions, program composition, while-do, modal operators and fix. The validity problem for VPDL is $\Pi^1_1$-hard, regardless of whether atomic programs are assumed to be deterministic or not." (p. 5). The page states it for the language built from exactly those constructions. The source's proof concludes: "thus satisfiability for VPDL is $\Sigma^1_1$-hard and validity is $\Pi^1_1$-hard." (p. 6). The source does not name its reductions; the page states hardness under many-one reductions.

The proof uses one atomic proposition for each tile and four atomic programs: "For $i = 0, 1, \dots, k - 1$ we let $\alpha_i$ denote an atomic proposition variable which we think of as corresponding to the placement of tile $T_i$. In order to produce our $\omega \times \omega$ grid we introduce four atomic program variables: $\mathsf{E}$, $\mathsf{W}$, $\mathsf{S}$ and $\mathsf{N}$." (p. 4). The page adds the hypothesis that the sets of atomic programs and atomic propositions are countably infinite.

## Depends on

- [Well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Recurring neon tiling of the quadrant is Σ¹₁-complete](recurring-neon-tiling-is-sigma-1-1-complete.md)
- [Boxed iteration as a while loop](boxed-iteration-as-a-while-loop.md)

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 4, pp. 4–6 (the atomic propositions and programs of the encoding, the propositions $\mathsf{square}$, $\rho_1$, $\rho_2$ and $\rho_3$, Theorem 4.1 and its proof).
