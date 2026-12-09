# Validity in strict deterministic PDL with intersection is Π¹₁-hard

Strict deterministic PDL with intersection (SDIPDL) has programs built from atomic programs by composition $p ; q$, conditionals $\mathbf{if}\ \varphi\ \mathbf{then}\ p\ \mathbf{else}\ q$, loops $\mathbf{while}\ \varphi\ \mathbf{do}\ p$ and intersection $p \cap q$, with no union, iteration or tests among its programs, and formulas built from atomic propositions and the constants $\mathsf{T}$ and $\mathsf{F}$ by the Boolean connectives and the modal operators $[p]\varphi$ and $\langle p \rangle \varphi$. It is interpreted in the [PDL models](../propositional-dynamic-logic-pdl/model.md) in which every atomic program denotes a partial function: composition, loops, constants, connectives and modal operators as in [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md), $\mathbf{if}\ \varphi\ \mathbf{then}\ p\ \mathbf{else}\ q$ as the relation of $(\varphi? ; p) \cup ((\neg \varphi)? ; q)$, and $p \cap q$ as the intersection of the relations of $p$ and $q$. The page assumes that the sets of atomic programs and atomic propositions are countably infinite. Formulas are identified with natural numbers through a computable coding, and a set of formulas is *$\Pi^1_1$-hard* when every set in $\Pi^1_1$, a class of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), many-one reduces to it, as in [Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md). Then the set of SDIPDL formulas valid over these models is $\Pi^1_1$-hard.

## Remarks

The source states: "Recall that if atomic programs are deterministic, then intersection can be used to define fix on well-structured programs. This gives the following corollary. Corollary 4.2. Satisfiability for SDIPDL is $\Pi^1_1$-hard." (p. 6). The page states the hardness of validity, which is what Theorem 4.1 gives: its proof concludes "satisfiability for VPDL is $\Sigma^1_1$-hard and validity is $\Pi^1_1$-hard." (p. 6). The source does not name its reductions; the page states hardness under many-one reductions.

The source describes strict deterministic PDL as having "deterministic program variables, and program union and $*$ replaced by only conventional constructions of structured programming: if-then-else and while-do" (p. 1), and notes that "provided query is included, SDPDL with program equivalence can express intersection" (p. 2). The page reads these as excluding tests from the programs of SDIPDL.

The proof of Theorem 4.1, on which the corollary rests, uses one atomic proposition for each tile and four atomic programs: "For $i = 0, 1, \dots, k - 1$ we let $\alpha_i$ denote an atomic proposition variable which we think of as corresponding to the placement of tile $T_i$. In order to produce our $\omega \times \omega$ grid we introduce four atomic program variables: $\mathsf{E}$, $\mathsf{W}$, $\mathsf{S}$ and $\mathsf{N}$." (p. 4). The page adds the hypothesis that the sets of atomic programs and atomic propositions are countably infinite.

## Depends on

- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Validity in well-structured PDL with the fixed-point test is Π¹₁-hard](validity-with-fix-is-pi-1-1-hard.md)
- [The fixed-point test through program equivalence, and program equivalence through intersection](fix-through-program-equivalence.md)

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 1, pp. 1–2 (strict deterministic PDL, with deterministic atomic programs and with union and iteration replaced by if-then-else and while-do, and SDIPDL), Section 2, pp. 2–3 (SDPDL with query, and $\mathrm{fix}$ through program equivalence and intersection), and Section 4, pp. 4–6 (the atomic propositions and programs of the encoding, and Corollary 4.2).
