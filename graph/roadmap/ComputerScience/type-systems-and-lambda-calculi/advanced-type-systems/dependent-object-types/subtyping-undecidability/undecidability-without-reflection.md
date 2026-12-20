# Undecidability of D<: subtyping without the reflection rule

Delete only SR (subtyping reflection) from the normal-form $D_{<:}$ rules. Keep Top, Bot, Refl, Bnd, the full dependent-function rule All, and the two lookup rules Sel1′ and Sel2′; do not add transitivity. There is no algorithm which, for every well-formed context $\Gamma$ and types $S,U$ closed in it, halts and correctly decides whether these remaining rules derive $\Gamma\vdash S<:U$.

## Depends on

- [Normal-form subtyping rules](normal-form-rules.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Undecidability of F-sub subtyping already without arrows](../../subtyping-in-full-f-sub-is-undecidable.md)
- [Translation of arrow-free types and contexts](arrow-free-translation.md)
- [Preservation into the normal-form rules without SR](preservation-without-reflection.md)
- [Equivalence of original and normal-form subtyping](normal-form-equivalence.md)
- [Reflection of translated judgments from original subtyping](subtyping-reduction.md)

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), 2020, Table 1, Figure 4 and §4.6, Theorem 14, p. 9:13.
