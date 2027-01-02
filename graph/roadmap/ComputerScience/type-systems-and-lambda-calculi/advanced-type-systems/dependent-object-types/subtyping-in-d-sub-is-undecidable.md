# Subtyping in D<: is undecidable

No algorithm decides, given a context and two types of the calculus $D_{<:}$, whether the first type is a subtype of the second, and this remains so for the normal-form rules without the bad-bounds rule.

**Theorem (Hu and Lhoták).**

1. The subtyping problem of [The calculus D<:](the-calculus-d-sub.md) (given $\Gamma$, $S$ and $U$, is $\Gamma \vdash S <: U$ derivable?) is undecidable: no multi-stack machine decides it.
2. The subtyping problem of [The normal form of D<: subtyping](normal-form-of-d-sub-subtyping.md) without the bad-bounds rule BB is undecidable as well.

Here variables are natural numbers, and contexts and types are coded by natural numbers through a fixed encoding under which forming and taking apart contexts and types are primitive recursive. A triple $(\Gamma, S, U)$ is coded through a fixed primitive recursive pairing of the codes of its parts, with primitive recursive unpairing, and each subtyping problem is the set of codes of the triples such that $\Gamma$ is well formed, $S$ and $U$ are closed with respect to $\Gamma$, and $\Gamma \vdash S <: U$ is derivable in the system concerned; a number that codes no such triple is a no-instance, since the source considers only well-formed contexts and closed types.

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)
- [The normal form of D<: subtyping](normal-form-of-d-sub-subtyping.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Subtyping in full F-sub is undecidable](../subtyping-in-full-f-sub-is-undecidable.md)
- [The translation of F<: without function types into D<:](translation-of-f-sub-without-function-types-into-d-sub.md)
- [The translation into D<: preserves subtyping](translation-into-d-sub-preserves-subtyping.md)
- [The translation into D<: reflects subtyping](translation-into-d-sub-reflects-subtyping.md)
- [The normal form of D<: subtyping derives the same judgments as D<:](normal-form-of-d-sub-subtyping-is-equivalent.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. Without the bad-bounds rule, the normal form of $D_{<:}$ subtyping is no longer transitive (Section 4.6, p. 1:13).

## Expansion

A good expansion adds and links three pages: one stating that the normal-form subtyping rules of $F_{<:}$ without function types (Definition 8 of the source) derive the same judgments as the declarative rules of $F_{<:}$ without arrow types, which have reflexivity and transitivity; and one stating that every judgment derivable in $F_{<:}$ without function types translates into a judgment derivable in the normal form of $D_{<:}$ subtyping without the bad-bounds rule (the paragraph before Theorem 14, p. 1:13); and one stating that the translations of contexts and types into $D_{<:}$, for a primitive recursive assignment $X \mapsto x_X$ of variables, are primitive recursive on the codes of contexts and types of $F_{<:}$ without function types and of $D_{<:}$ fixed above.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 2, Definitions 1 and 2 and the convention after them, p. 1:3 (well-formed contexts and closed types); Section 4.6, Theorems 13 and 14 and their proofs, pp. 1:12–1:13, with the paragraph between them.
