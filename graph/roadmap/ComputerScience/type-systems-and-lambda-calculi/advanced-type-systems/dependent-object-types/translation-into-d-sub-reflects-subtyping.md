# The translation into D<: reflects subtyping

**Lemma.** For every context $\Gamma$ and all types $S$ and $U$ of [The calculus F<: without function types](the-calculus-f-sub-without-function-types.md), if $\langle\!\langle \Gamma \rangle\!\rangle \vdash [\![S]\!] <: [\![U]\!]$ in [The calculus D<:](the-calculus-d-sub.md), for the translation of [The translation of F<: without function types into D<:](translation-of-f-sub-without-function-types-into-d-sub.md), then $\Gamma \vdash_{F^-} S <: U$.

## Depends on

- [The calculus F<: without function types](the-calculus-f-sub-without-function-types.md)
- [The calculus D<:](the-calculus-d-sub.md)
- [The translation of F<: without function types into D<:](translation-of-f-sub-without-function-types-into-d-sub.md)

## Proof depends on

- [The normal form of D<: subtyping](normal-form-of-d-sub-subtyping.md)
- [The normal form of D<: subtyping derives the same judgments as D<:](normal-form-of-d-sub-subtyping-is-equivalent.md)
- [Translated contexts are invertible](translated-contexts-are-invertible.md)
- [Inversion of subtyping in invertible contexts of D<:](inversion-of-subtyping-in-invertible-contexts.md)
- [Subtypes in invertible contexts of D<:](subtypes-in-invertible-contexts-of-d-sub.md)

## Expansion

A good expansion adds and links a page for reflexivity of subtyping in $F_{<:}$ without function types: $\Gamma \vdash_{F^-} T <: T$ for every well-formed context $\Gamma$ and every type $T$ closed with respect to $\Gamma$.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 4.6, Theorem 12 and its proof, p. 1:12.
