# The translation into D<: preserves subtyping

**Lemma.** For every context $\Gamma$ and all types $S$ and $U$ of [The calculus F<: without function types](the-calculus-f-sub-without-function-types.md), if $\Gamma \vdash_{F^-} S <: U$, then $\langle\!\langle \Gamma \rangle\!\rangle \vdash [\![S]\!] <: [\![U]\!]$ in [The calculus D<:](the-calculus-d-sub.md), for the translation of [The translation of F<: without function types into D<:](translation-of-f-sub-without-function-types-into-d-sub.md).

## Depends on

- [The calculus F<: without function types](the-calculus-f-sub-without-function-types.md)
- [The calculus D<:](the-calculus-d-sub.md)
- [The translation of F<: without function types into D<:](translation-of-f-sub-without-function-types-into-d-sub.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links the pages that a proof of the theorem needs. The source gives no proof of it and cites it to Theorem 1 of N. Amin, S. Grütter, M. Odersky, T. Rompf and S. Stucki, *The essence of dependent object types*, where its proof lives; that work was not read here.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 4.2, Theorem 3, p. 1:6, and the proof of Theorem 13, p. 1:12. The source states the theorem with its citation of Amin et al. and gives no proof of it.
- N. Amin, S. Grütter, M. Odersky, T. Rompf and S. Stucki, "The essence of dependent object types", Springer, 2016, pp. 249–272, doi:10.1007/978-3-319-30936-1_14, Theorem 1 (not read; unverified).
