# The normal form of D<: subtyping derives the same judgments as D<:

**Theorem.** For every context $\Gamma$ and all types $S$ and $U$ of [The calculus D<:](the-calculus-d-sub.md), the judgment $\Gamma \vdash_{\mathrm{nf}} S <: U$ is derivable in [The normal form of D<: subtyping](normal-form-of-d-sub-subtyping.md) if and only if $\Gamma \vdash S <: U$ is derivable by the subtyping rules of $D_{<:}$. Here, as everywhere in the source, contexts are well formed (each variable is declared at most once, and its type has its free variables among the variables declared before it) and types are closed with respect to the context (their free variables are declared in it).

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)
- [The normal form of D<: subtyping](normal-form-of-d-sub-subtyping.md)

## Proof depends on

- [Unravelling of D<: subtyping](unravelling-of-d-sub-subtyping.md)
- [Transitivity and narrowing in the normal form of D<: subtyping](transitivity-and-narrowing-in-the-normal-form.md)

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 3, Lemma 2, p. 1:4; Section 4.6, Theorem 11 and its proof, p. 1:12.
