# The normal form of D<: subtyping

**Definition.** The *normal form* of the subtyping of [The calculus D<:](the-calculus-d-sub.md) derives judgments $\Gamma \vdash_{\mathrm{nf}} S <: U$ by the rules Top, Bot, Refl, Bnd and All of $D_{<:}$, the rules Sel1' and Sel2' of [Unravelling of D<: subtyping](unravelling-of-d-sub-subtyping.md), and the bad-bounds rule

- BB: from $\Gamma \vdash_{\mathrm{nf}} \Gamma(x) <: \{A : S .. \top\}$ and $\Gamma \vdash_{\mathrm{nf}} \Gamma(x) <: \{A : \bot .. U\}$ for some variable $x$, infer $\Gamma \vdash_{\mathrm{nf}} S <: U$.

It has no transitivity rule. Here, as everywhere in the source, contexts are well formed (each variable is declared at most once, and its type has its free variables among the variables declared before it) and types are closed with respect to the context (their free variables are declared in it). *Normal form without the bad-bounds rule* is the system obtained by also dropping BB.

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)
- [Unravelling of D<: subtyping](unravelling-of-d-sub-subtyping.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Every premise of every rule is built from subterms of its conclusion, the types that the context assigns to variables included (Section 4.6, p. 1:9).

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 2, Definitions 1 and 2 and the convention after them, p. 1:3; Section 4.6, Definition 10, p. 1:9, Figure 4, p. 1:10, and the Sel1'-Sel2' case of the proof of Theorem 10, p. 1:11.
