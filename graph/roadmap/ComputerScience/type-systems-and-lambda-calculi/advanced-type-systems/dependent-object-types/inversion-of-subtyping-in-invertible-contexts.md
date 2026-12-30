# Inversion of subtyping in invertible contexts of D<:

**Lemma.** Let $\Gamma$ be an [invertible](invertible-contexts-of-d-sub.md) context of [The calculus D<:](the-calculus-d-sub.md). Here, as everywhere in the source, contexts are well formed (each variable is declared at most once, and its type has its free variables among the variables declared before it) and types are closed with respect to the context (their free variables are declared in it). Then:

1. if $\Gamma \vdash \{A : S_1 .. U_1\} <: \{A : S_2 .. U_2\}$, then $\Gamma \vdash S_2 <: S_1$ and $\Gamma \vdash U_1 <: U_2$;
2. if $\Gamma \vdash \forall(x : S_1)\, U_1 <: \forall(x : S_2)\, U_2$, then $\Gamma \vdash S_2 <: S_1$ and $\Gamma;\, x : S_2 \vdash U_1 <: U_2$.

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)
- [Invertible contexts of D<:](invertible-contexts-of-d-sub.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links the pages that a proof of the lemma from the rules of $D_{<:}$ needs. The source states the lemma without a proof in its text; its proof is in the authors' Coq and Agda mechanization, supplementary material of the source (Section 1, p. 1:2), which was not read here.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 2, Definitions 1 and 2 and the convention after them, p. 1:3; Section 4.4, Lemma 9 and the paragraph after it, p. 1:8. The source states the lemma without a proof in its text and reports that the proofs of its lemmas and theorems are mechanized in Coq and Agda (Section 1, p. 1:2).
