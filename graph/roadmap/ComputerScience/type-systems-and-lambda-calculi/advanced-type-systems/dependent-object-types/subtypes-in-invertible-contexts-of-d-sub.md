# Subtypes in invertible contexts of D<:

**Lemma.** Let $\Gamma$ be an [invertible](invertible-contexts-of-d-sub.md) context of [The calculus D<:](the-calculus-d-sub.md). Here, as everywhere in the source, contexts are well formed (each variable is declared at most once, and its type has its free variables among the variables declared before it) and types are closed with respect to the context (their free variables are declared in it). Then:

1. if $\Gamma \vdash T <: \bot$, then $T = \bot$;
2. if $\Gamma \vdash T <: \{A : S .. U\}$, then $T = \bot$ or $T$ is a type declaration $\{A : S' .. U'\}$;
3. if $\Gamma \vdash T <: \forall(x : S)\, U$, then $T = \bot$, or $T$ is a path type $y.A$, or $T$ is a dependent function type $\forall(x : S')\, U'$.

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)
- [Invertible contexts of D<:](invertible-contexts-of-d-sub.md)

## Proof depends on

Dependencies not recorded.

## Expansion

A good expansion adds and links the pages that a proof of the lemma from the rules of $D_{<:}$ needs. The source states the lemma without a proof in its text; its proof is in the authors' Coq and Agda mechanization, supplementary material of the source (Section 1, p. 1:2), which was not read here.

## Remarks

The source's claims beyond the statement above. If $\Gamma \vdash T <: x.A$, then $T = \bot$, $T = x.A$, or $T$ is a path type $y.A$ such that $x.A$ can be reached from it (Lemma 8 (4), p. 1:8).

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 2, Definitions 1 and 2 and the convention after them, p. 1:3; Section 4.4, Lemma 8, p. 1:8. The source states the lemma without a proof in its text and reports that the proofs of its lemmas and theorems are mechanized in Coq and Agda (Section 1, p. 1:2).
