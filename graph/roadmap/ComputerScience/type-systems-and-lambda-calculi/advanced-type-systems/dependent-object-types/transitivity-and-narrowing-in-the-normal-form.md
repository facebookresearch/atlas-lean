# Transitivity and narrowing in the normal form of D<: subtyping

For a type $T$ and a finite list $l$ of types, the *type declaration hierarchy* $\mathrm{tdh}(T, l)$ is defined by $\mathrm{tdh}(T, \mathrm{nil}) = T$ and $\mathrm{tdh}(T, T' :: l') = \{A : T' .. \mathrm{tdh}(T, l')\}$, so that $\mathrm{tdh}(T, [T_1, \ldots, T_n]) = \{A : T_1 .. \{A : T_2 .. \cdots \{A : T_n .. T\} \cdots\}\}$.

**Theorem.** In [The normal form of D<: subtyping](normal-form-of-d-sub-subtyping.md), for all contexts $\Gamma$ and $\Gamma'$, every variable $x$, all types $S, S', T, T', U, U'$ and every finite list $l$ of types:

1. (transitivity) if $\Gamma \vdash_{\mathrm{nf}} S <: T$ and $\Gamma \vdash_{\mathrm{nf}} T <: U$, then $\Gamma \vdash_{\mathrm{nf}} S <: U$;
2. (narrowing) if $\Gamma \vdash_{\mathrm{nf}} S <: T$ and $\Gamma;\, x : T;\, \Gamma' \vdash_{\mathrm{nf}} S' <: U'$, then $\Gamma;\, x : S;\, \Gamma' \vdash_{\mathrm{nf}} S' <: U'$;
3. if $\Gamma \vdash_{\mathrm{nf}} T' <: \mathrm{tdh}(\{A : S' .. T\}, l)$ and $\Gamma \vdash_{\mathrm{nf}} T <: U$, then $\Gamma \vdash_{\mathrm{nf}} T' <: \mathrm{tdh}(\{A : S' .. U\}, l)$;
4. if $\Gamma \vdash_{\mathrm{nf}} S <: T$ and $\Gamma \vdash_{\mathrm{nf}} T' <: \mathrm{tdh}(\{A : T .. U'\}, l)$, then $\Gamma \vdash_{\mathrm{nf}} T' <: \mathrm{tdh}(\{A : S .. U'\}, l)$.

## Depends on

- [The normal form of D<: subtyping](normal-form-of-d-sub-subtyping.md)

## Proof depends on

None.

## Expansion

A good expansion adds and links a page for weakening of the normal-form rules of $D_{<:}$ subtyping: if $\Gamma; \Gamma' \vdash_{\mathrm{nf}} S <: U$ is derivable and $\Gamma; x : T; \Gamma'$ is a well-formed context, then $\Gamma; x : T; \Gamma' \vdash_{\mathrm{nf}} S <: U$ is derivable.

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read in arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>, whose page labels are used: Section 4.6, Definition 11, Theorem 10 and its proof, pp. 1:10–1:12.
