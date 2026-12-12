# Typing in D<: is undecidable

No algorithm decides, given a context, a term and a type of the calculus $D_{<:}$, whether the term has that type; the proof cannot go through subtyping directly, because bad bounds break inversion.

**Theorem.** The typing problem of [the calculus $D_{<:}$](the-calculus-d-sub.md) (given $\Gamma$, $t$ and $T$, is $\Gamma \vdash t : T$ derivable?) is undecidable.

## Depends on

- [The calculus D<:](the-calculus-d-sub.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Subtyping in full F-sub is undecidable](../subtyping-in-full-f-sub-is-undecidable.md)
- [Subtyping is preserved and reflected on the arrow-free translation](subtyping-undecidability/subtyping-reduction.md)
- [Translated contexts are invertible](subtyping-undecidability/translated-contexts-are-invertible.md)
- [Inversion for declarations and dependent functions](subtyping-undecidability/subtyping-inversion.md)

## Expansion

The proof reduces $F_{<:}^-$ subtyping, as for [subtyping in $D_{<:}$](subtyping-undecidability/undecidability.md): $\Gamma \vdash S <: U$ in $F_{<:}^-$ is mapped to the typing problem $\langle \Gamma \rangle \vdash \{A = \langle S \rangle\} : \{A : \bot .. \langle U \rangle\}$. Only Typ-I and Sub apply to the type tag, so a derivation gives $\{A : \langle S \rangle .. \langle S \rangle\} <: \{A : \bot .. \langle U \rangle\}$ in an invertible context, hence $\langle S \rangle <: \langle U \rangle$ and $S <: U$. Reducing $D_{<:}$ subtyping itself to $D_{<:}$ typing in this way fails, since with bad bounds $\{A = S\}$ can have type $\{A : \bot .. U\}$ although $S <: U$ fails (for instance when the context has a variable of type $\{A : \{A : S..S\} .. \{A : \bot..U\}\}$, Section 4.7); that is why the reduction starts from $F_{<:}^-$ subtyping, which obeys inversion. A further expansion should separate the type-tag implication (Theorem 15) from the typing-undecidability theorem (Theorem 16). The former takes a derivation of the translated type-tag judgment back to the source subtyping judgment; the latter uses that implication in the reduction from arrow-free subtyping.

## Sources

- Hu and Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *PACMPL* 4 (POPL), article 9, 2020, §4.7, Theorems 15–16 and their proofs, p. 9:13.
- Jason Z. S. Hu and Ondřej Lhoták, "Undecidability of $D_{<:}$ and its decidable fragments", *Proceedings of the ACM on Programming Languages* 4(POPL), 30 pages, 2020, <https://doi.org/10.1145/3371077>; read as arXiv:1908.05294v1, <https://arxiv.org/abs/1908.05294v1>: the theorems "$D_{<:}$ typing is undecidable" and the preceding implication from typing of type tags to $F_{<:}^-$ subtyping, in the section "Undecidability of $D_{<:}$ (sub)typing" of that version.
