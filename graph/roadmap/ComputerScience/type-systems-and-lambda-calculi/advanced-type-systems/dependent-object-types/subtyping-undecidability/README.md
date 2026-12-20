# Subtyping undecidability in D<:

Hu and Lhoták reduce subtyping in arrow-free $F_{<:}$ to subtyping in $D_{<:}$. The reduction works both for the original calculus and for its normal form with the **subtyping reflection** rule (SR) deleted. The latter still has the full rule for dependent functions; it is not kernel $D_{<:}$.

Why remove arrows from the **source** calculus? The proposed translation of full $F_{<:}$ sends both an arrow and a bounded universal to a dependent function. Hu and Lhoták exhibit a non-derivable judgment in the empty context, $\top\to\top <: (\forall X<:\top.\,\top)$, whose translation is derivable. Pierce's undecidability proof does not need arrows. Even with arrows removed, a $D_{<:}$ transitivity step can introduce a middle type outside the translation's image. The authors instead use a presentation with no transitivity rule and prove inversion properties for the contexts produced by the translation.

## Removing the transitivity rule

- [Selection by context lookup](selection-by-context-lookup.md)
- [Normal-form subtyping rules](normal-form-rules.md)
- [Type declaration hierarchies](declaration-hierarchies.md)
- [Transitivity and narrowing in normal form](transitivity-and-narrowing.md)
- [Equivalence of original and normal-form subtyping](normal-form-equivalence.md)

## Inversion in restricted contexts

- [Invertible contexts](invertible-contexts.md)
- [Shapes of supertypes](supertype-shapes.md)
- [Shapes of subtypes](subtype-shapes.md)
- [Inversion for declarations and dependent functions](subtyping-inversion.md)

## The reduction and its two targets

- [Translation of arrow-free types and contexts](arrow-free-translation.md)
- [Translated contexts are invertible](translated-contexts-are-invertible.md)
- [Subtyping is preserved and reflected on the translation](subtyping-reduction.md)
- [Undecidability of original subtyping](undecidability.md)
- [Arrow-free subtyping is preserved without subtyping reflection](preservation-without-reflection.md)
- [Undecidability without subtyping reflection](undecidability-without-reflection.md)

## Sources

- Jason Z. S. Hu and Ondřej Lhoták, [“Undecidability of $D_{<:}$ and Its Decidable Fragments”](https://doi.org/10.1145/3371077), *Proceedings of the ACM on Programming Languages* 4 (POPL), article 9, 2020, §§2–4.6, especially §§4.2–4.6 and Table 1. [Published article, author's copy](https://plg.uwaterloo.ca/~olhotak/pubs/popl20.pdf). The [earlier version](https://arxiv.org/abs/1908.05294v1) calls SR the bad-bounds rule, BB.
