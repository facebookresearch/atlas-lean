# Kapulkin–Lumsdaine: the simplicial model of univalent foundations

Simplicial sets with Kan fibrations interpret intensional type theory with universes, and the universes constructed there satisfy the univalence axiom, which establishes its consistency.

**Theorem (Kapulkin and Lumsdaine, 2021, after Voevodsky).** The category of simplicial sets, with dependent types interpreted as Kan fibrations and terms as sections, carries the structure of a model of intensional Martin-Löf type theory with dependent sums and products, identity types, and a cumulative hierarchy of universes constructed from Grothendieck universes in the ambient set theory. Each such universe is univalent: the canonical map from the identity type of the universe to the type of equivalences between the two classified types is itself an equivalence. Consequently, if Zermelo–Fraenkel set theory with choice and two inaccessible cardinals is consistent, then intensional Martin-Löf type theory with two univalent universes is consistent.

## Expansion

A formalization has three layers. First, the categorical infrastructure: Kan fibrations, their closure properties, and a model structure giving the interpretation of dependent products and identity types as path objects. Second, the universe: a classifying fibration for well-ordered fibrations with small fibres, which requires the ambient Grothendieck universe and a coherence construction to make substitution strictly functorial. Third, the univalence verification, which compares the path space of the universe with the type of equivalences by showing both classify the same homotopy data.

The coherence step is where most of the work lies: the naive interpretation is only pseudo-functorial, and a strictification is needed before the syntax can be interpreted soundly.

Key unstated prerequisites needed before this node is ready for formalization:

- Kan fibrations in simplicial sets and their closure under pullback, dependent product and path objects.
- A coherence (strictification) theorem turning the pseudo-functorial interpretation into a model of the syntax.
- The construction of a universe classifying small fibrations and the proof that its path space computes equivalences.

## Depends on

- [Intuitionistic type theory](../../../Logic/type-theoretic-foundations/intuitionistic-type-theory.md)
- [Identity types and reflexivity](../../../Logic/type-theoretic-foundations/identity-types-and-reflexivity.md)

## Proof depends on

- [Intuitionistic type theory](../../../Logic/type-theoretic-foundations/intuitionistic-type-theory.md)
- [Identity types and reflexivity](../../../Logic/type-theoretic-foundations/identity-types-and-reflexivity.md)
- [The type theory λΠUN](martin-lof-type-theory-with-one-universe/the-type-theory-lambda-pi-u-n.md)

## Sources

- C. Kapulkin and P. L. Lumsdaine, The simplicial model of univalent foundations (after Voevodsky), Journal of the European Mathematical Society 23(6) (2021), 2071–2126, [https://doi.org/10.4171/jems/1050](https://doi.org/10.4171/jems/1050) (main theorem).
