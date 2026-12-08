# Filtered colimits preserve trivial Kan fibrations

An ordinary filtered colimit of a diagram of trivial Kan fibrations of pointed simplicial sets is a trivial Kan fibration. No condition that the structure maps be monomorphisms or cofibrations is imposed.

## Proof sketch

Apply Cisinski's filtered-closure lemma to the underlying simplicial arrows.
Forgetting the basepoint preserves colimits of nonempty connected diagrams,
and lifting against a pointed boundary or horn with a disjoint basepoint is
the corresponding unpointed lifting problem. In the lemma the lifting test
is surjectivity of the map from potential lifts to commutative squares.
Both the test objects are finite, so this map of sets commutes with filtered
colimits by finite presentability and commutation with finite limits.
The same argument with horns gives the Kan fibration assertion.

## Depends on

- [Pointed simplicial sets](../../../../not-yet-classified/basic/pointed-sset.md)
- [Kan complex](../../../../simplicial-homotopy-theory/kan-quasi-category-foundations/kan-complex.md)

## Proof depends on

- [Finite pointed simplicial sets are finitely presentable](finite-pointed-simplicial-presentability.md)

## Expansion

Formalize the finite lifting square and its common-stage lift.

## Sources

- Denis-Charles Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge University Press (2019), [corrected author edition, July 30, 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Theorem 3.1.8, p. 76, and Lemma 3.1.24 and its proof, p. 85; §3.8.8, p. 125, for adjoining a disjoint basepoint.
