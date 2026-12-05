# Infinity-categorical localizations exist

For a simplicial set C and a specified simplicial subset W, there is an
infinity-category C[W^−1] and a map C → C[W^−1] satisfying the full W-inverting
functor-category universal property. It is unique up to equivalence.

## Proof sketch

Replace W by the Kan complex Ex∞W, form C⊔_W Ex∞W, and take a Joyal fibrant replacement.
Mapping this pushout into any quasi-category identifies its functor category with the
W-inverting functors on C; the fibrant replacement preserves this comparison. Yoneda
gives uniqueness.

## Depends on

- [Infinity-categorical localization at a class of maps](infinity-categorical-localization.md)
- [Bergner and Joyal presentations are Quillen equivalent](../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/bergner-joyal-quillen-equivalence.md)

## Sources

- Denis-Charles Cisinski, Higher Categories and Homotopical Algebra, Cambridge University Press (2019), DOI 10.1017/9781108588737; corrected author edition of 30 July 2026 — [checked edition](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Proposition 7.1.3, complete proof.
