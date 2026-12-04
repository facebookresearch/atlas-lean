# A criterion for equivalence after deriving an adjunction

Let F:C_1→C_2 be left adjoint to G, and localize C_i at S_i. Suppose S_i contain isomorphisms and satisfy two-out-of-three, f belongs to S_2 exactly when Gf belongs to S_1, and there is a functor R:C_1→C_1 with natural d:R→id such that d_X and the unit R X→G F R X belong to S_1 for every X. Then the left derived functor LF exists, is represented on replacements by F R, and is inverse to the descended G.

## Proof sketch

Two-out-of-three shows F R sends S_1 to S_2. Localize F R and descend the unit and counit using the functor-category universal property. The replacement comparison makes the unit an isomorphism; the triangle identity and the detection condition make the counit an isomorphism. The same construction verifies the left-derived universal property.

## Depends on

- [Localization of an ordinary category](localization-of-a-category.md)

## Proof depends on

- [The functor-category property of ordinary localization](localization-functor-category-universal-property.md)

## Sources

- Daniel Quillen, Rational Homotopy Theory, Annals of Mathematics 90 (1969), 205–295 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/quillen-rational.pdf), Definition of left derived functor and Proposition I.2.3, pp. 214–215.
