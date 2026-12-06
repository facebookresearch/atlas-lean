# Segal and complete Segal-space presentations

Let sS = Fun(Δᵒᵖ,SSet), where SSet has the Kan–Quillen model structure. A Segal space is a Reedy-fibrant simplicial space W whose spine comparison \(W_m \to W_1 \times_{W_0} \cdots \times_{W_0} W_1\) is a weak equivalence for every m ≥ 2. It is complete when s₀ : W_0 → W_hoequiv is a weak equivalence. Use Rezk's complete Segal-space model structure on this same category and the named comparison models below.

## Depends on

- [Simplicial categories](../kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/simplicial-category.md)
- [Dwyer–Kan equivalences](../kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/dwyer-kan-equivalence.md)
- [Bergner cofibrations and relative computads](../kan-quasi-category-foundations/quasi-category-foundations/coherent-nerve-and-enrichment/bergner-cofibrations-computads.md)
- [Bergner and Joyal model structures and their Quillen comparison](../kan-quasi-category-foundations/quasi-category-foundations/model-structures-and-fibrations/bergner-joyal-quillen-equivalence.md)
- [The maximal core of a quasi-category is Kan](../kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/quasi-category-core-is-kan.md)
- [Categorical equivalences preserve maximal Kan cores](../kan-quasi-category-foundations/quasi-category-foundations/mapping-spaces-and-cores/categorical-equivalence-core-invariance.md)
- [Natural equivalences are detected pointwise](../kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/pointwise-functor-equivalence.md)

## Expansion

1. Segal spines, the endpoint fibration W_1 → W_0 × W_0, and the finite homotopy-pullback comparisons.
2. Completeness, the walking-isomorphism test, and the equivalence between spaces of equivalence arrows and paths in W_0.
3. The Rezk model's Cartesian closure and its named Quillen comparisons with the Bergner simplicial-category model and the Joyal quasicategory model.
4. The distinction between levelwise and localized weak equivalences, including the walking-isomorphism example below.

## Source-specific criteria

### Completeness and Cartesian model structure

Let I be the category with two objects x,y, identity morphisms and a unique isomorphism u : x → y with inverse u⁻¹. Its discrete Segal nerve E is Rezk's walking-isomorphism test. For a Segal space W, the maps Map(E,W) → W_hoequiv and the resulting completeness tests are those of Rezk, Theorem 6.2 and Proposition 6.4. In a complete Segal space, equivalence arrows from x to y form a space weakly equivalent to the path space from x to y in W_0 (Proposition 6.4(4)).

Rezk's complete Segal-space model has monomorphisms as cofibrations and complete Segal spaces as fibrant objects, and is compatible with the Cartesian closed structure of sS (Theorem 7.2). Thus, for any simplicial space X and complete Segal space W, the internal exponential W^X is complete (Corollary 7.3).

### Named presentation comparisons

Use SC with Bergner's Dwyer–Kan model structure, SeCat_f and SeCat_c with the two Segal-precategory model structures of Bergner's paper, and CSS with Rezk's complete Segal-space model structure. In SC, weak equivalences induce weak homotopy equivalences on all mapping simplicial sets and an equivalence on π₀-categories. The two Segal-precategory models have the weak equivalences defined by Dwyer–Kan equivalence after Segal localization. The comparison is the zigzag of Quillen equivalences

SC ← SeCat_f → SeCat_c → CSS.

The left adjoint SeCat_f → SC is the rigidification F of Theorem 8.6; the middle adjunction is the identity comparison of Theorem 7.5; the left adjoint SeCat_c → CSS is the inclusion I of Theorem 6.3. These are comparisons of the stated model structures, with their Dwyer–Kan or localized weak equivalences.

For simplicial sets with the Joyal model structure and simplicial spaces with Rezk's CSS model structure, Joyal–Tierney Theorem 4.11 gives the Quillen equivalence p₁* ⊣ i₁*: p₁ projects Δ × Δ onto its first coordinate and i₁([m]) = ([m],[0]). Thus i₁* takes the zeroth row in the space coordinate. Theorem 4.12 gives the second Quillen equivalence t_! ⊣ t^! defined by their total-space construction. Keep these functors and model structures attached to the comparison.

### Levelwise and localized weak equivalences

Write W_level for maps of simplicial spaces that are Kan–Quillen weak equivalences at every outer degree, and W_CSS for Rezk weak equivalences. Theorem 7.2(4) gives W_level ⊆ W_CSS. This inclusion is strict on the ambient category of simplicial spaces: collapse the discrete Segal nerve E of I to the terminal Segal space *. This map is a Dwyer–Kan equivalence because every mapping space is a singleton and I → * is an equivalence of categories. It is therefore in W_CSS by Theorem 7.7. In degree zero it is the map from two discrete points to one, so it is not in W_level.

The source E is Reedy-fibrant because its matching maps are maps of discrete simplicial sets, hence Kan fibrations; its Segal maps are isomorphisms. It is not complete: E_hoequiv = E_1 has four discrete points while s₀(E_0) consists of the two identities. Between complete Segal spaces the two weak-equivalence tests coincide (Proposition 7.6). The ambient strict inclusion therefore coexists with the Cartesian model property of CSS.

## References

- Charles Rezk, [*A model for the homotopy theory of homotopy theory*](https://doi.org/10.1090/S0002-9947-00-02653-2), *Transactions of the American Mathematical Society* 353 (2001), 973–1007, Section 2.3, Theorem 6.2, Proposition 6.4, Theorem 7.2, Corollary 7.3, Proposition 7.6 and Theorem 7.7; [readable author version](https://arxiv.org/pdf/math/9811037v3#page=15).
- Julia E. Bergner, [*Three models for the homotopy theory of homotopy theories*](https://doi.org/10.1016/j.top.2007.03.002), *Topology* 46 (2007), 397–436, Theorems 6.3, 7.5 and 8.6; [readable author version](https://arxiv.org/pdf/math/0504334v2#page=26).
- André Joyal and Myles Tierney, [*Quasi-categories vs Segal spaces*](https://doi.org/10.1090/conm/431/08278), *Contemporary Mathematics* 431 (2007), 277–326, Theorems 4.11 and 4.12; [readable author version](https://arxiv.org/pdf/math/0607820v2#page=25).
