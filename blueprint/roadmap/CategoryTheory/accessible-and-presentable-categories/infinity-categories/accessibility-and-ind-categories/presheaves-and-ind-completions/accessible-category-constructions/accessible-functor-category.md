# Accessibility of a small-domain functor category

If C is U-accessible and K is U-small, Fun(K,C) is U-accessible. For a sufficiently enlarged regular τ with K τ-small, it is τ-accessible and its pointwise τ-compact diagrams supply an essentially U-small generating class.

## Proof sketch

Choose κ and τ≫κ with C τ-accessible and K τ-small. Pointwise τ-compact diagrams are compact and form an essentially U-small class. For F:K→C, the cocartesian fibration of τ-compact objects over its values has fibers C^τ/F(k). These fibers are τ-filtered by the Ind presentation; they admit τ-small κ-filtered colimits, and postcomposition transports preserve them. The filtered-section theorem makes the category of compact diagrams over F τ-filtered with cofinal vertex evaluations. Presheaf/Ind density then proves pointwise, and hence globally, that its diagram has colimit F. The rank must be enlarged; no assertion Ind_κ(Fun(K,C₀))≃Fun(K,Ind_κ(C₀)) is made for arbitrary K.

## Depends on

- [Accessible infinity-category](../../accessible-infinity-category.md)

## Proof depends on

- [Enlarging the accessibility rank](../../accessibility-rank-enlargement.md)
- [A pointwise compact diagram](../../pointwise-compact-functor.md)
- [Filtered sections and cofinal evaluation](../../filtered-section-evaluation-cofinality.md)
- [Ind from compact generators](../ind-compact-generation-equivalence.md)
- [Small colimits of compact objects](../../compact-objects-small-colimits.md)
- [Representables generate presheaves under small colimits](../../../../../adjunctions-and-kan-extensions/infinity-kan-extensions/presheaves-generated-by-representables.md)
- [Colimits in functor infinity-categories are pointwise](../../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.4.4.3 and full cofinal-section/compact-generation proof, pp430–431; Warning 5.3.5.16 respected.
