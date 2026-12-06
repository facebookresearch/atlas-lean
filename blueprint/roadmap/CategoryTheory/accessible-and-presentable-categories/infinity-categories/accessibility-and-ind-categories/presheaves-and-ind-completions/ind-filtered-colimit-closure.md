# Filtered colimits in Ind-completions

For U-small C and an infinite regular cardinal κ, Ind_κ(C) is closed under U-small
κ-filtered colimits in P_U(C). Its κ-filtered colimits are therefore the pointwise
presheaf colimits.

## Proof sketch

Use a cofinal κ-filtered-poset index and the contravariant right-fibration model of
presheaves. Filtered colimits of right fibrations are right fibrations and are homotopy
colimits in that model. A κ-small diagram in the total category of the colimit factors
through a common stage; the stage total category is κ-filtered and supplies its cone.
Thus the colimit right fibration again has a κ-filtered total category.

## Depends on

- [Ind-completion of a small infinity-category](../ind-completion.md)
- [Space-valued presheaves on a small infinity-category](../../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)

## Proof depends on

- [A cofinal filtered-poset model](../filtered-poset-cofinal-model.md)
- [Right fibrations classify contravariant space-valued diagrams](../../../../higher-categories/infinity-category-theory/functors-and-equivalences/fibrations-and-straightening/right-fibration-classification.md)
- [Colimits in functor infinity-categories are pointwise](../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.3.5.3 and full right-fibration/model proof, pp399–400.
