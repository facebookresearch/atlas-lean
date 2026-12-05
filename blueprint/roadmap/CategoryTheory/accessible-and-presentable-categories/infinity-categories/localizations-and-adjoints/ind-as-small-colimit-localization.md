# Ind as a presheaf localization

If U-small C admits κ-small colimits, Ind_κ(C) is the full subcategory of P_U(C) whose presheaves carry those colimits to limits of spaces. It is the accessible localization at maps colim_Ky(c_k)→y(colim_Kc_k) for a U-small set of representatives of κ-small diagrams in C.

## Proof sketch

Representable presheaves carry colimits to limits. Their κ-filtered colimits do the same by the filtered-space comparison. Conversely, a presheaf with this limit property has a κ-filtered element right fibration: a κ-small diagram of elements is extended by its colimit in C and the corresponding compatible point of the presheaf. Orthogonality to the displayed maps is precisely this limit property, by Yoneda and presheaf colimits. The small-map localization theorem supplies the reflector.

## Depends on

- [Ind-completion of a small infinity-category](../accessibility-and-ind-categories/ind-completion.md)
- [Space-valued presheaves on a small infinity-category](../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)

## Proof depends on

- [Filtered colimits and small limits of spaces](../../../limits-and-colimits/infinity-categorical-limits/filtered-colimits-small-limits-spaces.md)
- [Filtered colimits in Ind-completions](../accessibility-and-ind-categories/presheaves-and-ind-completions/ind-filtered-colimit-closure.md)
- [Localization at a small class of maps is presentable](localization-at-small-class-of-maps.md)
- [The higher Yoneda embedding is fully faithful](../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)
- [Higher Yoneda evaluation for arbitrary presheaves](../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-evaluation.md)
- [Small-site presheaf infinity-categories are presentable](../accessibility-and-ind-categories/presheaves-and-ind-completions/infinity-presheaf-category-is-presentable.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 5.3.5.4 and Theorem 5.5.1.1, κ-cocomplete small-category case; Proposition 5.3.5.14 for Yoneda colimits.
