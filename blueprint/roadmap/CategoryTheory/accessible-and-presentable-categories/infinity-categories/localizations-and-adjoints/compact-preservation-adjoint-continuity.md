# Compact preservation and continuity of the right adjoint

Let F:C⇄D:G be an adjunction and let κ be regular. Suppose C and D admit U-small κ-filtered colimits. If G preserves them, F preserves κ-compact objects. Conversely, if C is κ-accessible and F preserves κ-compact objects, G preserves those colimits.

## Proof sketch

The first implication is Map_D(Fc,−)=Map_C(c,G−). For the converse write C=Ind_κ(C0) and test the comparison G(colim d_i)←colim Gd_i at every representable c∈C0. Adjunction reduces each test to the κ-compactness of Fc. Pointwise presheaf colimits and Yoneda identify the comparison as an equivalence, so G is κ-continuous.

## Depends on

- [Adjunction of infinity-categories](../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)
- [Kappa-compact object in an infinity-category](../accessibility-and-ind-categories/kappa-compact-object.md)
- [Accessible infinity-category](../accessibility-and-ind-categories/accessible-infinity-category.md)

## Proof depends on

- [Filtered colimits in Ind-completions](../accessibility-and-ind-categories/presheaves-and-ind-completions/ind-filtered-colimit-closure.md)
- [Higher Yoneda evaluation for arbitrary presheaves](../../../higher-categories/infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-evaluation.md)
- [Colimits in functor infinity-categories are pointwise](../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.5.7.2, both directions and complete proof.
