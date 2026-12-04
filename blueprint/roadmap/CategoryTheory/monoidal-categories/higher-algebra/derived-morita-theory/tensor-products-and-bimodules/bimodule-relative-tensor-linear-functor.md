# Relative tensoring by a bimodule is a colimit-preserving linear functor

Let C be U-presentable monoidal with tensor preserving U-small colimits separately. For
associative A,B and a left-B/right-A bimodule N, M↦N⊗_A M defines a U-colimit-preserving
strong right-C-linear functor LMod_A(C)→LMod_B(C). Its right-C comparison is
N⊗_A(M⊗X)≃(N⊗_A M)⊗X.

## Proof sketch

Use the source’s two-sided bar N⊗A^tensor n⊗U(M), retaining the left-B action. The
fixed-module forgetful functors create colimits, and tensor preserves them; therefore
bar realization commutes with each U-small colimit of M. Realizing the pointwise right-C
associativity comparison gives the linearity equivalence and its complete associativity
and unit coherence.

## Depends on

- [Derived relative tensor product](relative-tensor-product.md)
- [Bimodule object in higher algebra](bimodule-object.md)
- [Linear functor between right module infinity-categories](../monoidal-categories-and-algebras/linear-functor-between-module-categories.md)
- [Presentable infinity-category](../../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presentable-infinity-category.md)
- [Left modules are bimodules with the unit as right algebra](left-module-unit-bimodule-comparison.md)

## Proof depends on

- [Fixed-algebra bimodule forgetful functors create colimits in a colimit-compatible target](fixed-bimodule-forgetful-creates-colimits.md)
- [Colimits in functor infinity-categories are pointwise](../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Rune Haugseng, The higher Morita category of En-algebras, Geometry & Topology 21 (2017), DOI 10.2140/gt.2017.21.1631 — [checked edition](https://arxiv.org/pdf/1412.8459v3), Lemma 4.19, Corollary 4.49 and Proposition 4.53, coherent bar/extension construction.
- Dennis Gaitsgory and Nick Rozenblyum, A Study in Derived Algebraic Geometry, Volume I, Mathematical Surveys and Monographs 221, AMS (2017), Chapter I.1 — [checked edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/HA.pdf), §§3.4–3.5, right coefficient actions.
