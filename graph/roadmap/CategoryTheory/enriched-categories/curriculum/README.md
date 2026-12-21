# Enriched categories: a graduate reading guide

This guide orders the material of a first course on categories enriched in a monoidal category
`V`: enriched categories and functors, ends, weighted (indexed) limits and Kan extensions, and Day
convolution. It follows Kelly's *Basic Concepts*. Where a linked Mathlib declaration states a
notion, the link is given. Where it does not, the step names the textbook reading only, and the
guide does not attribute the statement to any declaration. It is an exposition: it states no
result of its own and counts toward no total.

## Before you start

- The [monoidal categories guide](../../monoidal-categories/curriculum/README.md), steps 1–5:
  monoidal, symmetric and closed structure.
- [Categories, functors and natural transformations](../../categories-and-functors/README.md),
  in particular the ordinary Yoneda lemma and categories of elements.
- [Limits and colimits](../../limits-and-colimits/README.md) and
  [Kan extensions](../../adjunctions-and-kan-extensions/README.md).

## Hypotheses and conventions

- For a monoidal category `V`, Kelly defines `V`-categories, `V`-functors and `V`-natural
  transformations, which form the 2-category `V-CAT` (§1.2). Further structure needs more
  hypotheses:
  - opposite categories and tensor products of `V`-categories need `V` symmetric (§1.4);
  - `V` itself as a `V`-category, and representable `V`-functors, need `V` closed (§§1.5–1.6);
  - ends in `V` and the `V`-category `[A, B]` need `V` symmetric monoidal closed with `V₀`
    complete, and `A` small (§§2.1–2.2).

  Each step below names the hypotheses it uses.
- The underlying ordinary category of a `V`-category has hom-sets `V₀(I, A(x, y))`. Kelly calls
  this `( )₀ : V-CAT → CAT` (§1.3). An *enriched ordinary category*
  ([CategoryTheory.EnrichedOrdinaryCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L41 "CategoryTheory.EnrichedOrdinaryCategory")) is an ordinary category with a `V`-enrichment
  whose underlying hom-sets are identified with its own.
- Size: Kelly works with a universe of sets and enlarges it when `[A, B]` must exist for large
  `A` (§2.6, §3.11). This guide uses small indexing categories throughout and treats those
  enlargement results as pointers only.
- Categories enriched in `Cat` are strict 2-categories. Their weak versions are in the
  [higher categories guide](../../higher-categories/curriculum/README.md).

## Reading order

1. **`V`-categories and `V`-functors.** A `V`-category has hom-objects `A(x, y) ∈ V`, identities
   `I → A(x, x)` and compositions `A(y, z) ⊗ A(x, y) → A(x, z)`, satisfying associativity and unit
   axioms (Kelly §1.2). These are [CategoryTheory.EnrichedCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L59 "CategoryTheory.EnrichedCategory"), with
   [CategoryTheory.eId](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L77 "CategoryTheory.eId") and [CategoryTheory.eComp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L82 "CategoryTheory.eComp"), and the morphisms are
   [CategoryTheory.EnrichedFunctor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L293 "CategoryTheory.EnrichedFunctor").
2. **Change of base and underlying categories.** A lax monoidal functor `V → W` transports
   `V`-categories to `W`-categories ([CategoryTheory.TransportEnrichment](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L116 "CategoryTheory.TransportEnrichment")). Separately, the
   underlying ordinary category with hom-sets `I → A(x, y)` is
   [CategoryTheory.ForgetEnrichment](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L209 "CategoryTheory.ForgetEnrichment") (Kelly §1.3).
3. **Ordinary categories as `Set`-enriched categories.** See
   [CategoryTheory.enrichedCategoryTypeEquivCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L182 "CategoryTheory.enrichedCategoryTypeEquivCategory"). Use it to check every definition below
   against the case `V = Set`.
4. **Closed `V` and representables.** When `V` is closed, it is a `V`-category with hom-objects
   `[x, y]`, and each object gives representable `V`-functors (Kelly §§1.5–1.6). Extraordinary
   `V`-naturality (§1.7) is the notion that ends make universal.
5. **Ends.** Let `V` be symmetric monoidal closed with `V₀` complete, and let `T : Aᵒᵖ ⊗ A → V`.
   An end of `T` is an object `∫_A T(A, A)` with an extraordinary `V`-natural family
   `λ_A : ∫_A T(A, A) → T(A, A)` through which every extraordinary `V`-natural family factors
   uniquely. For small `A` it exists and is
   an equalizer of two maps `∏_A T(A, A) ⇉ ∏_{A,B} [A(A, B), T(A, B)]` (Kelly §2.1, (2.1)–(2.2)).
   Coends are dual.
   - Ordinary (unenriched) ends and coends, of a functor `Jᵒᵖ ⥤ J ⥤ C` into any category `C`,
     are [CategoryTheory.Limits.end_](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/End.lean#L213 "CategoryTheory.Limits.end_"), with universal wedges [CategoryTheory.Limits.Wedge](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/End.lean#L76 "CategoryTheory.Limits.Wedge")
     and factorization [CategoryTheory.Limits.end_.lift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/End.lean#L237 "CategoryTheory.Limits.end_.lift"), and [CategoryTheory.Limits.coend](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/End.lean#L288 "CategoryTheory.Limits.coend").
     The case `C = Set` recovers Kelly's ends for `V = Set`. Ends for a general `V` are textbook
     reading only.
6. **The enriched functor category.** For small `A`, the hom-object of `V`-natural
   transformations is the end `[A, B](F, G) = ∫_A B(FA, GA)`, and `[A, B]` is a `V`-category
   (Kelly §2.2).
   - Now let `J` be an ordinary category and `C` an enriched ordinary category. The linked
     [CategoryTheory.Enriched.FunctorCategory.enrichedHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/FunctorCategory.lean#L60 "CategoryTheory.Enriched.FunctorCategory.enrichedHom") is the ordinary end in `V` of the
     diagram [CategoryTheory.Enriched.FunctorCategory.diagram](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/FunctorCategory.lean#L49 "CategoryTheory.Enriched.FunctorCategory.diagram") `(j, j') ↦ C(F j, G j')` over `J`,
     when that end exists ([CategoryTheory.Enriched.FunctorCategory.HasEnrichedHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/FunctorCategory.lean#L52 "CategoryTheory.Enriched.FunctorCategory.HasEnrichedHom")). This
     matches Kelly's `V`-end only when `A` is the free `V`-category `J_V` on `J`, for which
     Kelly §2.5 assumes `V₀` cocomplete. By §2.5, a `V`-natural family out of `J_V` is the same
     as an ordinary natural family out of `J`, the argument Kelly uses again in §3.8.
   - The `J ⥤ V`-valued refinement is
     [CategoryTheory.Enriched.FunctorCategory.functorEnrichedHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/FunctorCategory.lean#L306 "CategoryTheory.Enriched.FunctorCategory.functorEnrichedHom"), and it recovers the end as a
     limit ([CategoryTheory.Enriched.FunctorCategory.isLimitConeFunctorEnrichedHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/FunctorCategory.lean#L378 "CategoryTheory.Enriched.FunctorCategory.isLimitConeFunctorEnrichedHom")).
7. **The weak and strong Yoneda lemmas.** For symmetric monoidal closed `V`, the weak form (Kelly
   §1.9) identifies `V`-natural transformations `A(x, -) → F` with elements `I → F x`. The strong
   form (§2.4) gives an isomorphism `[A, V](A(x, -), F) ≅ F x` in `V`, natural in `x` and `F`.
   This step is textbook reading only.
8. **Weighted (indexed) limits.** For a weight `F : K → V` and a diagram `G : K → B`, the
   `F`-weighted limit `{F, G}` is an object with a `V`-natural isomorphism
   `B(b, {F, G}) ≅ [K, V](F, B(b, G-))` (Kelly §3.1, (3.1)).
   - For `V = Set`, the conical limit is `lim G = {Δ1, G}` ((3.26), §3.4).
   - For general `V`, a conical limit of an ordinary functor `T : L → B₀` is the limit indexed by
     the weight constant at `I` on the free `V`-category `L_V`. Its defining isomorphism is
     `B(b, lim T) ≅ lim B(b, T-)` (§3.8, (3.51)).
   - Tensors and cotensors are the case `K = 1` (§3.7), and §3.9 explains why conical limits do
     not suffice for general `V`.
   - In the case `V = Set`, Kelly §3.4 shows that `{F, G}` is the ordinary limit of `G` restricted
     to the category of elements of `F`. The linked declarations take exactly this as their
     definition: weighted cones [CategoryTheory.Limits.WeightedCone](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Weighted/HasWeightedLimit.lean#L37 "CategoryTheory.Limits.WeightedCone"), existence
     [CategoryTheory.Limits.HasWeightedLimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Weighted/HasWeightedLimit.lean#L43 "CategoryTheory.Limits.HasWeightedLimit"), and the weighted limit functor
     [CategoryTheory.Functor.weightedLimObj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Weighted/HasWeightedLimit.lean#L271 "CategoryTheory.Functor.weightedLimObj").
   - For enriched ordinary categories, conical limits in this sense (Kelly §3.8, (3.51)) are
     [CategoryTheory.Enriched.HasConicalLimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean#L55 "CategoryTheory.Enriched.HasConicalLimit") and [CategoryTheory.Enriched.HasConicalLimits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Limits/HasConicalLimits.lean#L87 "CategoryTheory.Enriched.HasConicalLimits").
   - General `V`-weighted limits, and ends in a general `V`-category (Kelly §3.10), are textbook
     reading only.
9. **Enriched Kan extensions and density.** The left Kan extension of `G : A → C` along
   `K : A → B` is the weighted colimit `(Lan_K G) b = B(K-, b) ⋆ G` when these colimits exist
   (Kelly §4.1). `[Aᵒᵖ, V]` is the free cocompletion of a small `A` (§4.4), and density is
   introduced in §5.1. The ordinary (`V = Set`) Kan extensions are in
   [adjunctions and Kan extensions](../../adjunctions-and-kan-extensions/README.md). The enriched
   statements are textbook reading only.
10. **Day convolution.** For monoidal `C` and `V`, the Day convolution `F ⊛ G` of `F, G : C → V`
    is a pointwise left Kan extension of the external product `(c, d) ↦ F c ⊗ G d` along
    `⊗ : C × C → C`. The unit is a left Kan extension of the unit of `V` along the unit of `C`.
    - The linked declarations state exactly this: [CategoryTheory.MonoidalCategory.DayConvolution](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/DayConvolution.lean#L66 "CategoryTheory.MonoidalCategory.DayConvolution"),
      unique up to isomorphism ([CategoryTheory.MonoidalCategory.DayConvolution.uniqueUpToIso](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/DayConvolution.lean#L94 "CategoryTheory.MonoidalCategory.DayConvolution.uniqueUpToIso")),
      the unit [CategoryTheory.MonoidalCategory.DayConvolutionUnit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/DayConvolution.lean#L415 "CategoryTheory.MonoidalCategory.DayConvolutionUnit"), and the associator
      [CategoryTheory.MonoidalCategory.DayConvolution.associator](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/DayConvolution.lean#L269 "CategoryTheory.MonoidalCategory.DayConvolution.associator").
    - A monoidal structure on a category of functors whose tensor is Day convolution is packaged by
      [CategoryTheory.MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/DayConvolution.lean#L720 "CategoryTheory.MonoidalCategory.LawfulDayConvolutionMonoidalCategoryStruct"), and built
      under hypotheses on `V` by [CategoryTheory.MonoidalCategory.monoidalOfHasDayConvolutions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monoidal/DayConvolution.lean#L1324 "CategoryTheory.MonoidalCategory.monoidalOfHasDayConvolutions").
    - None of the sources read for this guide develops Day convolution. This step follows the
      definition as the linked declarations state it.
11. **Strict 2-categories as `Cat`-enriched categories.** See [CategoryTheory.CatEnriched](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L45 "CategoryTheory.CatEnriched"),
    which compares with the bicategorical side in the higher categories guide.

## Examples and exercises

- Show that a category enriched in `([0, ∞], ≥, +, 0)` is a generalized (Lawvere) metric space,
  and that `V`-functors are the distance-nonincreasing maps.
- Show that a category enriched in the two-element lattice `{0 ≤ 1}` under `∧` is a preorder.
- Show that a one-object category enriched in abelian groups under `⊗` is a ring, and that
  enriched functors between such one-object categories are ring homomorphisms.
- For `V = Set`, show that the end of `Hom(F-, G-) : Jᵒᵖ × J → Set` is the set of natural
  transformations `F ⟶ G`.
- For `V = Set`, check Kelly's formula `{F, G} = lim(G ∘ d)`, with `d : el F → K` the projection
  from the category of elements, on the weight `F = K(k, -)`. Show that it gives `G k` (the Yoneda
  isomorphism).
- For a commutative ring `R`, show that cochain complexes of `R`-modules, with the Hom complex and
  the tensor product of complexes (with Koszul signs), form a category enriched in cochain
  complexes of `R`-modules. Commutativity is needed for the Hom complex and the tensor product to
  be complexes of `R`-modules. Compare with the existing pages on
  [linear Hom-complex enrichment](../../homological-algebra/homotopy-and-derived-categories/dg-categories-and-dg-functors/linear-hom-complex-enrichment/linear-hom-complex-enriched-category-hom.md)
  and [enriched Hom transport](../transport-and-change-of-base/enriched-hom-transport/README.md).
- For `C` a monoid regarded as a discrete monoidal category and `V = Set`, compute the Day
  convolution of two functors `C → Set` and identify it with convolution of `C`-graded sets.

## Scope

- **Taught here from the textbook.** The enriched-category core, ends, weighted limits, Kan
  extensions and Day convolution. Their result statements are covered on the field's own pages,
  where those exist, and are not restated here.
- **Pointers only.** Simplicially enriched categories and their homotopy theory, in the
  [higher categories guide](../../higher-categories/curriculum/README.md) and
  [homotopical algebra](../../../Topology/homotopical-algebra/README.md).
- **Not covered.** Universe-enlargement theorems (Kelly §§2.6, 3.11–3.12) and essentially
  algebraic theories (Kelly Chapter 6).

## Sources

- G. M. Kelly, *Basic Concepts of Enriched Category Theory*, London Mathematical Society Lecture
  Note Series 64, Cambridge University Press, 1982; reprinted as Reprints in Theory and
  Applications of Categories 10 (2005), §§1.1–1.11, 2.1–2.6, 3.1–3.12, 4.1–4.10, 5.1.
- N. Johnson, D. Yau, *2-Dimensional Categories*, Oxford University Press, 2021
  (arXiv:2002.06055), §1.3.
