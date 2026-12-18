# Limits and colimits: a curriculum guide

This guide orders the theory of limits from cones over small diagrams to the first graduate results: uniqueness, the standard shapes, existence from products and equalizers, limits in Set and in functor categories, preservation and creation by functors, the representable nature of limits, interchange of limits, filtered colimits and the density of representables.

Each entry names the standard statement or definition, the canonical Atlas page when one exists, the pinned Mathlib declarations that state it, and where to read it. Mathlib links point to source lines at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Prerequisites

Categories, functors, natural transformations, functor categories and the Yoneda lemma from the [categories and functors guide](../../categories-and-functors/curriculum/README.md); slice and comma categories from the [constructions guide](../../constructions-of-categories/curriculum/README.md).

## Reading order

1. [Cones and universal cones](#cones-and-universal-cones)
2. [Shapes](#shapes)
3. [Existence and construction](#existence-and-construction)
4. [Preservation and creation](#preservation-and-creation)
5. [Interchange and filtered colimits](#interchange-and-filtered-colimits)
6. [Size and density](#size-and-density)

## Cones and universal cones

- **Cones, cocones and limits** (undergraduate). A limit of F: J → C is a terminal cone over F; maps into the limit are determined by their legs (Riehl Lemma 3.1.28).
  Atlas: [Limit of a diagram: a cone with the universal property](../limits-of-diagrams/universal-properties-and-existence-of-limits-and/limit-of-diagram.md).
  Mathlib: [`CategoryTheory.Limits.Cone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Cones.lean#L116 "CategoryTheory.Limits.Cone"), [`CategoryTheory.Limits.Cocone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Cones.lean#L133 "CategoryTheory.Limits.Cocone"), [`CategoryTheory.Limits.IsLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/IsLimit.lean#L48 "CategoryTheory.Limits.IsLimit"), [`CategoryTheory.Limits.HasLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/HasLimits.lean#L89 "CategoryTheory.Limits.HasLimit"), [`CategoryTheory.Limits.limit.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/HasLimits.lean#L222 "CategoryTheory.Limits.limit.lift"), [`CategoryTheory.Limits.limit.isLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/HasLimits.lean#L216 "CategoryTheory.Limits.limit.isLimit").
  Reading: Riehl Defs. 3.1.2, 3.1.5, 3.1.6, Lemma 3.1.28; Leinster §5.1, Def. 5.1.25.
- **Uniqueness of limits** (undergraduate). Any two limit cones over the same diagram are related by a unique isomorphism commuting with the legs.
  Mathlib: [`CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/IsLimit.lean#L153 "CategoryTheory.Limits.IsLimit.conePointUniqueUpToIso"), [`CategoryTheory.Limits.IsLimit.uniqueUpToIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/IsLimit.lean#L140 "CategoryTheory.Limits.IsLimit.uniqueUpToIso").
  Reading: Riehl Prop. 3.1.7; Leinster Cor. 6.1.2.

Exercises:

- Show that two limit cones over the same diagram are uniquely isomorphic.
- Show that maps into a limit object are equal if their composites with every leg are equal.

## Shapes

- **Terminal and initial objects** (undergraduate). A terminal object receives exactly one arrow from each object; terminal objects are unique up to unique isomorphism.
  Atlas: [Terminal object](../shapes-of-limits/terminal-object.md).
  Mathlib: [`CategoryTheory.Limits.IsTerminal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L50 "CategoryTheory.Limits.IsTerminal"), [`CategoryTheory.Limits.terminal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Terminal.lean#L68 "CategoryTheory.Limits.terminal"), [`CategoryTheory.Limits.IsTerminal.uniqueUpToIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L142 "CategoryTheory.Limits.IsTerminal.uniqueUpToIso").
  Reading: Riehl Def. 1.6.14, Lemma 1.6.16, Def. 3.1.11; Leinster Def. 2.1.7, Lemma 2.1.8.
- **Products and coproducts** (undergraduate). A product of a family of objects is a limit over a discrete diagram.
  Mathlib: [`CategoryTheory.Limits.Fan`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L54 "CategoryTheory.Limits.Fan"), [`CategoryTheory.Limits.HasProducts`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L477 "CategoryTheory.Limits.HasProducts").
  Reading: Riehl Defs. 3.1.9, 3.1.23; Leinster Def. 5.1.1, Def. 5.2.2.
- **Equalizers and coequalizers** (undergraduate). An equalizer of f,g: X ⇉ Y is a universal arrow e with fe = ge; equalizers are monic.
  Mathlib: [`CategoryTheory.Limits.Fork`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Equalizers.lean#L319 "CategoryTheory.Limits.Fork"), [`CategoryTheory.Limits.equalizer`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Equalizers.lean#L685 "CategoryTheory.Limits.equalizer").
  Reading: Riehl Defs. 3.1.13, 3.1.23; Leinster Ex. 5.1.12, Def. 5.2.7.
- **Pullbacks, pushouts and the pasting lemma** (undergraduate). In a diagram of two adjacent commutative squares whose right square is a pullback, the left square is a pullback iff the outer rectangle is.
  Mathlib: [`CategoryTheory.Limits.PullbackCone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/PullbackCone.lean#L88 "CategoryTheory.Limits.PullbackCone"), [`CategoryTheory.Limits.pullback`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L96 "CategoryTheory.Limits.pullback"), [`CategoryTheory.IsPullback`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L61 "CategoryTheory.IsPullback"), [`CategoryTheory.IsPullback.paste_horiz`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L191 "CategoryTheory.IsPullback.paste_horiz"), [`CategoryTheory.IsPullback.paste_horiz_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L243 "CategoryTheory.IsPullback.paste_horiz_iff"), [`CategoryTheory.IsPullback.paste_vert`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L174 "CategoryTheory.IsPullback.paste_vert"), [`CategoryTheory.IsPushout`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L78 "CategoryTheory.IsPushout"), [`CategoryTheory.Limits.pushout`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L104 "CategoryTheory.Limits.pushout").
  Reading: Riehl Def. 3.1.15; Leinster §5.1, Def. 5.2.11.
- **Kernels, images and ends** (graduate). A kernel is an equalizer with the zero map; an end of a bifunctor C^op × C → D is a universal wedge.
  Mathlib: [`CategoryTheory.Limits.kernel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Kernels.lean#L268 "CategoryTheory.Limits.kernel"), [`CategoryTheory.Limits.image`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Images.lean#L355 "CategoryTheory.Limits.image"), [`CategoryTheory.Limits.Wedge`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/End.lean#L76 "CategoryTheory.Limits.Wedge"), [`CategoryTheory.Limits.end_`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/End.lean#L213 "CategoryTheory.Limits.end_").
  Reading: Leinster Ex. 5.1.28.

Exercises:

- Compute products, equalizers and pullbacks in Set, in groups and in a preorder.
- Prove the pasting lemma for pullbacks.
- Show that every equalizer is a monomorphism.

## Existence and construction

- **Limits in Set** (undergraduate). Set is complete and cocomplete: the limit of a small diagram is the set of compatible families.
  Mathlib: [`CategoryTheory.Limits.Types.limitCone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Types/Limits.lean#L147 "CategoryTheory.Limits.Types.limitCone"), [`CategoryTheory.Limits.Types.limitConeIsLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Types/Limits.lean#L153 "CategoryTheory.Limits.Types.limitConeIsLimit"), [`CategoryTheory.Limits.Types.hasLimitsOfSize`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Types/Limits.lean#L186 "CategoryTheory.Limits.Types.hasLimitsOfSize"), [`CategoryTheory.Limits.Types.hasColimitsOfSize`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Types/Colimits.lean#L120 "CategoryTheory.Limits.Types.hasColimitsOfSize").
  Reading: Riehl Def. 3.2.3, Thm. 3.2.4, Prop. 3.6.1; Leinster §5.1, Def. 6.3.6.
- **Limits from products and equalizers** (graduate). When the indicated products and equalizer exist, the limit of a diagram is constructed as the equalizer of two maps between products; a category with all small products and equalizers is complete.
  Atlas: [A category with all small products and equalizers has all small limits](../shapes-of-limits/limits-from-products-equalizers.md).
  Mathlib: [`CategoryTheory.Limits.has_limits_of_hasEqualizers_and_products`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Constructions/LimitsOfProductsAndEqualizers.lean#L130 "CategoryTheory.Limits.has_limits_of_hasEqualizers_and_products"), [`CategoryTheory.Limits.hasLimit_of_equalizer_and_product`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Constructions/LimitsOfProductsAndEqualizers.lean#L112 "CategoryTheory.Limits.hasLimit_of_equalizer_and_product").
  Reading: Riehl Thm. 3.2.11; Leinster §5.1.
- **Finite limits from a terminal object and pullbacks** (graduate). A category with pullbacks and a terminal object has all finite limits.
  Mathlib: [`CategoryTheory.Limits.hasFiniteLimits_of_hasTerminal_and_pullbacks`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Constructions/LimitsOfProductsAndEqualizers.lean#L265 "CategoryTheory.Limits.hasFiniteLimits_of_hasTerminal_and_pullbacks"), [`CategoryTheory.Limits.HasFiniteLimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/FiniteLimits.lean#L42 "CategoryTheory.Limits.HasFiniteLimits").
  Reading: Riehl Thm. 3.5.17.
- **Functoriality of limits** (graduate). A choice of limits for all J-diagrams assembles into a functor lim: C^J → C.
  Mathlib: [`CategoryTheory.Limits.lim`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/HasLimits.lean#L558 "CategoryTheory.Limits.lim"), [`CategoryTheory.Limits.HasLimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/HasLimits.lean#L112 "CategoryTheory.Limits.HasLimitsOfShape").
  Reading: Riehl Prop. 3.3.1, Cor. 3.3.3; Leinster Prop. 6.1.4.
- **Limits in functor categories are pointwise** (graduate). If C has J-shaped limits then so does C^A, computed objectwise; evaluation functors jointly reflect limits.
  Mathlib: [`CategoryTheory.Limits.functorCategoryHasLimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/FunctorCategory/Basic.lean#L162 "CategoryTheory.Limits.functorCategoryHasLimitsOfShape"), [`CategoryTheory.Limits.evaluationJointlyReflectsLimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/FunctorCategory/Basic.lean#L56 "CategoryTheory.Limits.evaluationJointlyReflectsLimits"), [`CategoryTheory.Limits.combinedIsLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/FunctorCategory/Basic.lean#L96 "CategoryTheory.Limits.combinedIsLimit").
  Reading: Riehl Prop. 3.4.9; Leinster Thm. 6.2.5.
- **Limits in comma, slice and arrow categories; Cat is complete** (graduate). For L: A → T and R: B → T, the comma category (L ↓ R) has J-shaped limits when A and B have them and R preserves them; the arrow category of T has J-limits when T does; a slice C/B has small limits when C has wide pullbacks; the category of small categories (objects and morphisms in one universe) has all small limits.
  Mathlib: [`CategoryTheory.Comma.hasLimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Comma.lean#L171 "CategoryTheory.Comma.hasLimitsOfShape"), [`CategoryTheory.Arrow.hasLimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Comma.lean#L222 "CategoryTheory.Arrow.hasLimitsOfShape"), [`CategoryTheory.Over.hasLimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Constructions/Over/Basic.lean#L46 "CategoryTheory.Over.hasLimits"), [anonymous instance, source line in `Mathlib.CategoryTheory.Category.Cat.Limit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Cat/Limit.lean#L160).
  Reading: Riehl Props. 3.4.8, 3.6.5, 3.6.6.

Exercises:

- Construct the limit of a small diagram in Set as the set of compatible families.
- Assuming the indicated products and equalizer exist, construct the limit of a diagram as an equalizer of two maps between products.
- Show that a category with a terminal object and pullbacks has binary products and equalizers.

## Preservation and creation

- **Preservation, reflection and creation of limits** (graduate). Fully faithful functors reflect limits; equivalences preserve, reflect and create them; a functor creating limits lifts their existence.
  Mathlib: [`CategoryTheory.Limits.PreservesLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean#L56 "CategoryTheory.Limits.PreservesLimit"), [`CategoryTheory.Limits.PreservesLimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean#L68 "CategoryTheory.Limits.PreservesLimitsOfShape"), [`CategoryTheory.Limits.ReflectsLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean#L283 "CategoryTheory.Limits.ReflectsLimit"), [`CategoryTheory.CreatesLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Creates.lean#L72 "CategoryTheory.CreatesLimit"), [`CategoryTheory.hasLimit_of_created`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Creates.lean#L165 "CategoryTheory.hasLimit_of_created"), [`CategoryTheory.Limits.fullyFaithful_reflectsLimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Preserves/Basic.lean#L582 "CategoryTheory.Limits.fullyFaithful_reflectsLimits"), [`CategoryTheory.Functor.mapCone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Cones.lean#L525 "CategoryTheory.Functor.mapCone").
  Reading: Riehl Defs. 3.4.1, 3.4.7, Lemmas 3.4.5, 3.4.6; Leinster §5.3, Def. 5.3.5.
- **Representable nature of limits; representables preserve limits** (graduate). C(c, lim F) ≅ lim C(c, F−) naturally; covariant representables preserve all limits and jointly reflect them.
  Mathlib: [`CategoryTheory.Limits.IsLimit.homIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/IsLimit.lean#L481 "CategoryTheory.Limits.IsLimit.homIso"), [`CategoryTheory.Limits.limit.homIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/HasLimits.lean#L329 "CategoryTheory.Limits.limit.homIso"), [`CategoryTheory.coyonedaPreservesLimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Yoneda.lean#L144 "CategoryTheory.coyonedaPreservesLimitsOfShape"), [`CategoryTheory.coyonedaJointlyReflectsLimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Yoneda.lean#L148 "CategoryTheory.coyonedaJointlyReflectsLimits").
  Reading: Riehl Thms. 3.5.2, 3.5.5, 3.5.6; Leinster Prop. 6.2.2.
- **Right adjoints preserve limits (pointer to adjunctions)** (graduate). Right adjoints preserve all limits that exist; left adjoints preserve colimits.
  Atlas: [Right adjoints preserve limits](../../adjunctions-and-kan-extensions/preservation-of-limits-and-colimits-by-adjoints/right-adjoints-preserve-limits.md).
  Mathlib: [`CategoryTheory.Adjunction.rightAdjoint_preservesLimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Limits.lean#L197 "CategoryTheory.Adjunction.rightAdjoint_preservesLimits"), [`CategoryTheory.Adjunction.leftAdjoint_preservesColimits`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Adjunction/Limits.lean#L87 "CategoryTheory.Adjunction.leftAdjoint_preservesColimits").
  Reading: Riehl Thm. 4.5.2; Leinster Thm. 6.3.1.

Exercises:

- Show that a fully faithful functor reflects limits.
- Show that C(c,−) preserves all limits that exist.
- Show that the forgetful functor from groups to sets creates limits but does not preserve coproducts.

## Interchange and filtered colimits

- **Limits commute with limits** (graduate). For F: I × J → C with the relevant limits, lim_I lim_J F ≅ lim_J lim_I F ≅ lim_{I×J} F.
  Mathlib: [`CategoryTheory.Limits.limitFlipCompLimIsoLimitCompLim`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Fubini.lean#L534 "CategoryTheory.Limits.limitFlipCompLimIsoLimitCompLim"), [`CategoryTheory.Limits.limitCurrySwapCompLimIsoLimitCurryCompLim`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Fubini.lean#L658 "CategoryTheory.Limits.limitCurrySwapCompLimIsoLimitCurryCompLim").
  Reading: Riehl Thm. 3.8.1; Leinster Prop. 6.2.8.
- **Filtered categories and filtered colimits commute with finite limits in Set** (graduate). For J filtered and K finite, the canonical map colim_J lim_K F → lim_K colim_J F in Set is a bijection.
  Mathlib: [`CategoryTheory.IsFiltered`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Filtered/Basic.lean#L94 "CategoryTheory.IsFiltered"), [`CategoryTheory.IsCofiltered`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Filtered/Basic.lean#L588 "CategoryTheory.IsCofiltered"), [`CategoryTheory.Limits.colimitLimitToLimitColimit_isIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/FilteredColimitCommutesFiniteLimit.lean#L320 "CategoryTheory.Limits.colimitLimitToLimitColimit_isIso").
  Reading: Riehl Def. 3.8.7, Thm. 3.8.9.
- **Final functors** (graduate). F: I → J is final when every comma category (j ↓ F) is connected; then for every functor G on J that has a colimit, the colimit of G∘F is canonically isomorphic to the colimit of G. Elective; the entry follows the Mathlib statement.
  Mathlib: [`CategoryTheory.Functor.Final`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Final.lean#L91 "CategoryTheory.Functor.Final"), [`CategoryTheory.Functor.Final.colimitIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Final.lean#L339 "CategoryTheory.Functor.Final.colimitIso"), [`CategoryTheory.Functor.Initial`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Final.lean#L99 "CategoryTheory.Functor.Initial").

Exercises:

- Show that limits commute with limits.
- Give a finite limit and a non-filtered colimit in Set that do not commute.
- Show that a category with a terminal object is filtered and that the inclusion of the terminal object is final.

## Size and density

- **Freyd: small complete categories are preorders** (graduate). A small category with all small products is a preorder.
  Mathlib: [anonymous instance, source line in `Mathlib.CategoryTheory.Limits.SmallComplete`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/SmallComplete.lean#L49).
  Reading: Riehl Prop. 3.7.3.
- **Every presheaf is a colimit of representables** (graduate). Every presheaf on a small category is canonically a colimit of representables. In the usual contravariant category-of-elements convention, that category indexes the colimit; for the covariant `Functor.Elements` construction applied to a presheaf on the opposite category, the index is its opposite.
  Mathlib: [`CategoryTheory.denseAtYoneda`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/DenseAtYoneda.lean#L181 "CategoryTheory.denseAtYoneda"), [`CategoryTheory.Functor.Elements.isColimitUliftYonedaCocone`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/KanExtension/DenseAtYoneda.lean#L150 "CategoryTheory.Functor.Elements.isColimitUliftYonedaCocone").
  Reading: Riehl Thms. 6.5.9, 6.5.10; Leinster Thm. 6.2.17.
- **Ind-objects (elective introduction)** (graduate). An ind-object is a presheaf that is a filtered colimit of representables; Ind(C) is their full subcategory.
  Mathlib: [`CategoryTheory.Limits.IsIndObject`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Indization/IndObject.lean#L131 "CategoryTheory.Limits.IsIndObject"), [`CategoryTheory.Ind`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Indization/Category.lean#L71 "CategoryTheory.Ind").

Exercises:

- Prove Freyd's theorem: a small category with all small products is a preorder.
- Write a presheaf as the colimit of representables over its category of elements.

## Scope boundaries

Out of scope here, and covered elsewhere:

- [Adjoint functor theorems and Kan extensions](../../adjunctions-and-kan-extensions/README.md)
- Weighted limits, ends and coends in enriched categories
- Accessible and locally presentable categories
- [Sheaf conditions as limits](../../sites-and-sheaves/README.md)
- [Biproducts and limits in additive categories](../../additive-and-abelian-categories/README.md)

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot. Numbered references in this guide use that edition.
- Tom Leinster, *Basic Category Theory*, Cambridge Studies in Advanced Mathematics 143, Cambridge University Press, 2014 (arXiv:1612.09375).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
