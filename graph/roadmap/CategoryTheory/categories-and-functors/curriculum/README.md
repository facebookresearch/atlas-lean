# Categories, functors and natural transformations: a curriculum guide

This guide orders the basic language of category theory from a first undergraduate encounter to the representability results that open a graduate course: categories and isomorphisms, functors, natural transformations, equivalences of categories, and the Yoneda lemma. It organizes existing statements; it adds no results of its own.

Each entry names the standard statement or definition, the canonical Atlas page when one exists, the pinned Mathlib declarations that state it, and where to read it. Mathlib links point to source lines at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Prerequisites

Sets, functions and equivalence relations; groups, rings and vector spaces with their homomorphisms, which supply the first examples. No topology is needed beyond the fundamental group, used in one example.

## Reading order

1. [Categories and isomorphisms](#categories-and-isomorphisms)
2. [Functors](#functors)
3. [Natural transformations](#natural-transformations)
4. [Equivalence of categories](#equivalence-of-categories)
5. [Representability and Yoneda](#representability-and-yoneda)
6. [Size](#size)

## Categories and isomorphisms

- **Category, composition and identities** (undergraduate). A category has objects, hom-sets, an associative composition and two-sided identities.
  Atlas: [Category](../category.md).
  Mathlib: [`CategoryTheory.Category`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Basic.lean#L232 "CategoryTheory.Category").
  Reading: Riehl Def. 1.1.1; Leinster §1.1.
- **Isomorphisms and inverses** (undergraduate). A morphism f is an isomorphism when some g satisfies g∘f = 1 and f∘g = 1; the inverse is unique.
  Mathlib: [`CategoryTheory.Iso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Iso.lean#L54 "CategoryTheory.Iso"), [`CategoryTheory.IsIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Iso.lean#L239 "CategoryTheory.IsIso").
  Reading: Riehl Def. 1.1.10; Leinster §1.1.
- **Monomorphisms and epimorphisms** (undergraduate). f is monic when f∘g = f∘h implies g = h, epic dually; split monos and split epis are monic and epic; both classes are closed under composition.
  Mathlib: [`CategoryTheory.Mono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Basic.lean#L321 "CategoryTheory.Mono"), [`CategoryTheory.Epi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Basic.lean#L314 "CategoryTheory.Epi"), [`CategoryTheory.epi_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Basic.lean#L349 "CategoryTheory.epi_comp"), [`CategoryTheory.SplitMono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EpiMono.lean#L50 "CategoryTheory.SplitMono"), [`CategoryTheory.IsSplitMono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EpiMono.lean#L57 "CategoryTheory.IsSplitMono"), [`CategoryTheory.IsSplitEpi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EpiMono.lean#L79 "CategoryTheory.IsSplitEpi").
  Reading: Riehl Def. 1.2.7; Leinster §5.1 (Ex. 5.1.30); Def. 5.2.17.
- **Opposite category and duality** (undergraduate). C^op has the same objects and reversed arrows; every statement about C dualizes to one about C^op.
  Mathlib: [`CategoryTheory.Category.opposite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Opposites.lean#L115 "CategoryTheory.Category.opposite"), [`CategoryTheory.Functor.op`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Opposites.lean#L208 "CategoryTheory.Functor.op"), [`CategoryTheory.NatTrans.op`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Opposites.lean#L406 "CategoryTheory.NatTrans.op").
  Reading: Riehl Def. 1.2.1; Leinster §1.1.

Exercises:

- Show that the inverse of an isomorphism is unique and that the composite of two isomorphisms is an isomorphism.
- Show that a morphism that is both a split monomorphism and an epimorphism is an isomorphism.
- Give a category with a morphism that is monic and epic but not an isomorphism (the inclusion of the integers into the rationals in rings).

## Functors

- **Functors and functoriality** (undergraduate). A functor preserves sources, targets, composition and identities; consequently it preserves isomorphisms (Riehl Lemma 1.3.8).
  Atlas: [Functor](../functor.md); [Identity functor](../functors-and-their-composition/identity-functor.md); [Composite of two functors](../functors-and-their-composition/functor-composition.md).
  Mathlib: [`CategoryTheory.Functor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Basic.lean#L40 "CategoryTheory.Functor"), [`CategoryTheory.Functor.id`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Basic.lean#L82 "CategoryTheory.Functor.id"), [`CategoryTheory.Functor.comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Basic.lean#L119 "CategoryTheory.Functor.comp"), [`CategoryTheory.Functor.map_isIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Iso.lean#L503 "CategoryTheory.Functor.map_isIso").
  Reading: Riehl Def. 1.3.1; Leinster §1.2.
- **Full, faithful and fully faithful functors** (undergraduate). F is full (faithful) when each map C(c,c') → D(Fc,Fc') is surjective (injective).
  Mathlib: [`CategoryTheory.Functor.Full`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L43 "CategoryTheory.Functor.Full"), [`CategoryTheory.Functor.Faithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L50 "CategoryTheory.Functor.Faithful"), [`CategoryTheory.Functor.FullyFaithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L128 "CategoryTheory.Functor.FullyFaithful").
  Reading: Riehl Def. 1.5.7; Leinster Def. 1.2.16.

Exercises:

- Show that a functor sends isomorphisms to isomorphisms, and give a functor that is not injective on objects but is faithful.
- Show that the composite of two full (faithful) functors is full (faithful).

## Natural transformations

- **Natural transformations** (undergraduate). A natural transformation α: F ⇒ G has components α_c with Gf∘α_c = α_{c'}∘Ff for every f: c → c'.
  Atlas: [Natural transformation](../natural-transformations-and-natural-isomorphisms/natural-transformation.md).
  Mathlib: [`CategoryTheory.NatTrans`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/NatTrans.lean#L53 "CategoryTheory.NatTrans").
  Reading: Riehl Def. 1.4.1; Leinster §1.3.
- **Natural isomorphisms are componentwise isomorphisms** (undergraduate). A natural transformation is invertible in the functor category exactly when every component is an isomorphism.
  Mathlib: [`CategoryTheory.NatIso.isIso_of_isIso_app`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/NatIso.lean#L198 "CategoryTheory.NatIso.isIso_of_isIso_app"), [`CategoryTheory.NatIso.isIso_app_of_isIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/NatIso.lean#L163 "CategoryTheory.NatIso.isIso_app_of_isIso").
  Reading: Riehl Def. 1.4.3; Leinster Def. 1.3.10.
- **Functor categories, vertical and horizontal composition, whiskering** (undergraduate). Functors C → D and natural transformations form a category; horizontal composition satisfies the middle-four interchange law; functors C × D → E correspond to functors C → (D → E).
  Atlas: [Vertical composite of natural transformations](../natural-transformations-and-natural-isomorphisms/vertical-composition-natural-transformations.md).
  Mathlib: [`CategoryTheory.NatTrans.vcomp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/NatTrans.lean#L92 "CategoryTheory.NatTrans.vcomp"), [`CategoryTheory.NatTrans.hcomp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Category.lean#L125 "CategoryTheory.NatTrans.hcomp"), [`CategoryTheory.Functor.whiskerLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Whiskering.lean#L48 "CategoryTheory.Functor.whiskerLeft"), [`CategoryTheory.evaluation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Products/Basic.lean#L233 "CategoryTheory.evaluation"), [`CategoryTheory.Functor.currying`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Functor/Currying.lean#L91 "CategoryTheory.Functor.currying").
  Reading: Riehl Lemmas 1.7.1, 1.7.4, 1.7.7; Leinster §1.3.

Exercises:

- Write down the natural isomorphism between the identity functor and the double-dual functor on finite-dimensional vector spaces (both covariant). The dual functor V ↦ V* is contravariant, so a family of isomorphisms V ≅ V* is not a natural transformation between functors of the same variance; restrict to the groupoid of isomorphisms, where f ↦ (f*)⁻¹ makes dualization covariant, and show that over the real numbers no family of isomorphisms V ≅ V* (V nonzero) is natural there, by testing against multiplication by 2.
- Prove the middle-four interchange law from naturality.

## Equivalence of categories

- **Equivalences of categories** (undergraduate). An equivalence is a pair F: C ⇄ D: G with natural isomorphisms 1 ≅ GF and FG ≅ 1; equivalence is an equivalence relation on categories.
  Atlas: [Equivalence of categories](../equivalences-of-categories/equivalence-of-categories.md).
  Mathlib: [`CategoryTheory.Equivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Equivalence.lean#L82 "CategoryTheory.Equivalence"), [`CategoryTheory.Functor.IsEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Equivalence.lean#L590 "CategoryTheory.Functor.IsEquivalence").
  Reading: Riehl Def. 1.5.4, Lemma 1.5.5; Leinster Def. 1.3.15.
- **Characterizing equivalences: full, faithful, essentially surjective** (undergraduate). A functor is part of an equivalence if and only if it is full, faithful and essentially surjective (the axiom of choice is used to pick inverse objects).
  Atlas: [A fully faithful, essentially surjective functor gives an equivalence](../equivalences-of-categories/functor-as-equivalence.md).
  Mathlib: [`CategoryTheory.Functor.EssSurj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EssentialImage.lean#L106 "CategoryTheory.Functor.EssSurj"), [`CategoryTheory.Functor.essImage`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EssentialImage.lean#L45 "CategoryTheory.Functor.essImage"), [`CategoryTheory.Functor.asEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Equivalence.lean#L627 "CategoryTheory.Functor.asEquivalence").
  Reading: Riehl Thm. 1.5.9; Leinster Def. 1.3.17, Prop. 1.3.18.
- **Skeletons** (graduate). Every category is equivalent to a skeletal full subcategory containing one object from each isomorphism class.
  Mathlib: [`CategoryTheory.Skeletal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Skeletal.lean#L69 "CategoryTheory.Skeletal"), [`CategoryTheory.Skeleton`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Skeletal.lean#L114 "CategoryTheory.Skeleton"), [`CategoryTheory.skeletonEquivalence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Skeletal.lean#L171 "CategoryTheory.skeletonEquivalence"), [`CategoryTheory.IsSkeletonOf`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Skeletal.lean#L86 "CategoryTheory.IsSkeletonOf").
  Reading: Riehl Def. 1.5.16; Leinster §1.3.
- **Groupoids and the core of a category** (undergraduate). A groupoid is a category in which every morphism is invertible; every category has a maximal subgroupoid, its core.
  Mathlib: [`CategoryTheory.Groupoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Groupoid.lean#L40 "CategoryTheory.Groupoid"), [`CategoryTheory.Core`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Core.lean#L37 "CategoryTheory.Core"), [`CategoryTheory.Groupoid.ofIsIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Groupoid.lean#L134 "CategoryTheory.Groupoid.ofIsIso").
  Reading: Riehl Def. 1.1.12, Lemma 1.1.14; Leinster §1.1.
- **Connected groupoids are equivalent to their automorphism groups** (undergraduate). Any connected groupoid is equivalent, as a category, to the one-object groupoid of the automorphism group G(g,g) of any object g, with composition in the groupoid as the group multiplication (Mathlib: the endomorphism monoid End g, whose product f·g is f∘g).
  Atlas: [Connected groupoids are equivalent to their automorphism groups](../../examples-of-categories/connected-groupoid-equivalent-to-automorphism-group.md).
  Reading: Riehl Prop. 1.5.13.

Exercises:

- Prove that the category of finite-dimensional vector spaces over a field is equivalent to the category whose objects are natural numbers and whose morphisms are matrices.
- Show that two skeleta of a category are isomorphic.
- Show that the fundamental groups of a path-connected space at two basepoints are isomorphic, using the groupoid statement of this unit.

## Representability and Yoneda

- **Representable functors and representations** (graduate). A presheaf F is represented by c when F ≅ C(−,c) naturally; dually for covariant functors.
  Mathlib: [`CategoryTheory.yoneda`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L41 "CategoryTheory.yoneda"), [`CategoryTheory.coyoneda`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L87 "CategoryTheory.coyoneda"), [`CategoryTheory.Functor.RepresentableBy`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L282 "CategoryTheory.Functor.RepresentableBy"), [`CategoryTheory.Functor.IsRepresentable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L514 "CategoryTheory.Functor.IsRepresentable"), [`CategoryTheory.Functor.reprX`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L564 "CategoryTheory.Functor.reprX").
  Reading: Riehl Def. 2.1.4; Leinster §4.1.
- **Yoneda lemma** (graduate). Natural transformations C(c,−) ⇒ F correspond bijectively to elements of Fc, naturally in c and F.
  Atlas: [Yoneda lemma, covariant form](../representable-functors-and-the-yoneda-lemma/yoneda-lemma.md).
  Mathlib: [`CategoryTheory.coyonedaEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L990 "CategoryTheory.coyonedaEquiv") is the displayed covariant bijection; [`CategoryTheory.yonedaEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L716 "CategoryTheory.yonedaEquiv") is its presheaf counterpart. The corresponding natural isomorphisms are [`CategoryTheory.coyonedaLemma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L1067 "CategoryTheory.coyonedaLemma") and [`CategoryTheory.yonedaLemma`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L830 "CategoryTheory.yonedaLemma").
  Reading: Riehl Thm. 2.2.4; Leinster Thm. 4.2.1.
- **Yoneda embedding is fully faithful** (graduate). The functor c ↦ C(−,c) from C to presheaves on C is full and faithful.
  Mathlib: [`CategoryTheory.Yoneda.fullyFaithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L132 "CategoryTheory.Yoneda.fullyFaithful"), [`CategoryTheory.Coyoneda.fullyFaithful`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L197 "CategoryTheory.Coyoneda.fullyFaithful").
  Reading: Riehl Cor. 2.2.8; Leinster Cor. 4.3.7.
- **Representing objects are unique up to unique isomorphism** (graduate). If c and c' represent the same functor then c ≅ c' by a unique isomorphism compatible with the representations.
  Atlas: [Representing objects are unique up to isomorphism](../representable-functors-and-the-yoneda-lemma/uniqueness-of-representing-objects.md).
  Mathlib: [`CategoryTheory.Functor.RepresentableBy.uniqueUpToIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Yoneda.lean#L341 "CategoryTheory.Functor.RepresentableBy.uniqueUpToIso").
  Reading: Riehl Prop. 2.3.1, Cor. 2.3.2; Leinster §4.3.

Exercises:

- Show that the forgetful functor from groups to sets is represented by the integers.
- Deduce Cayley's theorem from the Yoneda embedding of a one-object category.
- Use the Yoneda lemma to show that a natural transformation between representable functors comes from a unique morphism.

## Size

- **Small, locally small and essentially small categories** (graduate). A category is small if its arrows form a set, locally small if each hom is a set, essentially small if it is equivalent to a small category.
  Mathlib: [`CategoryTheory.SmallCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Basic.lean#L261 "CategoryTheory.SmallCategory"), [`CategoryTheory.LocallySmall`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EssentiallySmall.lean#L98 "CategoryTheory.LocallySmall"), [`CategoryTheory.EssentiallySmall`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EssentiallySmall.lean#L47 "CategoryTheory.EssentiallySmall").
  Reading: Riehl Defs. 1.1.6, 1.1.7; Leinster §3.2.

Exercises:

- Show that the category of all sets is locally small but not small.
- Show that a category equivalent to a small category need not be small.

## Scope boundaries

Out of scope here, and covered elsewhere:

- [Adjunctions, units and counits, and adjoint functor theorems](../../adjunctions-and-kan-extensions/README.md)
- [Monads and their algebras](../../monads/README.md)
- Bicategories and 2-categories beyond the interchange law
- Enriched categories and enriched Yoneda lemmas

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot. Numbered references in this guide use that edition.
- Tom Leinster, *Basic Category Theory*, Cambridge Studies in Advanced Mathematics 143, Cambridge University Press, 2014 (arXiv:1612.09375).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
