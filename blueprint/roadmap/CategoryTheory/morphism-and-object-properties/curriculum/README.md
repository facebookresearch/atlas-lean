# Classes of morphisms and objects: a curriculum guide

This guide follows monomorphisms and epimorphisms beyond their definitions: the special classes of epimorphisms, subobjects, separators and generators, classes of morphisms stable under composition and base change, lifting properties, and closure properties of classes of objects.

Each entry names the standard statement or definition, the canonical Atlas page when one exists, the pinned Mathlib declarations that state it, and where to read it. Mathlib links point to source lines at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

## Prerequisites

Monomorphisms and epimorphisms from the [categories and functors guide](../../categories-and-functors/curriculum/README.md); pullbacks, pushouts and equalizers from the [limits guide](../../limits-and-colimits/curriculum/README.md), which should be read first up to its shapes unit.

## Reading order

1. [Special monomorphisms and epimorphisms](#special-monomorphisms-and-epimorphisms)
2. [Subobjects](#subobjects)
3. [Generators](#generators)
4. [Classes of morphisms](#classes-of-morphisms)
5. [Lifting and factorization](#lifting-and-factorization)
6. [Closure of classes of objects](#closure-of-classes-of-objects)

## Special monomorphisms and epimorphisms

- **Monomorphisms in concrete examples and balanced categories** (undergraduate). A category is balanced when every monic epimorphism is an isomorphism; Set is balanced, Ring is not (ℤ → ℚ).
  Mathlib: [`CategoryTheory.Balanced`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Balanced.lean#L31 "CategoryTheory.Balanced"), [`CategoryTheory.isIso_of_mono_of_epi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Balanced.lean#L38 "CategoryTheory.isIso_of_mono_of_epi").
  Reading: Riehl Def. 1.2.7; Leinster §5.1.
- **Regular, strong, extremal and effective epimorphisms** (graduate). split ⇒ regular ⇒ strong ⇒ extremal epimorphism; in Set every epimorphism is split (choice).
  Mathlib: [`CategoryTheory.RegularMono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/RegularMono.lean#L56 "CategoryTheory.RegularMono"), [`CategoryTheory.RegularEpi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/RegularMono.lean#L304 "CategoryTheory.RegularEpi"), [`CategoryTheory.StrongEpi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/StrongEpi.lean#L52 "CategoryTheory.StrongEpi"), [`CategoryTheory.StrongMono`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/StrongEpi.lean#L61 "CategoryTheory.StrongMono"), [`CategoryTheory.ExtremalEpi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ExtremalEpi.lean#L38 "CategoryTheory.ExtremalEpi"), [`CategoryTheory.EffectiveEpi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/EffectiveEpi/Basic.lean#L70 "CategoryTheory.EffectiveEpi").
- **Kernel pairs** (graduate). The kernel pair of f is its pullback along itself; f is monic iff its kernel-pair projections are equal.
  Mathlib: [`CategoryTheory.IsKernelPair`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/KernelPair.lean#L53 "CategoryTheory.IsKernelPair").
  Reading: Leinster Lemma 5.1.32.

Exercises:

- Show that every regular epimorphism is a strong epimorphism.
- Show that the inclusion of the integers into the rationals is an epimorphism of rings that is not regular.
- Show that f is monic if and only if its kernel pair has equal projections.

## Subobjects

- **Subobjects and subfunctors** (graduate). A subobject of c is an isomorphism class of monomorphisms into c; subobjects of c form a partial order. With pullbacks, any two subobjects have a meet; joins need further structure such as images and finite coproducts.
  Mathlib: [`CategoryTheory.MonoOver`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subobject/MonoOver.lean#L62 "CategoryTheory.MonoOver"), [`CategoryTheory.Subobject`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subobject/Basic.lean#L101 "CategoryTheory.Subobject"), [`CategoryTheory.Subfunctor`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Subfunctor/Basic.lean#L35 "CategoryTheory.Subfunctor").
  Reading: Riehl Def. 4.7.8.

Exercises:

- Show that the subobjects of a set correspond to its subsets.
- Show that the subobjects of an object form a partial order.

## Generators

- **Separators, generators and detectors** (graduate). G is a separator when maps out of G distinguish parallel arrows, i.e. C(G,−) is faithful.
  Mathlib: [`CategoryTheory.IsSeparator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Generator/Basic.lean#L544 "CategoryTheory.IsSeparator"), [`CategoryTheory.IsCoseparator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Generator/Basic.lean#L548 "CategoryTheory.IsCoseparator"), [`CategoryTheory.HasSeparator`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Generator/Basic.lean#L842 "CategoryTheory.HasSeparator"), [`CategoryTheory.ObjectProperty.IsSeparating`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Generator/Basic.lean#L76 "CategoryTheory.ObjectProperty.IsSeparating"), [`CategoryTheory.ObjectProperty.IsDetecting`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Generator/Basic.lean#L89 "CategoryTheory.ObjectProperty.IsDetecting").
  Reading: Riehl Def. 4.7.7.

Exercises:

- Show that the one-point set is a separator of Set and that the two-point set is a coseparator.
- Show that G is a separator if and only if the functor C(G,−) is faithful.

## Classes of morphisms

- **Morphism properties and stability** (graduate). Classes of morphisms closed under composition, identities, pullback or pushout; monomorphisms are stable under base change.
  Mathlib: [`CategoryTheory.MorphismProperty.isomorphisms`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Basic.lean#L434 "CategoryTheory.MorphismProperty.isomorphisms"), [`CategoryTheory.MorphismProperty.monomorphisms`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Basic.lean#L437 "CategoryTheory.MorphismProperty.monomorphisms"), [`CategoryTheory.MorphismProperty.epimorphisms`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Basic.lean#L440 "CategoryTheory.MorphismProperty.epimorphisms"), [`CategoryTheory.MorphismProperty.IsStableUnderComposition`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L115 "CategoryTheory.MorphismProperty.IsStableUnderComposition"), [`CategoryTheory.MorphismProperty.IsMultiplicative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L201 "CategoryTheory.MorphismProperty.IsMultiplicative"), [`CategoryTheory.MorphismProperty.IsStableUnderBaseChange`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Limits.lean#L106 "CategoryTheory.MorphismProperty.IsStableUnderBaseChange"), [`CategoryTheory.MorphismProperty.IsStableUnderCobaseChange`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Limits.lean#L117 "CategoryTheory.MorphismProperty.IsStableUnderCobaseChange").
- **Retracts** (graduate). An object A is a retract of X when there are i: A → X and r: X → A with r∘i = 1_A; a retract of an arrow is a retract in the arrow category. Many classes of morphisms are closed under retracts.
  Mathlib: [`CategoryTheory.Retract`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Retract.lean#L26 "CategoryTheory.Retract"), [`CategoryTheory.MorphismProperty.IsStableUnderRetracts`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Retract.lean#L30 "CategoryTheory.MorphismProperty.IsStableUnderRetracts").
  Reading: Riehl §1.2.

Exercises:

- Show that monomorphisms are stable under pullback and that epimorphisms are stable under pushout.
- Show that the class of isomorphisms is stable under retracts.

## Lifting and factorization

- **Lifting properties** (graduate). i has the left lifting property against p when every commutative square from i to p has a diagonal filler.
  Mathlib: [`CategoryTheory.HasLiftingProperty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/LiftingProperties/Basic.lean#L44 "CategoryTheory.HasLiftingProperty"), [`CategoryTheory.MorphismProperty.llp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean#L34 "CategoryTheory.MorphismProperty.llp"), [`CategoryTheory.MorphismProperty.rlp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/LiftingProperty.lean#L39 "CategoryTheory.MorphismProperty.rlp").
- **Weak factorization systems and the small object argument (elective introduction)** (graduate). A weak factorization system (L,R) has L = llp(R), R = rlp(L) and factorizations. In a cocomplete, locally small category, a set of maps whose domains are small relative to the corresponding cell complexes generates a weak factorization system by the small object argument.
  Mathlib: [`CategoryTheory.MorphismProperty.IsWeakFactorizationSystem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/WeakFactorizationSystem.lean#L34 "CategoryTheory.MorphismProperty.IsWeakFactorizationSystem"), [`CategoryTheory.MorphismProperty.HasSmallObjectArgument`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/SmallObject/Basic.lean#L87 "CategoryTheory.MorphismProperty.HasSmallObjectArgument").

Exercises:

- Show that in Set the injections have the left lifting property against the surjections.
- Show that a class defined by a right lifting property is closed under composition, pullback and retracts.

## Closure of classes of objects

- **Closure of object classes under limits, colimits and extensions** (graduate). A class of objects is closed under J-shaped limits when the limit of every J-diagram valued in it lies in it.
  Mathlib: [`CategoryTheory.ObjectProperty.IsClosedUnderLimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/LimitsOfShape.lean#L182 "CategoryTheory.ObjectProperty.IsClosedUnderLimitsOfShape"), [`CategoryTheory.ObjectProperty.IsClosedUnderColimitsOfShape`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/ColimitsOfShape.lean#L191 "CategoryTheory.ObjectProperty.IsClosedUnderColimitsOfShape"), [`CategoryTheory.ObjectProperty.IsClosedUnderExtensions`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/Extensions.lean#L41 "CategoryTheory.ObjectProperty.IsClosedUnderExtensions"), [`CategoryTheory.ObjectProperty.IsStableUnderRetracts`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/Retract.lean#L30 "CategoryTheory.ObjectProperty.IsStableUnderRetracts").

Exercises:

- Let P be a class of objects of C closed under J-shaped limits, and suppose C has J-shaped limits. Show that the full subcategory on P has J-shaped limits and that its inclusion into C creates them.

## Scope boundaries

Out of scope here, and covered elsewhere:

- Model categories and homotopical algebra built on weak factorization systems
- Regular, extensive and adhesive categories
- [Exactness in abelian categories (kernels, cokernels and exact sequences)](../../additive-and-abelian-categories/README.md)
- [Subobject classifiers and toposes](../../topos-theory/README.md)

## Sources

- Emily Riehl, [*Category Theory in Context*](https://github.com/emilyriehl/emilyriehl.github.io/blob/accf376e84029fa27086a56b12da7b31642d3ff3/files/context.pdf), second-edition author manuscript, November 19, 2026 snapshot. Numbered references in this guide use that edition.
- Tom Leinster, *Basic Category Theory*, Cambridge Studies in Advanced Mathematics 143, Cambridge University Press, 2014 (arXiv:1612.09375).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
