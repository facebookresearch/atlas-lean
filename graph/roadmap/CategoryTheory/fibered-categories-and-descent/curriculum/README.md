# Fibered categories and descent: a graduate reading guide

This guide orders a graduate elective on fibered categories, the Grothendieck construction,
descent data, prestacks and stacks. It follows Vistoli's notes and the Stacks Project, and points
to the Mathlib declarations that state each notion. It is an exposition: it states no result of
its own and counts toward no total.

## Before you start

- The [sites and sheaves guide](../../sites-and-sheaves/curriculum/README.md), steps 1–4:
  sieves, Grothendieck topologies and the sheaf condition.
- The [higher categories guide](../../higher-categories/curriculum/README.md), steps 1–2:
  pseudofunctors and their transformations.
- [Slice and comma categories](../../categories-and-functors/README.md).

## Hypotheses and conventions

- **Cartesian morphisms.** Two notions are in use. A *strongly cartesian* morphism has the
  universal property against every morphism over every composite in the base. This is Stacks
  Definition 02XK, and Vistoli calls it simply "cartesian" (Definition 3.1). Vistoli's Remark
  3.2 notes that the cartesian arrows of SGA 1 are a weaker notion, and that both give the same
  fibered categories. The weaker notion has the universal property only for morphisms lying over
  identities. The linked declarations
  [CategoryTheory.Functor.IsStronglyCartesian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Cartesian.lean#L76 "CategoryTheory.Functor.IsStronglyCartesian") and [CategoryTheory.Functor.IsCartesian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Cartesian.lean#L60 "CategoryTheory.Functor.IsCartesian") state
  the two notions separately. In a fibered category they agree.
- **Fibered categories and pseudofunctors.** Passing from a fibered category to a pseudofunctor
  `Cᵒᵖ → Cat` requires a cleavage, a choice of cartesian lifts, and so uses choice. The converse
  is the Grothendieck construction. The linked descent declarations are stated for a
  pseudofunctor `LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat` rather than for a fibered category.
- **Stacks.** A stack is defined relative to a Grothendieck topology on the base. Whether a
  particular fibered category is a stack (quasi-coherent sheaves for fpqc, for example) is a
  theorem about that example. It belongs to algebraic geometry, not to this field.
- Everything here is (2,1)- or 2-categorical in the sense of the higher categories guide. Higher
  stacks valued in ∞-groupoids are outside this guide.

## Reading order

1. **Categories over a base.** [CategoryTheory.Functor.IsHomLift](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/HomLift.lean#L52 "CategoryTheory.Functor.IsHomLift") says that a morphism lies
   over a given morphism, and [CategoryTheory.BasedCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/BasedCategory.lean#L39 "CategoryTheory.BasedCategory") bundles a category with its
   projection. Read Stacks §4.32 (Categories over categories).
2. **Cartesian morphisms.** See [CategoryTheory.Functor.IsCartesian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Cartesian.lean#L60 "CategoryTheory.Functor.IsCartesian"),
   [CategoryTheory.Functor.IsStronglyCartesian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Cartesian.lean#L76 "CategoryTheory.Functor.IsStronglyCartesian") and their duals
   ([CategoryTheory.Functor.IsCocartesian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Cocartesian.lean#L54 "CategoryTheory.Functor.IsCocartesian")). Read Vistoli §3.1 and Stacks §4.33.
3. **Fibered categories and fibers.** See [CategoryTheory.Functor.IsPreFibered](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Fibered.lean#L53 "CategoryTheory.Functor.IsPreFibered"),
   [CategoryTheory.Functor.IsFibered](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Fibered.lean#L63 "CategoryTheory.Functor.IsFibered") and [CategoryTheory.Functor.Fiber](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Fiber.lean#L35 "CategoryTheory.Functor.Fiber"). Read Vistoli
   §§3.1–3.2 for examples: the codomain fibration of a category with pullbacks, and sheaves over
   a varying base.
4. **The Grothendieck construction.** For a functor into `Cat`, see
   [CategoryTheory.Grothendieck](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Grothendieck.lean#L72 "CategoryTheory.Grothendieck"). For a pseudofunctor, see
   [CategoryTheory.Pseudofunctor.Grothendieck](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Grothendieck.lean#L74 "CategoryTheory.Pseudofunctor.Grothendieck"). Read Vistoli §§3.1.2–3.1.3: a cleavage turns a
   fibered category into a pseudofunctor, and every pseudofunctor arises this way.
5. **Categories fibered in groupoids and in sets; the 2-Yoneda lemma.** Read Vistoli §§3.3–3.6
   and Stacks §4.35 (Definition 003T). An object of the base gives a category fibered in sets,
   and the 2-Yoneda lemma identifies maps out of it with objects of the fiber.
6. **Descent data.** For a family `f i : X i ⟶ S`, see
   [CategoryTheory.Pseudofunctor.DescentData](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/DescentData.lean#L58 "CategoryTheory.Pseudofunctor.DescentData"). Read Vistoli §4.1 and Stacks Definition 026B.
7. **Prestacks and stacks.** See [CategoryTheory.Pseudofunctor.IsPrestackFor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/DescentData.lean#L469 "CategoryTheory.Pseudofunctor.IsPrestackFor"),
   [CategoryTheory.Pseudofunctor.IsPrestack](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/IsPrestack.lean#L158 "CategoryTheory.Pseudofunctor.IsPrestack") and [CategoryTheory.Pseudofunctor.IsStack](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Descent/IsStack.lean#L48 "CategoryTheory.Pseudofunctor.IsStack").
   A prestack is one where descent is fully faithful, and a stack one where it is an
   equivalence. Read Stacks Definition 026F and Vistoli §4.1.
8. **Examples in geometry.** Descent for quasi-coherent sheaves and for morphisms of schemes
   (Vistoli §§4.2–4.3) and descent along torsors (§4.4) are algebraic-geometry material. Read them
   in [Grothendieck topologies and étale cohomology](../../../AlgebraicGeometry/grothendieck-topologies/README.md),
   starting from [the fppf topology on schemes](../../../AlgebraicGeometry/grothendieck-topologies/zariski-flat-and-quasi-compact-topologies/fppf-topology-on-schemes.md).

## Examples and exercises

- For a category `C` with pullbacks, show that the codomain functor `Arrow C → C` is a fibered
  category whose cartesian morphisms are the pullback squares.
- Show that a strongly cartesian morphism is cartesian, and give a functor with a cartesian
  morphism that is not strongly cartesian.
- Show that the Grothendieck construction of a functor `F : C ⥤ Cat` is cofibered over `C`, with
  fiber over `c` isomorphic to `F c`. Then give the contravariant version.
- For the topology of jointly surjective open covers on the open sets of a space, show that the
  pseudofunctor of sheaves of sets is a stack (gluing of sheaves).
- Show that for the trivial topology, where only maximal sieves cover, every pseudofunctor is a
  stack. Then identify when a presheaf of sets, viewed as a category fibered in sets, is a stack.

## Scope

- **Owned elsewhere.** Faithfully flat descent for modules and algebras belongs to the
  commutative algebra pages. Descent for quasi-coherent sheaves, algebraic stacks and gerbes
  belongs to algebraic geometry.
- **Not covered.** Stackification is mentioned only for orientation (Stacks §8.8).
- **Not covered.** Higher stacks and ∞-categorical descent.

## Sources

- A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent theory*,
  arXiv:math/0412512, Chapters 3–4 (§§3.1–3.8, Definition 3.1, Remark 3.2; §§4.1–4.4).
- The Stacks Project (version ed88ff78), Chapter "Categories" (Tag 0011), §§4.32–4.35,
  Definitions 02XK, 02XM, 003T. Chapter "Stacks" (Tag 0266), §§8.3–8.4, Definitions 026B, 026F.
