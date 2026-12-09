# Bicategories, 2-categories and an entry to ∞-categories: a graduate reading guide

This guide covers a graduate elective on two-dimensional category theory: bicategories, strict
2-categories, their functors, transformations and modifications, coherence, and internal
adjunctions. It ends with a bridge from nerves and Kan complexes in Topology to quasicategories in Category Theory.
It is an exposition: it states no result of its own and counts toward no total.

## Before you start

- The [monoidal categories guide](../../monoidal-categories/curriculum/README.md), steps 1–3. A
  monoidal category is a bicategory with one object.
- [Adjunctions and Kan extensions](../../adjunctions-and-kan-extensions/README.md).
- For the last part, [simplicial sets](../../../Topology/homotopical-algebra/simplicial-methods/simplicial-set.md).

## Hypotheses and conventions

- *Bicategory* means weak: composition of 1-cells is associative and unital up to coherent
  invertible 2-cells. *Strict 2-category* means these 2-cells are identities. Coherence has two
  forms. The *biequivalence form* says that every bicategory is biequivalent to a strict
  2-category (Leinster §2.3). The *diagram form*, a corollary of it, says that diagrams of
  structure 2-cells commute (Leinster §2.4). Step 3 distinguishes them.
- Functors come in lax, oplax, pseudo and strict forms, and transformations come in lax, oplax
  and strong forms. Sources disagree about names and directions: Leinster's "morphism" is
  Johnson–Yau's "lax functor" (Leinster §1.4 fixes the terminology). Step 2 states the direction
  of every structure 2-cell for the linked declarations. Composites are written in diagrammatic
  order, so `f ≫ g` means first `f`, then `g`.
- Size: `Cat` is a strict 2-category only after fixing universe levels for objects and morphisms.
  Its objects are categories of one fixed size, and the bicategory itself lives one universe up.
- ∞-categories are modelled here only as quasicategories (simplicial sets with inner horn
  fillers). Results about them depend on that model. Model-independent statements, and
  comparisons with complete Segal spaces or simplicial categories, need the homotopy theory of
  [homotopical algebra](../../../Topology/homotopical-algebra/README.md) and are not asserted here.

## Reading order

1. **Bicategories and strict 2-categories.** [CategoryTheory.Bicategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61 "CategoryTheory.Bicategory") is the weak notion and
   [CategoryTheory.Bicategory.Strict](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L40 "CategoryTheory.Bicategory.Strict") the strict one. Categories, functors and natural
   transformations form a bicategory ([CategoryTheory.Cat.bicategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Cat.lean#L227 "CategoryTheory.Cat.bicategory")) that is strict
   ([CategoryTheory.Cat.bicategory.strict](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/Cat.lean#L239 "CategoryTheory.Cat.bicategory.strict")). A category is a
   locally discrete bicategory ([CategoryTheory.LocallyDiscrete](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/LocallyDiscrete.lean#L37 "CategoryTheory.LocallyDiscrete")), and a monoidal category is a
   one-object bicategory ([CategoryTheory.MonoidalSingleObj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/SingleObj.lean#L44 "CategoryTheory.MonoidalSingleObj")). Read Leinster §1.0 and
   Johnson–Yau Chapter 2.
2. **Functors, transformations, modifications.** Read Leinster §§1.1–1.3 and Johnson–Yau
   §§4.1–4.4, then compare their conventions with the linked declarations, whose directions are
   as follows.
   - **Functors.** A lax functor ([CategoryTheory.LaxFunctor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Functor/Lax.lean#L58 "CategoryTheory.LaxFunctor")) has comparison 2-cells
     `𝟙 (F a) ⟶ F (𝟙 a)` and `F f ≫ F g ⟶ F (f ≫ g)`. An oplax functor
     ([CategoryTheory.OplaxFunctor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Functor/Oplax.lean#L55 "CategoryTheory.OplaxFunctor")) has them in the opposite direction. A pseudofunctor
     ([CategoryTheory.Pseudofunctor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Functor/Pseudofunctor.lean#L56 "CategoryTheory.Pseudofunctor")) has them invertible.
   - **Transformations.** A lax transformation between lax functors
     ([CategoryTheory.Lax.LaxTrans](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/NaturalTransformation/Lax.lean#L69 "CategoryTheory.Lax.LaxTrans")) has components `η a : F a ⟶ G a` and 2-cells
     `η a ≫ G f ⟶ F f ≫ η b`.
   - A strong transformation between oplax functors ([CategoryTheory.Oplax.StrongTrans](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/NaturalTransformation/Oplax.lean#L318 "CategoryTheory.Oplax.StrongTrans")), or
     between pseudofunctors ([CategoryTheory.Pseudofunctor.StrongTrans](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/NaturalTransformation/Pseudo.lean#L55 "CategoryTheory.Pseudofunctor.StrongTrans")), has invertible
     2-cells `F f ≫ η b ≅ η a ≫ G f`.
   - **Modifications** between strong transformations of pseudofunctors are
     [CategoryTheory.Pseudofunctor.StrongTrans.Modification](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Modification/Pseudo.lean#L50 "CategoryTheory.Pseudofunctor.StrongTrans.Modification").
3. **Coherence.**
   - **Diagram form.** In the free bicategory on a graph ([CategoryTheory.FreeBicategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Free.lean#L37 "CategoryTheory.FreeBicategory")), each
     hom-category is equivalent to the discrete category of paths
     ([CategoryTheory.FreeBicategory.normalizeEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Coherence.lean#L229 "CategoryTheory.FreeBicategory.normalizeEquiv")). So any two parallel composites of
     structure 2-cells are equal (Leinster §2.4).
   - **Biequivalence form.** Every bicategory is biequivalent to a strict 2-category (Leinster
     §2.3; Johnson–Yau §8.4, via the bicategorical Yoneda embedding of §§8.2–8.3). This form is textbook
     reading only and is not attributed to a linked declaration.
4. **Adjunctions and equivalences inside a bicategory.** See
   [CategoryTheory.Bicategory.Adjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L89 "CategoryTheory.Bicategory.Adjunction") and [CategoryTheory.Bicategory.Equivalence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L242 "CategoryTheory.Bicategory.Equivalence"), and
   Johnson–Yau §§6.1–6.2. In `Cat` these are ordinary adjunctions and equivalences. Comonads in a
   bicategory are [CategoryTheory.Bicategory.Comonad](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Monad/Basic.lean#L39 "CategoryTheory.Bicategory.Comonad") (Johnson–Yau §6.4 treats monads), and
   left extensions in a bicategory are [CategoryTheory.Bicategory.LeftExtension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Extension.lean#L52 "CategoryTheory.Bicategory.LeftExtension").
   The left Kan extensions are those with the universal-property data
   [CategoryTheory.Bicategory.LeftExtension.IsKan](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L58 "CategoryTheory.Bicategory.LeftExtension.IsKan").
5. **Locally groupoidal bicategories.** [CategoryTheory.Bicategory.Pith](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/LocallyGroupoid.lean#L43 "CategoryTheory.Bicategory.Pith") keeps only the
   invertible 2-cells. This links to the groupoid-valued pseudofunctors of the
   [fibered categories guide](../../fibered-categories-and-descent/curriculum/README.md).
6. **The Grothendieck construction.** A pseudofunctor into `Cat` corresponds to a fibered
   category. Continue in the
   [fibered categories guide](../../fibered-categories-and-descent/curriculum/README.md).
7. **Toward ∞-categories.** The nerve and Kan complexes are in Topology; the quasicategory definition is in Category Theory:
   - the [nerve of a category](../../../Topology/simplicial-homotopy-theory/nerve-of-category.md)
     ([CategoryTheory.nerve](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L35 "CategoryTheory.nerve")) is a
     [quasi-category](../../infinity-categories/quasicategories/quasi-category.md)
     ([SSet.Quasicategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/Basic.lean#L40 "SSet.Quasicategory"), [CategoryTheory.Nerve.quasicategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean#L32 "CategoryTheory.Nerve.quasicategory")), as HTT §1.1.2 shows;
   - [Kan complexes](../../../Topology/homotopical-algebra/simplicial-methods/kan-complex.md)
     ([SSet.KanComplex](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean#L39 "SSet.KanComplex")) are the ∞-groupoids;
   - the homotopy category functor [SSet.hoFunctor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L608 "SSet.hoFunctor") is left adjoint to the nerve
     ([CategoryTheory.nerveAdjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialSet/NerveAdjunction.lean#L385 "CategoryTheory.nerveAdjunction"); HTT §1.2.3);
   - simplicially enriched categories ([CategoryTheory.SimplicialCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L48 "CategoryTheory.SimplicialCategory")) are the other
     classical model (HTT §§1.1.4–1.1.5).

## Examples and exercises

- Show that a bicategory with one object and one 1-cell is a commutative monoid (the
  Eckmann–Hilton argument applied to its 2-cells).
- Spans in a category with pullbacks form a bicategory that is not strict. Identify its
  associator.
- Show that an adjunction in the bicategory `Cat` is exactly an ordinary adjunction, and that an
  internal equivalence is an equivalence of categories.
- Show that a pseudofunctor `F : B → Cat` whose 1-cells all act as equivalences sends equivalent
  objects to equivalent categories.
- Show that the nerve of a category is a Kan complex if and only if the category is a groupoid.

## Scope

- **Owned elsewhere.** Simplicial, Joyal and Bergner model structures, homotopy coherent nerves
  and (∞,1)-categorical limits belong to
  [simplicial homotopy theory](../../../Topology/simplicial-homotopy-theory/README.md) and
  [homotopical algebra](../../../Topology/homotopical-algebra/README.md). This guide only points
  to them.
- **Not covered.** Tricategories, (∞,n)-categories for n ≥ 2, and the 2-dimensional pasting
  theorem (Johnson–Yau Chapter 3). These are pointers only.
- **Pointers only.** Enriched and strict 2-categorical material in the
  [enriched categories guide](../../enriched-categories/curriculum/README.md).

## Sources

- T. Leinster, *Basic Bicategories*, arXiv:math/9810017 (1998), §§1.0–1.4, 2.0–2.4.
- N. Johnson, D. Yau, *2-Dimensional Categories*, Oxford University Press, 2021
  (arXiv:2002.06055), Chapters 2, 4 and 6, and §§8.2–8.4.
- J. Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170, Princeton University Press,
  2009, §§1.1.2, 1.1.4–1.1.5, 1.2.3 (author's PDF), including Definition 1.1.2.4.
