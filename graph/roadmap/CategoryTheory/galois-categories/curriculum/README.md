# Galois categories: a graduate reading guide

This guide orders a graduate elective on Grothendieck's Galois categories. It states the axioms
and the fundamental theorem, which says that a Galois category is equivalent to finite continuous
sets over the profinite automorphism group of a fiber functor. It then covers the two motivating
examples, finite field extensions and finite étale covers, through the pages that own them. It is
an exposition: it states no result of its own and counts toward no total.

## Before you start

- [Galois theory](../../../FieldTheory/galois-theory/README.md), including infinite Galois groups
  as profinite groups.
- [Limits and colimits](../../limits-and-colimits/README.md), filtered colimits, and
  pro-representable functors.
- Profinite groups and continuous actions on finite sets
  ([topological groups](../../../Topology/topological-groups/README.md)).

## Hypotheses and conventions

- **Axioms.** Lenstra (Definition 3.1, axioms G1–G6) and the Stacks Project (Definition 0BMY) give
  equivalent axioms for a category `C` with a functor `F : C → FinSets`. In outline: finite limits,
  finite sums and quotients by finite groups of automorphisms exist; morphisms factor as an
  epimorphism followed by a monomorphism, and monomorphisms are inclusions of summands; `F`
  preserves these constructions and epimorphisms, and reflects isomorphisms. Lenstra notes in
  the introduction to his §3 that, unlike Grothendieck's axioms (SGA 1, Exposé V, no. 4), his do
  not mention strict epimorphisms.
- **Size.** The fundamental theorem needs `C` essentially small (Lenstra Theorem 3.5).
- **Linked declarations.** [CategoryTheory.PreGaloisCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Basic.lean#L66 "CategoryTheory.PreGaloisCategory") states the axioms on `C` alone, and
  [CategoryTheory.PreGaloisCategory.FiberFunctor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Basic.lean#L83 "CategoryTheory.PreGaloisCategory.FiberFunctor") the axioms on the functor.
  [CategoryTheory.GaloisCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Basic.lean#L409 "CategoryTheory.GaloisCategory") is a pre-Galois category for which a fiber functor exists.
- **Uniqueness.** Any two fiber functors are isomorphic, and the isomorphism is not canonical.
  The fundamental group is therefore defined only up to inner automorphism once the base point
  varies (Lenstra Theorem 3.5(c)–(d)).
- **Topology.** `Aut F` carries the profinite topology for which each `F X` is a continuous
  finite set. Equivalence onto *all* finite `Aut F`-sets is false in general. The target is finite
  sets with a continuous action.

## Reading order

1. **Axioms and fiber functors.** [CategoryTheory.PreGaloisCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Basic.lean#L66 "CategoryTheory.PreGaloisCategory"),
   [CategoryTheory.PreGaloisCategory.FiberFunctor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Basic.lean#L83 "CategoryTheory.PreGaloisCategory.FiberFunctor") and [CategoryTheory.GaloisCategory](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Basic.lean#L409 "CategoryTheory.GaloisCategory"). Read
   Lenstra Definition 3.1 and Stacks §3 of the chapter Tag 0BQ6 (Definition 0BMY).
2. **Connected and Galois objects.** [CategoryTheory.PreGaloisCategory.IsGalois](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/GaloisObjects.lean#L45 "CategoryTheory.PreGaloisCategory.IsGalois"). A Galois
   object is a connected object whose automorphism group acts transitively on its fiber. Read
   Lenstra §3.12 (subobjects and connected components), §3.13 (prorepresentability) and §3.14
   (Galois objects). In Stacks, read the definition following Lemma 3.7 of the chapter Tag 0BQ6,
   then Lemma 0BN2 (existence of Galois objects).
3. **Pro-representability and the automorphism group.** Pointed Galois objects form a cofiltered
   system that pro-represents `F`. As a consequence, `Aut F` is the limit of the automorphism
   groups of Galois objects ([CategoryTheory.PreGaloisCategory.AutGalois](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Prorepresentability.lean#L218 "CategoryTheory.PreGaloisCategory.AutGalois"),
   [CategoryTheory.PreGaloisCategory.autMulEquivAutGalois](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Prorepresentability.lean#L386 "CategoryTheory.PreGaloisCategory.autMulEquivAutGalois")).
4. **The fundamental theorem.** The functor to continuous `Aut F`-sets
   ([CategoryTheory.PreGaloisCategory.functorToContAction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Equivalence.lean#L40 "CategoryTheory.PreGaloisCategory.functorToContAction"), refining
   [CategoryTheory.PreGaloisCategory.functorToAction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/Action.lean#L35 "CategoryTheory.PreGaloisCategory.functorToAction")) is an equivalence. Read Lenstra Theorem
   3.5 and Stacks Proposition 0BN4. A topological group that satisfies the conclusion is
   recognized by [CategoryTheory.PreGaloisCategory.IsFundamentalGroup](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Galois/IsFundamentalgroup.lean#L229 "CategoryTheory.PreGaloisCategory.IsFundamentalGroup").
5. **Functoriality.** An exact functor `E : C → D` between Galois categories, together with a
   chosen isomorphism `F_D ∘ E ≅ F_C`, induces a continuous homomorphism
   `Aut(F_D) → Aut(F_C)` by precomposition and transport along that isomorphism. The two
   equivalences commute up to natural isomorphism with restriction of actions along this
   homomorphism (Lenstra Theorem 3.20; Stacks Lemma 0BN5).
6. **Example: fields.** For a field `K`, the opposite category of finite étale `K`-algebras,
   equivalently finite étale schemes over `Spec K`, is a Galois category. For a chosen separable closure
   `K^sep`, the fiber at `Spec A` is the set of `K`-algebra maps `Hom_K(A, K^sep)`, with
   fundamental group `Gal(K^sep/K)`. An algebra map `u : A → B` sends a fiber element
   `β : B → K^sep` to `β ∘ u : A → K^sep`: the fiber map goes from `B` to `A`, covariantly
   with the scheme map `Spec B → Spec A`. In particular, the diagonal `K → K×K` induces a
   two-point-to-one-point fiber map. Read Lenstra §2, Theorem 2.9 and Example 3.3, Stacks
   Theorem 0BND and Lemma 0BNE, and the correspondence in
   [Galois theory](../../../FieldTheory/galois-theory/README.md).
7. **Example: covering spaces and schemes.** Finite coverings of a connected, locally
   connected space (Lenstra §3), and finite étale covers of a connected scheme (Lenstra §5). The
   latter give the étale fundamental group, stated in
   [the étale fundamental group and first étale cohomology](../../../AlgebraicGeometry/grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md).

## Examples and exercises

- Show that for a profinite group `π`, finite continuous `π`-sets with the forgetful functor form
  a Galois category, and that the connected objects are the transitive ones.
- Show that a connected object `X` with a point `x ∈ F X` gives an injection `Hom(X, Y) → F Y`,
  `f ↦ F f (x)`.
- Show that a Galois object `X` has `|Aut X| = |F X|`.
- For a finite separable extension `L/K`, choose an embedding into `K^sep` and let `M` be
  its Galois closure. Show that `Spec M` is a Galois object among finite étale schemes over
  `Spec K`, and identify the covering map `Spec M → Spec L` induced by `L ↪ M`.
- Show that every action of `ℤ` on a finite set extends uniquely to a continuous action of the
  profinite completion `ℤ̂`. Deduce that finite `ℤ`-sets and finite continuous `ℤ̂`-sets are
  equivalent, so only the profinite completion of a group is seen by its finite sets.

## Scope

- **Owned elsewhere.** The étale fundamental group of a scheme and its exact sequences belong to
  [algebraic geometry](../../../AlgebraicGeometry/grothendieck-topologies/README.md). Infinite
  Galois theory of fields belongs to [field theory](../../../FieldTheory/galois-theory/README.md).
- **Not covered.** Tannakian categories (the linear analogue) and the pro-étale fundamental
  group, as pointers only.

## Sources

- H. W. Lenstra, *Galois theory for schemes*, course notes, Mathematisch Instituut Leiden
  (electronic edition), §§2–3 and 5 (Definition 3.1, Examples 3.3, §§3.12–3.14, Theorems 3.5 and
  3.20).
- The Stacks Project (version ed88ff78), Chapter "Fundamental Groups of Schemes" (Tag 0BQ6),
  Section 3 "Galois categories" (Definition 0BMY; Lemmas 0BN2, 0BN5; Proposition 0BN4) and
  Section 6 "Fundamental groups" (Theorem 0BND; Lemma 0BNE).
