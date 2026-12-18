# Monads and algebras: a curriculum guide

This guide organizes the standard graduate course on monads. It covers monads and comonads, their Eilenberg–Moore and Kleisli categories, the comparison functor, Beck's monadicity theorem and its crude form, limits and colimits of algebras, and algebras for endofunctors. It is an exposition: it states no new results and links each result to its page in this wiki or to the exact Mathlib declaration that states it.

## Prerequisites

- Adjunctions, units and counits: [Adjunction between functors](../../adjunctions-and-kan-extensions/adjoint-functors/adjunction.md), and Units 1–5 of [the adjunctions guide](../../adjunctions-and-kan-extensions/curriculum/README.md).
- Coequalizers, reflexive pairs and creation of limits: [Limits and colimits](../../limits-and-colimits/README.md).
- Monoids in a monoidal category, for the description of a monad as a monoid of endofunctors: [Monoidal categories](../../monoidal-categories/README.md).

## Reading order

### 1. Monads and comonads

A monad on $\mathsf{C}$ is an endofunctor $T$ with natural transformations $\eta\colon 1 \Rightarrow T$ and $\mu\colon T^2 \Rightarrow T$ satisfying the unit and associativity laws: [CategoryTheory.Monad](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Basic.lean#L39 "CategoryTheory.Monad"). A comonad is dual: [CategoryTheory.Comonad](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Basic.lean#L55 "CategoryTheory.Comonad"). Equivalently, a monad is a monoid in the monoidal category of endofunctors under composition, [CategoryTheory.Monad.monadMonEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/EquivMon.lean#L92 "CategoryTheory.Monad.monadMonEquiv"). Every adjunction $F \dashv G$ induces the monad $GF$ on the domain of $F$ and the comonad $FG$ on its codomain: [CategoryTheory.Adjunction.toMonad](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean#L48 "CategoryTheory.Adjunction.toMonad") and [CategoryTheory.Adjunction.toComonad](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean#L65 "CategoryTheory.Adjunction.toComonad").

Examples: the free-monoid (list) monad on sets, the powerset monad, the monad $- \times M$ for a monoid $M$, the ultrafilter monad, and the reader, state and exception monads of functional programming.

Source: Barr–Wells, Section 3.1.

### 2. Eilenberg–Moore algebras

A $T$-algebra is an object $A$ with $a\colon TA \to A$ satisfying $a \circ \eta_A = 1_A$ and $a \circ Ta = a \circ \mu_A$: [CategoryTheory.Monad.Algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Algebra.lean#L41 "CategoryTheory.Monad.Algebra"). Morphisms are [CategoryTheory.Monad.Algebra.Hom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Algebra.lean#L68 "CategoryTheory.Monad.Algebra.Hom"). The forgetful functor [CategoryTheory.Monad.forget](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Algebra.lean#L174 "CategoryTheory.Monad.forget") has a left adjoint [CategoryTheory.Monad.free](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Algebra.lean#L182 "CategoryTheory.Monad.free") sending $A$ to $(TA, \mu_A)$, and the adjunction is [CategoryTheory.Monad.adj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Algebra.lean#L200 "CategoryTheory.Monad.adj"). This adjunction induces $T$ again. Coalgebras for a comonad are dual, [CategoryTheory.Comonad.Coalgebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Algebra.lean#L53 "CategoryTheory.Comonad.Coalgebra").

Source: Barr–Wells, Section 3.2, Construction 2 in the proof of Theorem 1, and Section 3.2.4 (coalgebras).

### 3. The Kleisli category

The Kleisli category of $T$ has the objects of $\mathsf{C}$ and morphisms $A \to TB$, composed through $\mu$: [CategoryTheory.Kleisli](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Kleisli.lean#L35 "CategoryTheory.Kleisli"). Its free and forgetful functors form an adjunction inducing $T$: [CategoryTheory.Kleisli.Adjunction.toKleisli](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Kleisli.lean#L101 "CategoryTheory.Kleisli.Adjunction.toKleisli"), [CategoryTheory.Kleisli.Adjunction.fromKleisli](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Kleisli.lean#L111 "CategoryTheory.Kleisli.Adjunction.fromKleisli"), [CategoryTheory.Kleisli.Adjunction.adj](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Kleisli.lean#L120 "CategoryTheory.Kleisli.Adjunction.adj"). For monads in the functional-programming sense the Kleisli category is [CategoryTheory.KleisliCat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Category/KleisliCat.lean#L37 "CategoryTheory.KleisliCat"), and [CategoryTheory.ofTypeMonad](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Types.lean#L32 "CategoryTheory.ofTypeMonad") turns such a monad into a monad on types.

The presentation of a monad by a Kleisli triple (an object map, units and an extension operation $f \mapsto f^{*}$) is on [Kleisli triples correspond to monads](../../../ComputerScience/programming-language-semantics/effects-modules-and-logic-programming/monads-and-the-computational-lambda-calculus/kleisli-triples-correspond-to-monads.md), with the category on [Kleisli triples and Kleisli categories](../../../ComputerScience/programming-language-semantics/effects-modules-and-logic-programming/monads-and-the-computational-lambda-calculus/kleisli-triples-and-kleisli-categories.md).

Source: Barr–Wells, Section 3.2, Construction 1 and Proposition 2.2, and Exercise (STAR) of Section 3.2.

### 4. The comparison functor

Let $F \dashv G$ with $G\colon \mathsf{D} \to \mathsf{C}$ induce the monad $T = GF$. The comparison functor $\Phi\colon \mathsf{D} \to \mathsf{C}^T$ sends $d$ to $(Gd, G\varepsilon_d)$: [CategoryTheory.Monad.comparison](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean#L158 "CategoryTheory.Monad.comparison"). Composing it with the forgetful functor recovers $G$, [CategoryTheory.Monad.comparisonForget](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean#L175 "CategoryTheory.Monad.comparisonForget"). A right adjoint is *monadic* when its comparison functor is an equivalence: [CategoryTheory.MonadicRightAdjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean#L251 "CategoryTheory.MonadicRightAdjoint"). Comonadic left adjoints are dual, [CategoryTheory.ComonadicLeftAdjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean#L283 "CategoryTheory.ComonadicLeftAdjoint").

Barr–Wells (Section 3.2.3 and Exercise (KEM)) show that among the adjunctions inducing $T$, the Eilenberg–Moore adjunction is terminal and the Kleisli adjunction is initial.

### 5. Beck's monadicity theorem

Let $G\colon \mathsf{D} \to \mathsf{C}$ be a right adjoint. A parallel pair $f, g\colon A \rightrightarrows B$ in $\mathsf{D}$ is $G$-split when $Gf, Gg$ have a split coequalizer in $\mathsf{C}$.

- **Beck's theorem (sufficiency).** Suppose $\mathsf{D}$ has coequalizers of $G$-split pairs, and $G$ preserves and reflects them. Then $G$ is monadic: [CategoryTheory.Monad.monadicOfHasPreservesReflectsGSplitCoequalizers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Monadicity.lean#L297 "CategoryTheory.Monad.monadicOfHasPreservesReflectsGSplitCoequalizers"). A variant with "reflects isomorphisms" in place of "reflects $G$-split coequalizers" is [CategoryTheory.Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Monadicity.lean#L364 "CategoryTheory.Monad.monadicOfHasPreservesGSplitCoequalizersOfReflectsIsomorphisms"). A variant with "creates $G$-split coequalizers" is [CategoryTheory.Monad.monadicOfCreatesGSplitCoequalizers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Monadicity.lean#L350 "CategoryTheory.Monad.monadicOfCreatesGSplitCoequalizers").
- **Beck's theorem (necessity).** A monadic functor creates coequalizers of $G$-split pairs: [CategoryTheory.Monad.createsGSplitCoequalizersOfMonadic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Monadicity.lean#L237 "CategoryTheory.Monad.createsGSplitCoequalizersOfMonadic").
- **Crude (reflexive) monadicity.** Suppose $\mathsf{D}$ has reflexive coequalizers, $G$ preserves them and $G$ reflects isomorphisms. Then $G$ is monadic: [CategoryTheory.Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Monadicity.lean#L400 "CategoryTheory.Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms").
- **Comonadicity**, dually: [CategoryTheory.Comonad.comonadicOfHasPreservesReflectsFSplitEqualizers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Comonadicity.lean#L283 "CategoryTheory.Comonad.comonadicOfHasPreservesReflectsFSplitEqualizers") and [CategoryTheory.Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Comonadicity.lean#L379 "CategoryTheory.Comonad.comonadicOfHasPreservesCoreflexiveEqualizersOfReflectsIsomorphisms").

For each $T$-algebra $(A,a)$, the canonical pair $Fa,\varepsilon_{FA}\colon FGFA \rightrightarrows FA$ is reflexive and $G$-split: [CategoryTheory.Monad.MonadicityInternal.main_pair_reflexive](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Monadicity.lean#L63 "CategoryTheory.Monad.MonadicityInternal.main_pair_reflexive") and [CategoryTheory.Monad.MonadicityInternal.main_pair_G_split](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Monadicity.lean#L75 "CategoryTheory.Monad.MonadicityInternal.main_pair_G_split"). Taking the coequalizer of this pair for each algebra, when these coequalizers exist, constructs a left adjoint to the comparison functor: [CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Monadicity.lean#L131 "CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction").

Exercises: show that the forgetful functors from groups, rings, modules and compact Hausdorff spaces are monadic, and that the forgetful functor from topological spaces to sets is not. The group example is Barr–Wells, Exercise (GRPT) of Section 3.2.

Source: Barr–Wells, Section 3.3 (Tripleability), Section 3.4 (Properties of Tripleable Functors) and Section 3.5 (Sufficient Conditions for Tripleability).

### 6. Limits and colimits of algebras

- The forgetful functor from algebras creates limits: [CategoryTheory.Monad.forgetCreatesLimits](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Limits.lean#L114 "CategoryTheory.Monad.forgetCreatesLimits"), with [CategoryTheory.Monad.hasLimit_of_comp_forget_hasLimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Limits.lean#L123 "CategoryTheory.Monad.hasLimit_of_comp_forget_hasLimit").
- It creates colimits that $T$ and $T^2$ preserve: [CategoryTheory.Monad.forgetCreatesColimit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Limits.lean#L236 "CategoryTheory.Monad.forgetCreatesColimit"), [CategoryTheory.Monad.forget_creates_colimits_of_monad_preserves](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Limits.lean#L261 "CategoryTheory.Monad.forget_creates_colimits_of_monad_preserves").
- A reflective subcategory inherits the limits of the ambient category: [CategoryTheory.hasLimitsOfShape_of_reflective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Limits.lean#L341 "CategoryTheory.hasLimitsOfShape_of_reflective").

Source: Barr–Wells, Section 3.4, Theorem 4.2 ($U^T$ creates limits), and Section 9.3 (Colimits of Triple Algebras).

### 7. Algebras for an endofunctor

For an endofunctor $F$, an $F$-algebra is a morphism $FA \to A$ with no axioms: [CategoryTheory.Endofunctor.Algebra](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Endofunctor/Algebra.lean#L39 "CategoryTheory.Endofunctor.Algebra"), with morphisms [CategoryTheory.Endofunctor.Algebra.Hom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Endofunctor/Algebra.lean#L65 "CategoryTheory.Endofunctor.Algebra.Hom"). **Lambek's lemma** says the structure map of an initial $F$-algebra is an isomorphism, [CategoryTheory.Endofunctor.Algebra.Initial.str_isIso](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Endofunctor/Algebra.lean#L225 "CategoryTheory.Endofunctor.Algebra.Initial.str_isIso"), with inverse [CategoryTheory.Endofunctor.Algebra.Initial.strInv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Endofunctor/Algebra.lean#L207 "CategoryTheory.Endofunctor.Algebra.Initial.strInv"). Initial algebras model inductive data types: the natural numbers are the initial algebra of $X \mapsto 1 + X$.

Generalizations with two functors (dialgebras) are developed in this wiki under [Dialgebras of two functors](../dialgebras-of-two-functors/README.md) and [Isomorphisms of dialgebras](../isomorphisms-of-dialgebras/README.md).

### 8. Modules over a monad and bar constructions (elective)

A left module over $T$ is a functor $N$ with an action $TN \Rightarrow N$; a right module $M$ has an action $MT \Rightarrow M$. The general two-sided bar construction $B(M,T,N)$ is a simplicial object with degree-$n$ term $MT^nN$, built from the module actions, multiplication and unit. For a $T$-algebra $A$, the regular-right-module specialization $B(T,T,A)$ is the augmented free bar resolution of $A$: its terms are free $T$-algebras, and the unit gives a contraction after forgetting the algebra structure. May, Section 9, Construction 9.6 and Proposition 9.8, treats the construction and its regular specialization. This wiki develops the abstract monadic theory as follows:

- [Left and right module functors for a monad](../bar-constructions-and-resolutions/left-and-right-module-functors-for-a-monad/README.md)
- [Two-sided monadic bar construction: levelwise core and elementary operators](../bar-constructions-and-resolutions/two-sided-monadic-bar-construction-levelwise-cor/README.md)
- [Two-sided bar: simplicial assembly](../bar-constructions-and-resolutions/two-sided-bar-simplicial-assembly/README.md)
- [Functoriality of the two-sided bar in its module arguments](../bar-constructions-and-resolutions/functoriality-of-the-two-sided-bar-in-its-module/README.md)
- [Balanced tensor products of monadic modules](../bar-constructions-and-resolutions/balanced-tensor-products-of-monadic-modules/README.md)
- [Bar augmentation via balanced pairings](../bar-constructions-and-resolutions/bar-augmentation-via-balanced-pairings/README.md)
- [Bar regular contraction](../bar-constructions-and-resolutions/bar-regular-contraction/README.md)
- [Monad bar resolution](../bar-constructions-and-resolutions/monad-bar-resolution/README.md)
- [Algebra-valued two-sided monadic bar construction](../bar-constructions-and-resolutions/algebra-valued-two-sided-monadic-bar-constructio/README.md)
- [Free bar constructions from an adjunction](../bar-constructions-and-resolutions/free-bar-constructions-from-an-adjunction/README.md)
- [Functoriality of the augmented adjunction bar](../bar-constructions-and-resolutions/functoriality-of-the-augmented-adjunction-bar/README.md)
- [Two-sided bar constructions in a monoidal category](../bar-constructions-and-resolutions/two-sided-bar-constructions-in-a-monoidal-catego/README.md)

The homological use of these resolutions, comonadic resolutions and relative derived functors, belongs to homological algebra. See for example [Abelian coalgebras for an additive left exact comonad](../../homological-algebra/resolutions-and-derived-functors/abelian-coalgebras-for-an-additive-left-exact-co/README.md).

Source for the background on triples: Barr–Wells, Section 3.1.

## Examples and exercises

1. Show that the algebras of the list monad are the monoids, and that those of $- \times M$ are the right $M$-sets.
2. Show that the Kleisli category of the powerset monad is the category of sets and relations.
3. Show that every adjunction factors through the Eilenberg–Moore adjunction of its monad (Unit 4).
4. Show that the inclusion of a reflective subcategory is monadic, using Beck's theorem (Unit 5): the inclusion creates coequalizers of split pairs. Compare [CategoryTheory.monadicOfReflective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Monad/Adjunction.lean#L401 "CategoryTheory.monadicOfReflective").
5. Use Lambek's lemma to show that the covariant powerset functor has no initial algebra.

## Scope boundaries

- Distributive laws, free monads and Lawvere theories (Barr–Wells, Chapter 4 and Sections 9.2 and 9.4) are elective topics. This guide does not develop them.
- Monads in a 2-category, formal theory of monads and $\infty$-monads belong to higher categories.
- Enriched and strong monads belong to enriched and monoidal categories. Strong monads of programming semantics are under [Monads and the computational lambda calculus](../../../ComputerScience/programming-language-semantics/effects-modules-and-logic-programming/monads-and-the-computational-lambda-calculus/README.md).
- Monadic descent and the Bénabou–Roubaud theorem belong to fibered categories and descent.

## Sources

- Michael Barr and Charles Wells, *Toposes, Triples and Theories*, Grundlehren der mathematischen Wissenschaften 278, Springer, 1985; reprinted in Reprints in Theory and Applications of Categories 12 (2005). Chapter 3, Sections 3.1–3.7, and Chapter 9, Sections 9.1–9.4.
- J. P. May, [*The Geometry of Iterated Loop Spaces*](https://www.math.uchicago.edu/~may/BOOKS/geom_iter.pdf), Lecture Notes in Mathematics 271, Springer, 1972. Section 9, Construction 9.6 and Proposition 9.8.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for each declaration linked above.
