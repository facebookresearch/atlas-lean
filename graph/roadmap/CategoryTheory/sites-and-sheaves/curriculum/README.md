# Sites and sheaves: a graduate reading guide

This guide orders a graduate elective on Grothendieck topologies and sheaves on sites. It runs
from sieves to sheafification, continuous and cocontinuous functors, dense subsites, points and
sheaf cohomology. It links the field's existing pages and the Mathlib declarations that state
each notion. It is an exposition: it states no result of its own and counts toward no total.

## Before you start

- [Limits and colimits](../../limits-and-colimits/README.md), in particular filtered colimits
  and their commutation with finite limits in `Set`.
- [Adjunctions and Kan extensions](../../adjunctions-and-kan-extensions/README.md).
- Presheaves and the Yoneda lemma
  ([categories, functors and natural transformations](../../categories-and-functors/README.md)).
- For motivation, sheaves on a topological space.

## Hypotheses and conventions

- **Topologies and pretopologies.** A *Grothendieck topology* assigns covering sieves (Stacks
  §7.47, Definitions 00YX and 00Z4). A *site* in the Stacks Project is a category with a set of
  covering families satisfying axioms (Definition 00VH). A pretopology generates a topology, and
  sheaves depend only on the topology generated.
- **Size.** Sheafification with values in a category `A` needs enough colimits and limits in `A`
  and size conditions on the site. The plus construction takes colimits over covering sieves,
  which need to be small relative to `A`. Work with a small or essentially small site, or with
  universe levels chosen so that these colimits exist. The Stacks Project instead bounds the size
  of covering families.
- **Coefficients.** Results proved for sheaves of sets do not all transfer to an arbitrary
  coefficient category `A`. Sheafification needs `A` to have the relevant colimits, and a
  forgetful functor that preserves them and reflects isomorphisms. Each step below says which
  coefficients it uses.
- Everything here is 1-categorical. ∞-sheaves and hypercomplete ∞-topoi are not covered.

## Reading order

1. **Sieves and presieves.** See [CategoryTheory.Presieve](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Sieves/Presieve.lean#L48 "CategoryTheory.Presieve") and [CategoryTheory.Sieve](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Sieves/Basic.lean#L50 "CategoryTheory.Sieve"), with
   Stacks §7.47.
2. **Grothendieck topologies and pretopologies.** See [CategoryTheory.GrothendieckTopology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Grothendieck.lean#L72 "CategoryTheory.GrothendieckTopology"),
   its covers [CategoryTheory.GrothendieckTopology.Cover](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Grothendieck.lean#L421 "CategoryTheory.GrothendieckTopology.Cover"), [CategoryTheory.Pretopology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Pretopology.lean#L65 "CategoryTheory.Pretopology") and
   the generated topology [CategoryTheory.Pretopology.toGrothendieck](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Pretopology.lean#L113 "CategoryTheory.Pretopology.toGrothendieck"). The basic examples are
   the open sets of a space ([Opens.grothendieckTopology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Spaces.lean#L47 "Opens.grothendieckTopology")), the coherent, regular and extensive
   topologies ([CategoryTheory.coherentTopology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/Basic.lean#L81 "CategoryTheory.coherentTopology"), [CategoryTheory.regularTopology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/Basic.lean#L128 "CategoryTheory.regularTopology"),
   [CategoryTheory.extensiveTopology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Coherent/Basic.lean#L156 "CategoryTheory.extensiveTopology")), and the topology induced on an over category
   ([field page](../functors-of-sites-and-pullback/topology-on-an-over-category.md)).
3. **The sheaf condition.** For a single sieve, see [CategoryTheory.Presieve.IsSheafFor](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/IsSheafFor.lean#L460 "CategoryTheory.Presieve.IsSheafFor"). With
   coefficients, see [CategoryTheory.Presheaf.IsSheaf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Sheaf.lean#L75 "CategoryTheory.Presheaf.IsSheaf"), and for the category of sheaves,
   [CategoryTheory.Sheaf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Sheaf.lean#L297 "CategoryTheory.Sheaf"). Read Stacks §§7.6–7.7 (Definitions 00VM, 00VR). The topological
   case is [TopCat.Sheaf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Sheaf.lean#L106 "TopCat.Sheaf") ([TopCat.Presheaf.IsSheaf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Sheaf.lean#L83 "TopCat.Presheaf.IsSheaf")). An example of internal structure is
   [the sheaf of morphisms between two sheaves](../sheaf-of-morphisms-of-sheaves.md).
4. **Sheafification.** See [CategoryTheory.presheafToSheaf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Sheafification.lean#L73 "CategoryTheory.presheafToSheaf"), left adjoint to the inclusion
   ([CategoryTheory.sheafificationAdjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Sheafification.lean#L80 "CategoryTheory.sheafificationAdjunction")). Read Stacks §7.10 (Theorem 00WB and the
   universal property 00WH) and §7.49 for sheafification relative to a topology.
5. **The canonical topology.** See [CategoryTheory.Sheaf.canonicalTopology](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Canonical.lean#L103 "CategoryTheory.Sheaf.canonicalTopology") and subcanonical
   topologies ([CategoryTheory.GrothendieckTopology.Subcanonical](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Canonical.lean#L129 "CategoryTheory.GrothendieckTopology.Subcanonical")). Representable presheaves
   are sheaves exactly for subcanonical topologies.
6. **Functoriality: continuous and cocontinuous functors.** See
   [CategoryTheory.Functor.IsContinuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Continuous.lean#L193 "CategoryTheory.Functor.IsContinuous") and [CategoryTheory.Functor.IsCocontinuous](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/CoverLifting.lean#L72 "CategoryTheory.Functor.IsCocontinuous"), with
   Stacks §§7.13 and 7.20. A continuous functor gives a morphism of topoi in the opposite
   direction when its induced sheaf pullback is exact; a cocontinuous functor always gives one
   in the same direction:
   - A *morphism of sites* `f : D → C` is a continuous functor `u : C → D` whose induced pullback
     on sheaves is exact (Stacks Definition 00X1, §7.14). It gives a morphism of topoi
     `Sh(D) → Sh(C)`.
   - A cocontinuous functor `u : C → D` gives a morphism of topoi in the same direction as `u`,
     `Sh(C) → Sh(D)` (Stacks Lemma 00XO, §7.21).

   Continue in the [topos theory guide](../../topos-theory/curriculum/README.md).
7. **Dense subsites and the comparison lemma.** See [CategoryTheory.Functor.IsCoverDense](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/DenseSubsite/Basic.lean#L91 "CategoryTheory.Functor.IsCoverDense"),
   [CategoryTheory.Functor.IsDenseSubsite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/DenseSubsite/Basic.lean#L529 "CategoryTheory.Functor.IsDenseSubsite") and the induced equivalence of sheaf categories
   [CategoryTheory.Functor.IsDenseSubsite.sheafEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/DenseSubsite/Basic.lean#L787 "CategoryTheory.Functor.IsDenseSubsite.sheafEquiv"). The main application is condensed sets
   on profinite sets versus extremally disconnected sets, in the
   [condensed mathematics guide](../../condensed-mathematics/curriculum/README.md).
8. **Points and stalks.** See [CategoryTheory.GrothendieckTopology.Point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/Point/Basic.lean#L69 "CategoryTheory.GrothendieckTopology.Point"), with Stacks §§7.32
   and 7.38 (sites with enough points). The topological stalk is [TopCat.Presheaf.stalk](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Sheaves/Stalks.lean#L81 "TopCat.Presheaf.stalk").
9. **Čech methods and cohomology.** The field page
   [the Čech complex of a presheaf](../sheaf-cohomology-hypercovers-and-torsors/cech-complex-of-a-presheaf.md) comes first, then sheaf
   cohomology on a site ([CategoryTheory.Sheaf.H](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Sites/SheafCohomology/Basic.lean#L56 "CategoryTheory.Sheaf.H")). Homological background is in the
   [homological algebra guide](../../homological-algebra/curriculum/README.md).
10. **Sheaves of modules.** This is the bridge to algebra and geometry:
    [presheaves and sheaves of modules](../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/README.md)
    and [Grothendieck topologies on schemes](../../../AlgebraicGeometry/grothendieck-topologies/README.md).

## Examples and exercises

- Show that the sheaves for the topology of jointly surjective open covers on the open sets of a
  space are the usual sheaves.
- Show that on a category with the trivial topology (only maximal sieves cover) every presheaf is
  a sheaf, and that with the chaotic topology (every sieve covers) only presheaves with
  one-element values are sheaves of sets.
- For a group `G`, put on the category of finite `G`-sets the topology of jointly surjective
  families. Show that representables are sheaves (Stacks §7.9 discusses `G`-sets).
- Show that the sheafification of a presheaf with values in abelian groups is computed by the
  plus construction applied twice.
- Show that the regular topology on compact Hausdorff spaces is subcanonical.

## Scope

- **Owned elsewhere.** Étale, fppf and pro-étale sites of schemes belong to
  [algebraic geometry](../../../AlgebraicGeometry/grothendieck-topologies/README.md). Sheaves of
  modules belong to
  [algebra](../../../Algebra/categories-of-algebraic-structures/sheaves-of-modules/README.md).
- **Continued elsewhere.** Topos-theoretic consequences (subobject classifiers, morphisms of
  topoi) are in the [topos theory guide](../../topos-theory/curriculum/README.md). Descent and
  stacks are in the
  [fibered categories guide](../../fibered-categories-and-descent/curriculum/README.md).
- **Not covered.** Hypercovers, and ∞-sheaves.

## Sources

- The Stacks Project (version ed88ff78), Chapter "Sites and Sheaves" (Tag 00UZ), §§7.6–7.7,
  7.9–7.10, 7.13–7.15, 7.20–7.21, 7.32, 7.38, 7.47, 7.49 (Definitions 00VH, 00VM, 00VR, 00X1,
  00YX, 00Z4; Theorem 00WB; Proposition 00WH; Lemma 00XO).
- A. Vistoli, *Notes on Grothendieck topologies, fibered categories and descent theory*,
  arXiv:math/0412512, §2.3.
