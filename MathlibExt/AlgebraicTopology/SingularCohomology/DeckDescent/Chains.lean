/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularCohomology.DeckDescent.Lifts
public import MathlibExt.AlgebraicTopology.SingularCohomology.Basic
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Equivariant Hom cochains on integral singular chains of a cover

Use the actual maps on integral singular chains and the trivial action on the coefficient
group. The resulting differential on group-ring Hom is precomposition with the boundary.
-/

@[expose] public noncomputable section
open CategoryTheory AlgebraicTopology HomologicalComplex Opposite
open Representation

universe u
namespace DeckCochains

abbrev K (X : TopCat.{u}) := singularIntegralChainFunctor.obj X
abbrev A (G : Type u) := MonoidAlgebra ℤ G
variable {E X : TopCat.{u}} (p : E ⟶ X) {G : Type u} [Group G] [MulAction G E]
variable (h : IsQuotientCoveringMap p G)

abbrev moveChain (g : G) : K E ⟶ K E := singularIntegralChainFunctor.map (move p h g)
abbrev projectChain : K E ⟶ K X := singularIntegralChainFunctor.map p

lemma moveChain_project (g : G) : moveChain p h g ≫ projectChain p = projectChain p := by
  rw [moveChain, projectChain, ← Functor.map_comp, move_proj]

def action (n : ℕ) : Representation ℤ G ((K E).X n) where
  toFun g := ((moveChain p h g).f n).hom.toIntLinearMap
  map_one' := by
    have eq : moveChain p h 1 = 𝟙 (K E) := (congrArg singularIntegralChainFunctor.map
      (move_one p h)).trans (singularIntegralChainFunctor.map_id E)
    rw [eq]; rfl
  map_mul' g t := by rw [moveChain, move_mul, Functor.map_comp]; rfl

abbrev term (n : ℕ) := ModuleCat.of (A G) (action p h n).asModule

def boundaryHom (i j : ℕ) : (action p h i).IntertwiningMap (action p h j) where
  toLinearMap := ((K E).d i j).hom.toIntLinearMap
  isIntertwining' g := by
    apply LinearMap.ext; intro x; exact ConcreteCategory.congr_hom ((moveChain p h g).comm i j) x

def ringBoundary (i j : ℕ) : term p h i ⟶ term p h j := ModuleCat.ofHom
  (IntertwiningMap.equivLinearMapAsModule _ _ (boundaryHom p h i j))

/-- **Integral singular chains upstairs carry the deck group-ring boundary.** For a quotient
covering with acting group $G$, postcomposition with each deck translation acts on singular
chains. The chain groups are left $\mathbb Z[G]$-modules, and the ordinary singular boundary
is a homomorphism of these modules in each degree.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, printed p. 328, for the group-ring chains of a universal cover.
The construction for an arbitrary quotient covering is derived here. -/
def upstairs : ChainComplex (ModuleCat.{u} (A G)) ℕ where
  X := term p h
  d := ringBoundary p h
  shape i j hij := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply (action p h j).asModuleEquiv.injective
    change (K E).d i j _ = 0; rw [(K E).shape i j hij]; rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    apply (action p h k).asModuleEquiv.injective
    exact ConcreteCategory.congr_hom ((K E).d_comp_d i j k) ((action p h i).asModuleEquiv x)

lemma upstairs_d (i j : ℕ) (x : (upstairs p h).X i) :
    (action p h j).asModuleEquiv ((upstairs p h).d i j x) =
      (K E).d i j ((action p h i).asModuleEquiv x) := rfl

abbrev trivial (G : Type u) [Group G] (M : AddCommGrpCat.{u}) :=
  ModuleCat.of (A G) (Representation.trivial ℤ G M).asModule
abbrev RingHomAt (M : AddCommGrpCat.{u}) (n : ℕ) := term p h n ⟶ trivial G M

-- The two conversions use the group-ring/intertwiner equivalence, including for infinite G.
variable {M : AddCommGrpCat.{u}} {n : ℕ}

abbrev intertwiner (F : RingHomAt p h M n) := (IntertwiningMap.equivLinearMapAsModule
  (action p h n) (Representation.trivial ℤ G M)).symm F.hom

abbrev underlying (F : RingHomAt p h M n) : (K E).X n ⟶ M :=
  AddCommGrpCat.ofHom (intertwiner p h F).toLinearMap.toAddMonoidHom

lemma underlying_invariant (F : RingHomAt p h M n) (g : G) :
    (moveChain p h g).f n ≫ underlying p h F = underlying p h F := by
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
  exact LinearMap.congr_fun ((intertwiner p h F).isIntertwining' g) x

lemma underlying_injective : Function.Injective (underlying p h (M := M) (n := n)) := by
  intro a b e; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  exact ConcreteCategory.congr_hom e ((action p h n).asModuleEquiv x)

def fromInvariant (φ : (K E).X n ⟶ M) (fix : ∀ g : G, (moveChain p h g).f n ≫ φ = φ) :
    RingHomAt p h M n := ModuleCat.ofHom (IntertwiningMap.equivLinearMapAsModule _ _
      ({ toLinearMap := φ.hom.toIntLinearMap
         isIntertwining' := fun g => LinearMap.ext fun x => ConcreteCategory.congr_hom (fix g) x } :
        (action p h n).IntertwiningMap (Representation.trivial ℤ G M)))

lemma underlying_fromInvariant (φ : (K E).X n ⟶ M) (fix) :
    underlying p h (fromInvariant p h φ fix) = φ := rfl

variable (M) in
/-- **Deck-equivariant integral singular cochains with trivial target.** Equip an abelian
group $M$ with trivial $G$-action. A cochain in degree $n$ is a $\mathbb Z[G]$-linear map
from integral singular $n$-chains upstairs to $M$. Its coboundary is precomposition with
the next boundary. No finite support is required of a cochain.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.H, printed pp. 328–329, for equivariant Hom and Example 3H.1
for a universal cover. The quotient-cover formulation is derived here. -/
def equivariant : CochainComplex AddCommGrpCat.{u} ℕ :=
  ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (.up ℕ)).obj
    ((linearHomCochainComplexFunctor ℤ (ModuleCat (A G)) (trivial G M)).obj (op (upstairs p h)))

lemma equivariant_d (i j : ℕ) (F : (equivariant p h M).X i) :
    underlying p h ((equivariant p h M).d i j F) = (K E).d j i ≫ underlying p h F := by
  apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x; rfl

end DeckCochains
