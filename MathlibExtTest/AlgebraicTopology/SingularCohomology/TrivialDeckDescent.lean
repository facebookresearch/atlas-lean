/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularCohomology.DeckDescent.Pullback
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy

/-!
# Clients of the trivial-target deck comparison
-/

noncomputable section
open CategoryTheory Limits HomologicalComplex AlgebraicTopology Opposite DeckCochains
open scoped Simplicial
namespace DeckDescentTests

variable {E X : TopCat.{0}} (p : E ⟶ X) {G : Type} [Group G] [MulAction G E]
variable (h : IsQuotientCoveringMap p G) (M : AddCommGrpCat.{0}) (n : ℕ)

example (s : singular X n) : ∃ t : singular E n, project p t = s := project_surjective p h n s

example (g k : G) (t : singular E n) (eq : shift p h g t = shift p h k t) : g = k := by
  have un := (same_projection p h t (shift p h k t)).mp (project_shift p h k t).symm
  exact un.unique eq rfl

example (F : RingHomAt p h M n) (t : singular E n) (g : G) :
    gen (shift p h g t) ≫ underlying p h F = gen t ≫ underlying p h F := by
  rw [← degreeEquiv_read, ← degreeEquiv_read, project_shift]

example (F : RingHomAt p h M n) (c : (K E).X n) :
    (degreeEquiv p h M n).symm F ((projectChain p).f n c) = underlying p h F c := by
  have e := congrArg (underlying p h) ((degreeEquiv p h M n).apply_symm_apply F)
  rw [degreeEquiv_apply, liftCochain_read] at e; exact ConcreteCategory.congr_hom e c

example (φ : (ordinary M X).X n) : underlying p h ((comparison p h M).hom.f n φ) =
    ((singularCochainComplexFunctor M).map p.op).f n φ := comparison_read ..

example (φ : (K E).X n ⟶ M) : φ ∈ (((singularCochainComplexFunctor M).map p.op).f n).hom.range ↔
    ∀ g, (moveChain p h g).f n ≫ φ = φ := (pullback_range p h M n).2 _

example (N : AddCommGrpCat) (b : M ⟶ N) (F : RingHomAt p h M n) :
    ∃ F' : RingHomAt p h N n, underlying p h F' = underlying p h F ≫ b ∧
      (degreeEquiv p h N n).symm F' = (degreeEquiv p h M n).symm F ≫ b :=
  ⟨_, underlying_fromInvariant .., coefficient_naturality p h b F⟩

example (z : (ordinary M X).cycles n) : (cohomologyIso p h M n).hom ((ordinary M X).homologyπ n z) =
    (equivariant p h M).homologyπ n (cyclesMap (comparison p h M).hom n z) := cohomologyIso_class ..

example : (cohomologyIso p h M n).hom ≫ homologyMap (forgetAction p h M) n =
    (singularCohomologyFunctor M n).map p.op := forget_factor ..

-- An actual infinite-sheeted cover with a torsion coefficient group.
private abbrev L := TopCat.of ℝ
private abbrev C := TopCat.of UnitAddCircle
private abbrev cover : L ⟶ C := TopCat.ofHom ⟨(↑), continuous_coinduced_rng⟩
private abbrev group := Multiplicative (AddSubgroup.zmultiples (1 : ℝ))
private lemma quotient : IsQuotientCoveringMap cover group :=
  (AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative
private abbrev modTwo := AddCommGrpCat.of (ZMod 2)

example : Nonempty ((singularCohomologyFunctor modTwo 3).obj (op C) ≅
    (equivariant cover quotient modTwo).homology 3) := ⟨cohomologyIso cover quotient modTwo 3⟩

private lemma fullDeck : IsQuotientCoveringMap cover (deck cover) :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).isQuotientCoveringMap_deck_of_simplyConnectedSpace
    QuotientAddGroup.mk_surjective

example (i : ℕ) : Nonempty ((singularCohomologyFunctor modTwo i).obj (op C) ≅
    (equivariant cover fullDeck modTwo).homology i) :=
  ⟨universal cover (AddCircle.isCoveringMap_coe (1 : ℝ)) QuotientAddGroup.mk_surjective modTwo i⟩

-- A cochain upstairs distinguishing 0 and 1 cannot descend, even though both project to zero.
private abbrev point (x : ℝ) : singular L 0 := TopCat.toSSetObj₀Equiv.symm x
private abbrev bit : singularIntegralCoefficients.{0} ⟶ modTwo :=
  AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun z : ULift ℤ => (z.down : ZMod 2))
    (fun a b => Int.cast_add a.down b.down))

private def spike : (K L).X 0 ⟶ modTwo := by
  classical
  exact Sigma.desc fun t : singular L 0 => if TopCat.toSSetObj₀Equiv t = (0 : ℝ) then bit else 0

private lemma spike_read (x : ℝ) : gen (point x) ≫ spike = if x = 0 then bit else 0 := by
  classical
  have eq : gen (point x) ≫ spike = if TopCat.toSSetObj₀Equiv (point x) = (0 : ℝ) then bit else 0 :=
    Sigma.ι_comp_desc ..
  simpa only [point, Equiv.apply_symm_apply] using eq

example : spike ∉ (((singularCochainComplexFunctor modTwo).map cover.op).f 0).hom.range := by
  rintro ⟨a, ha⟩; change (K C).X 0 ⟶ modTwo at a
  have eq : project cover (point 1) = project cover (point 0) := by
    apply TopCat.toSSetObj₀Equiv.injective
    change ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  have raw : (projectChain cover).f 0 ≫ a = spike := ha
  have on (x : ℝ) : gen (project cover (point x)) ≫ a = gen (point x) ≫ spike := by
    rw [← raw, ← Category.assoc, gen_map]
  have e := (on 1).symm.trans ((congrArg (fun t => gen t ≫ a) eq).trans (on 0))
  rw [spike_read, spike_read, ite_eq_right_iff.mpr (by simp), ite_eq_left_iff.mpr (by simp)] at e
  exact (by decide : (0 : ZMod 2) ≠ 1) (ConcreteCategory.congr_hom e (ULift.up (1 : ℤ)))

end DeckDescentTests
