/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Hurewicz
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-! # Tests for `MathlibExt.Topology.Hurewicz` -/

namespace MathlibExtTest.Topology.Hurewicz

open CategoryTheory AlgebraicTopology MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz

-- `IntegralHomology n X` unfolds to Mathlib's singular homology with integer coefficients.
example (n : ℕ) (X : Type) [TopologicalSpace X] :
    IntegralHomology n X =
      ((singularHomologyFunctor AddCommGrpCat.{0} n).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of X) :=
  rfl

-- The theorem at an arbitrary base point of a path-connected space.
example (X : Type) [TopologicalSpace X] [PathConnectedSpace X] (x : X) :
    Nonempty (Additive (Group.Abelianization (FundamentalGroup X x)) ≃+
      (IntegralHomology 1 X : Type)) :=
  hurewicz_h1_abelianization X x

/-- A simply connected space has trivial first integral homology: its fundamental group is
trivial, hence so is the abelianization, which the theorem identifies with `H₁`. -/
private theorem subsingleton_integralHomology_one (X : Type) [TopologicalSpace X]
    [SimplyConnectedSpace X] : Subsingleton (IntegralHomology 1 X : Type) := by
  obtain ⟨x⟩ := (inferInstance : PathConnectedSpace X).nonempty
  obtain ⟨e⟩ := hurewicz_h1_abelianization X x
  have : Subsingleton (Group.Abelianization (FundamentalGroup X x)) :=
    (Group.Abelianization.surjective_of (G := FundamentalGroup X x)).subsingleton
  have : Subsingleton (Additive (Group.Abelianization (FundamentalGroup X x))) := this
  exact e.toEquiv.symm.subsingleton

-- The real line is contractible, so its first integral homology vanishes.
example : Subsingleton (IntegralHomology 1 ℝ : Type) :=
  subsingleton_integralHomology_one ℝ

-- The same statement as a zero object of `AddCommGrpCat`.
example : Limits.IsZero (IntegralHomology 1 ℝ) := by
  have := subsingleton_integralHomology_one ℝ
  exact AddCommGrpCat.isZero_of_subsingleton _

-- The unit circle is path-connected, so its first integral homology is the abelianized
-- fundamental group at the base point `1`.
example : Nonempty (Additive (Group.Abelianization (FundamentalGroup Circle 1)) ≃+
    (IntegralHomology 1 Circle : Type)) :=
  hurewicz_h1_abelianization Circle 1

-- The winding-number functional on H₁ sends the actual loop winding n times to n, not −n.
example (p : ℝ) [Fact (0 < p)] (x : ℝ) :
    let K := ((singularChainComplexFunctor AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of (AddCircle p))
    ∃ l : (IntegralHomology 1 (AddCircle p) : Type) →+ ℤ, ∀ n : ℤ,
      l (K.homologyπ 1 (loopCycle (AddCircle.zsmulLoop p x n))) = n := by
  intro K
  let χ := (AddCircle.windingNumberIso (x : AddCircle p)).toMonoidHom
  obtain ⟨l, hl, _⟩ := loopHurewicz_existsUnique_lift (x : AddCircle p) χ
  refine ⟨l, fun n => ?_⟩
  exact (congrArg l (loopHurewicz_fromPath (AddCircle.zsmulLoop p x n)).symm).trans
    ((hl _).trans (AddCircle.windingNumber_zsmulLoop (p := p) x n))

-- On a circle the kernel is trivial: distinct winding numbers cannot give the same H₁ class.
example (p : ℝ) [Fact (0 < p)] (x : AddCircle p) : Function.Bijective (loopHurewicz x) := by
  let w := AddCircle.windingNumberIso x
  have : IsMulCommutative (FundamentalGroup (AddCircle p) x) := isMulCommutative_iff.mpr
    (fun a b => w.injective (by rw [map_mul, map_mul, mul_comm]))
  obtain ⟨hs, hk⟩ := loopHurewicz_surjective_ker x
  exact ⟨(MonoidHom.ker_eq_bot_iff _).mp (hk.trans (commutator_eq_bot _)), hs⟩

-- Naturality detects a nonzero loop in one of the two disjoint copies of a circle.
example (p : ℝ) [Fact (0 < p)] (x : AddCircle p) :
    let f : C(AddCircle p, Bool × AddCircle p) := ⟨fun t => (false, t), by fun_prop⟩
    let g := (AddCircle.windingNumberIso x).symm (Multiplicative.ofAdd (1 : ℤ))
    (loopHurewicz (f x) (FundamentalGroup.map f x g)).toAdd ≠ 0 := by
  intro f g hz
  let pr : C(Bool × AddCircle p, AddCircle p) := ContinuousMap.snd
  have nat := loopHurewicz_naturality pr (f x) (FundamentalGroup.map f x g)
  have hg : FundamentalGroup.map pr (f x) (FundamentalGroup.map f x g) = g := by
    obtain ⟨q⟩ := g
    induction q using Path.Homotopic.Quotient.ind with | mk γ => rfl
  rw [hg] at nat
  rw [hz, map_zero] at nat
  obtain ⟨l, hl, _⟩ := loopHurewicz_existsUnique_lift x (AddCircle.windingNumberIso x).toMonoidHom
  have hw := (AddCircle.windingNumberIso x).apply_symm_apply (Multiplicative.ofAdd (1 : ℤ))
  have bad : (0 : ℤ) = 1 := (l.map_zero.symm.trans (congrArg l nat)).trans
    ((hl g).trans (congrArg Multiplicative.toAdd hw))
  omega

-- Commutator products are killed even without a path-connectedness assumption.
example {X : Type} [TopologicalSpace X] (x : X) (a b c : FundamentalGroup X x) :
    (loopHurewicz x (a * b * a⁻¹ * b⁻¹ * c)).toAdd = (loopHurewicz x c).toAdd := by
  apply congrArg Multiplicative.toAdd
  simp only [map_mul, map_inv]
  rw [mul_right_comm ((loopHurewicz x) a) ((loopHurewicz x) b) _, mul_inv_cancel, one_mul,
    mul_inv_cancel, one_mul]

end MathlibExtTest.Topology.Hurewicz
