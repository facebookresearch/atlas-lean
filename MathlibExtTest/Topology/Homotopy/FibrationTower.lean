/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.FibrationTower
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Tests on towers of circle coverings -/

open HomotopyGroup HomotopyGroup.FibrationTower CategoryTheory ContinuousMap Topology Set Filter
open scoped unitInterval MonoidalCategory Topology.Homotopy

noncomputable section
namespace MathlibExtTest.FibrationTower
private instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
private abbrev S := AddCircle (2 : ℝ)
private def triple : C(S, S) := ⟨fun z ↦ 3 • z, by fun_prop⟩
private theorem triple_fib (W : TopCat.{0}) :
    HasLiftingProperty (TopCat.ι₀ (X := W)) (TopCat.ofHom triple) := by
  have cov : IsCoveringMap triple :=
    (AddCircle.isAddQuotientCoveringMap_nsmul (2 : ℝ) (n := 3) (by norm_num)).isCoveringMap
  constructor; intro a b sq
  let H : C(I × W, S) := b.hom.comp ⟨fun z ↦ (z.2, TopCat.I.homeomorph.symm z.1),
    continuous_snd.prodMk (TopCat.I.homeomorph.symm.continuous.comp continuous_fst)⟩
  have h₀ (w : W) : H (0, w) = triple (a w) := (ConcreteCategory.congr_hom sq.w w).symm
  let L := cov.liftHomotopy H a.hom h₀
  let l : W ⊗ TopCat.I ⟶ TopCat.of S := TopCat.ofHom (L.comp
    ⟨fun z ↦ (TopCat.I.homeomorph z.2, z.1),
    (TopCat.I.homeomorph.continuous.comp continuous_snd).prodMk continuous_fst⟩)
  exact CommSq.HasLift.mk' ⟨l, ConcreteCategory.hom_ext _ _ (cov.liftHomotopy_zero H a.hom h₀),
    ConcreteCategory.hom_ext _ _ fun z ↦ congrFun (cov.liftHomotopy_lifts H a.hom h₀)
      (TopCat.I.homeomorph z.2, z.1)⟩

private abbrev tower (_ : ℕ) := triple
private def zeroPt : Limit (X := fun _ ↦ S) tower := ⟨fun _ ↦ 0, fun _ ↦ nsmul_zero _⟩
private def halfPt : Limit (X := fun _ ↦ S) tower := ⟨fun _ ↦ ((1 : ℝ) : S), fun _ ↦ by
  change (3 : ℕ) • ((1 : ℝ) : S) = _
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat, mul_one,
    show (3 : ℝ) = 2 + 1 by norm_num, AddCircle.coe_add, AddCircle.coe_period, zero_add]⟩

-- In the tripling tower the zero point and the constant half-turn are joined at every
-- stage but not in the inverse limit: their compatible real lifts would converge to zero.
private theorem not_joined : ¬ Joined zeroPt halfPt := by
  rintro ⟨γ⟩
  let c (n : ℕ) := (coord (X := fun _ ↦ S) tower n).comp γ.toContinuousMap
  let cov := AddCircle.isCoveringMap_coe (2 : ℝ)
  have h₀ (n : ℕ) : c n 0 = ((0 : ℝ) : S) := by
    change (γ 0).val n = _; rw [γ.source]; rfl
  let a (n : ℕ) := cov.liftPath (c n) 0 (h₀ n)
  have lifts (n : ℕ) (t : I) : (a n t : S) = c n t := congrFun (cov.liftPath_lifts ..) t
  have step (n : ℕ) : (fun t ↦ (3 : ℕ) • a (n + 1) t) = a n := by
    apply (cov.eq_liftPath_iff _).mpr; refine ⟨by fun_prop, funext fun t ↦ ?_, ?_⟩
    · change (((3 : ℕ) • a (n + 1) t : ℝ) : S) = c n t
      rw [AddCircle.coe_nsmul, lifts]; exact (γ t).2 n
    · change (3 : ℕ) • cov.liftPath _ _ _ 0 = 0; rw [cov.liftPath_zero, nsmul_zero]
  have ends (n : ℕ) : a n 1 = (1 / 3 : ℝ)^n * a 0 1 := by
    induction n with
    | zero => simp
    | succ n ih => have eq := congrFun (step n) 1
                   change (3 : ℕ) • a (n + 1) 1 = a n 1 at eq
                   rw [nsmul_eq_mul, ih] at eq; rw [pow_succ]; push_cast at eq; linarith only [eq]
  have lim : Tendsto (fun n ↦ a n 1) atTop (𝓝 0) := by
    rw [show (fun n ↦ a n 1) = (fun n ↦ (1 / 3:ℝ)^n * a 0 1) from funext ends]
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)).mul_const (a 0 1)
  have lim' := (AddCircle.continuous_mk' (2 : ℝ)).continuousAt.tendsto.comp lim
  have eq (n : ℕ) : (a n 1 : S) = ((1 : ℝ) : S) := (lifts n 1).trans
    (congrArg (coord (X := fun _ ↦ S) tower n) γ.target)
  have lim'' : Tendsto (fun n : ℕ ↦ (a n 1 : S)) atTop (𝓝 ((1 : ℝ) : S)) := by
    simpa only [eq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ((1 : ℝ) : S)) atTop _)
  have hh : ((0 : ℝ) : S) = ((1 : ℝ) : S) := tendsto_nhds_unique lim' lim''
  exact zero_ne_one ((AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
    (by constructor <;> norm_num)
    (by constructor <;> norm_num)).mp hh)

example : (∀ n, Joined (zeroPt.val n) (halfPt.val n)) ∧ ¬ ∃ N, ∀ n ≥ N,
    Function.Surjective (mapOfEqMonoidHom (N := Fin 1) (tower n) (zeroPt.2 n)) := by
  have hj (n : ℕ) :=
    @PathConnectedSpace.joined S _ (AddCircle.pathConnectedSpace _) (zeroPt.val n) (halfPt.val n)
  exact ⟨hj, fun h ↦ not_joined
    ((joined_iff (X := fun _ ↦ S) tower (fun _ ↦ triple_fib) zeroPt halfPt h).2 hj)⟩

-- A tower with a nonidentity first covering and an identity tail. The comparison is
-- bijective in every positive degree using a cutoff of one; no condition on the first map.
private def tailId : ℕ → C(S, S) | 0 => triple | _ + 1 => .id _
private def origin : Limit (X := fun _ ↦ S) tailId :=
  ⟨fun _ ↦ 0, fun n ↦ by cases n <;> simp [tailId, triple]⟩
private theorem tail_fib (n : ℕ) (W : TopCat.{0}) :
    HasLiftingProperty (TopCat.ι₀ (X := W)) (TopCat.ofHom (tailId n)) := by
  cases n with
  | zero => exact triple_fib W
  | succ n => change HasLiftingProperty _ (𝟙 (TopCat.of S)); infer_instance

example (k : ℕ) : Function.Bijective (comparisonHom (X := fun _ ↦ S) tailId origin k) := by
  apply comparisonHom_bijective
  · exact tail_fib
  · refine ⟨1, ?_⟩; rintro (_ | n) hn
    · omega
    · change Function.Surjective (mapOfEq (N := Fin (k + 2)) (.id S) (x := (0 : S)) rfl)
      rw [mapOfEq_id]; exact Function.surjective_id

-- The comparison recovers actual coordinates, not just abstract isomorphism types:
-- wind once in every tail circle and three times in the first circle.
example : ∃ a : π_ 1 (Limit (X := fun _ ↦ S) tailId) origin,
    AddCircle.windingNumber (pi1MulEquivFundamentalGroup
      ((comparisonHom (X := fun _ ↦ S) tailId origin 0 a).val 0)) = 3 ∧
    ∀ n, AddCircle.windingNumber (pi1MulEquivFundamentalGroup
      ((comparisonHom (X := fun _ ↦ S) tailId origin 0 a).val (n + 1))) = 1 := by
  let v := (genLoopEquivOfUnique (Fin 1)).symm (AddCircle.zsmulLoop 2 0 1)
  let g : π_ 1 S 0 := ⟦v⟧
  let b : Classes (X := fun _ ↦ S) tailId origin 1 :=
    ⟨(fun | 0 => mapOfEq triple (x := (0 : S)) (by simp [triple, origin]) g | _ + 1 => g), by
      rintro (_ | n)
      · rfl
      · change mapOfEq (N := Fin 1) (.id S) (x := (0 : S)) rfl g = g; rw [mapOfEq_id]; rfl⟩
  obtain ⟨a, ha⟩ := comparison_surjective (X := fun _ ↦ S) tailId origin tail_fib 1 b
  have eq n : (comparisonHom (X := fun _ ↦ S) tailId origin 0 a).val n = b.val n :=
    congrArg (fun c : Classes (X := fun _ ↦ S) tailId origin 1 ↦ c.val n) ha
  refine ⟨a, ?_, fun n ↦ ?_⟩
  · rw [eq]
    have tr : genLoopEquivOfUnique (Fin 1) (GenLoop.mapOfEq triple (by simp [triple]) v) =
        AddCircle.zsmulLoop 2 0 3 := by
      ext t; change (3 : ℕ) • ((AddCircle.zsmulLoop 2 0 1) t) = _
      change (3 : ℕ) • (((1 : ℤ) • ((t : ℝ) * 2) + 0 : ℝ) : S) =
        (((3 : ℤ) • ((t : ℝ) * 2) + 0 : ℝ) : S)
      rw [← AddCircle.coe_nsmul]; congr 1; simp [nsmul_eq_mul, zsmul_eq_mul]
    exact (congrArg (fun l ↦ AddCircle.windingNumber (FundamentalGroup.fromPath (.mk l))) tr).trans
      (AddCircle.windingNumber_zsmulLoop (p := 2) 0 3)
  · rw [eq]; exact AddCircle.windingNumber_zsmulLoop (p := 2) 0 1

end MathlibExtTest.FibrationTower
