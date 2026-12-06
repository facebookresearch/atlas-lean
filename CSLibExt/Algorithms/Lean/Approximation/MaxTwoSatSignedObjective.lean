/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxTwoSatRelaxation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# The signed MAX-2SAT objective

On a signed rank-one matrix, a literal's polarity times its reference entry is `1` if
it is true and `-1` otherwise. The pair term for two distinct literals uses the product of
these truth signs, since the reference sign squares to `1`.

See Goemans and Williamson, *J. ACM* 42(6) (1995), §7.2.1, pp. 1133–1134.
-/

namespace Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson.Instance

open Finset

variable {n : ℕ} {ι : Type*} [Fintype ι]

private lemma signedLiteral (y : Option (Fin n) → ℝ) (a : Fin n → Bool)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (ha : ∀ i, a i = true ↔ y (some i) = y none)
    (l : Lit n) :
    polarity l.2 * (y none * y (some l.1)) = if a l.1 = l.2 then 1 else -1 := by
  have href : y none * y (some l.1) = polarity (a l.1) := by
    have h := ha l.1
    rcases hy none with h₀ | h₀ <;> rcases hy (some l.1) with hi | hi <;>
      cases hb : a l.1 <;> norm_num [h₀, hi, hb] at h <;> norm_num [h₀, hi, hb, polarity]
  rw [href]
  cases a l.1 <;> cases l.2 <;> norm_num [polarity]

private lemma clauseScore_sign_eq_indicator (y : Option (Fin n) → ℝ) (a : Fin n → Bool)
    (hy : ∀ i, y i = 1 ∨ y i = -1) (ha : ∀ i, a i = true ↔ y (some i) = y none)
    {C : Finset (Lit n)} (hC : C.card ≤ 2) :
    clauseScore (fun i j ↦ y i * y j) C = if MaxSAT.clauseSat a C then 1 else 0 := by
  rcases (show C.card = 0 ∨ C.card = 1 ∨ C.card = 2 by omega) with h | h | h
  · obtain rfl := card_eq_zero.mp h
    simp [clauseScore, MaxSAT.clauseSat]
  · obtain ⟨l, rfl⟩ := card_eq_one.mp h
    simp only [clauseScore, ite_eq_left h, sum_singleton, MaxSAT.clauseSat,
      mem_singleton, exists_eq_left, signedLiteral y a hy ha]
    split <;> norm_num
  · obtain ⟨l, k, hlk, rfl⟩ := card_eq_two.mp h
    have hcard : ({l, k} : Finset (Lit n)).card ≠ 1 := by omega
    have hmem : l ∉ ({k} : Finset (Lit n)) := by simpa only [mem_singleton] using hlk
    have hsq : y none * y none = 1 := by
      rcases hy none with h₀ | h₀ <;> norm_num [h₀]
    have hpair (u v : Lit n) :
        polarity u.2 * polarity v.2 * (y (some u.1) * y (some v.1)) =
          (polarity u.2 * (y none * y (some u.1))) *
          (polarity v.2 * (y none * y (some v.1))) := by
      calc
        _ = (y none * y none) *
              (polarity u.2 * polarity v.2 * (y (some u.1) * y (some v.1))) := by
          rw [hsq, one_mul]
        _ = _ := by ring
    have hsat : MaxSAT.clauseSat a {l, k} ↔ a l.1 = l.2 ∨ a k.1 = k.2 := by
      simp [MaxSAT.clauseSat, or_and_right, exists_or]
    simp only [clauseScore, ite_eq_right hcard, sum_insert hmem, sum_singleton,
      ite_eq_right hlk, ite_eq_right hlk.symm, hpair, signedLiteral y a hy ha, hsat]
    by_cases hl : a l.1 = l.2 <;> by_cases hk : a k.1 = k.2 <;> norm_num [hl, hk]

/-- At signed rank-one matrices, the quadratic objective is the satisfied clause weight.
The Boolean assignment reads a variable as true exactly when its sign equals the reference. -/
public theorem sdpObjective_sign_eq_satisfiedWeight (F : Instance n ι)
    (y : Option (Fin n) → ℝ) (a : Fin n → Bool) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (ha : ∀ i, a i = true ↔ y (some i) = y none) :
    F.sdpObjective (fun i j => y i * y j) = F.satisfiedWeight a := by
  unfold sdpObjective satisfiedWeight
  apply sum_congr rfl
  intro i _
  rw [clauseScore_sign_eq_indicator y a hy ha (F.card_le_two i)]
  split <;> simp

private theorem continuous_vectorObjective (F : Instance n ι) :
    Continuous F.vectorObjective := by
  unfold vectorObjective sdpObjective
  refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
  unfold clauseScore
  split_ifs
  · refine continuous_finsetSum _ fun l _ => ?_
    have hinner : Continuous fun v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) =>
        inner ℝ (v none) (v (some l.1)) :=
      (continuous_apply none).inner (continuous_apply (some l.1))
    simpa [Matrix.gram_apply] using (continuous_const.add (continuous_const.mul hinner)).div_const 2
  · refine (continuous_finsetSum _ fun l _ => ?_).add
      (continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ => ?_)
    · have hinner : Continuous fun v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) =>
          inner ℝ (v none) (v (some l.1)) :=
        (continuous_apply none).inner (continuous_apply (some l.1))
      simpa [Matrix.gram_apply] using
        (continuous_const.add (continuous_const.mul hinner)).div_const 4
    · split_ifs
      · exact continuous_const
      · have hinner : Continuous fun v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) =>
            inner ℝ (v (some l.1)) (v (some k.1)) :=
          (continuous_apply (some l.1)).inner (continuous_apply (some k.1))
        simpa [Matrix.gram_apply] using
          (continuous_const.sub (continuous_const.mul hinner)).div_const 8

/-- The relaxation attains its optimal value over unit families in dimension `n + 1`, and
this value upper-bounds the total satisfied weight of every Boolean assignment. -/
public theorem relaxationValue_isGreatest_and_upper_bound (F : Instance n ι) :
    IsGreatest F.relaxationValues F.relaxationValue ∧
      ∀ a : Fin n → Bool, F.satisfiedWeight a ≤ F.relaxationValue := by
  let S : Set (Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) :=
    Set.univ.pi fun _ => Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have hS_mem : ∀ v, v ∈ S ↔ ∀ i, ‖v i‖ = 1 := by
    intro v
    simp [S]
  have hvals : F.relaxationValues = F.vectorObjective '' S := by
    ext z
    simp [relaxationValues, hS_mem]
  have hS_compact : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have he0_norm : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0
  have hS_nonempty : S.Nonempty :=
    ⟨fun _ => EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), (hS_mem _).mpr fun _ => he0_norm⟩
  obtain ⟨v₀, hv₀S, hv₀max⟩ :=
    hS_compact.exists_isMaxOn hS_nonempty (continuous_vectorObjective F).continuousOn
  have hgr_v₀ : IsGreatest F.relaxationValues (F.vectorObjective v₀) := by
    rw [hvals]
    refine ⟨⟨v₀, hv₀S, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hv₀max hv
  have hval_eq : F.relaxationValue = F.vectorObjective v₀ := hgr_v₀.csSup_eq
  have hgr : IsGreatest F.relaxationValues F.relaxationValue := hval_eq ▸ hgr_v₀
  refine ⟨hgr, fun a => ?_⟩
  let y : Option (Fin n) → ℝ := fun o => match o with
    | none => 1
    | some i => if a i then 1 else -1
  have hy : ∀ i, y i = 1 ∨ y i = -1 := by
    intro o
    cases o with
    | none => exact Or.inl rfl
    | some i => cases h : a i <;> simp [y, h]
  have ha : ∀ i, a i = true ↔ y (some i) = y none := by
    intro i
    cases h : a i
    · simp [y, h]
      norm_num
    · simp [y, h]
  let v : Option (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun o => y o • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
  have hv_unit : ∀ o, ‖v o‖ = 1 := by
    intro o
    rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
    rcases hy o with h | h <;> rw [h] <;> norm_num
  have hv_gram : Matrix.gram ℝ v = fun i j => y i * y j := by
    ext i j
    simp only [Matrix.gram_apply, v, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he0_norm]
    ring
  have hmem : F.satisfiedWeight a ∈ F.relaxationValues := by
    refine ⟨v, hv_unit, ?_⟩
    rw [vectorObjective, hv_gram, F.sdpObjective_sign_eq_satisfiedWeight y a hy ha]
  exact hgr.2 hmem

end Cslib.Algorithms.SAT.MaxSAT.GoemansWilliamson.Instance
