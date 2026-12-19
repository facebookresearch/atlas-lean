/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.StableFrameStages
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic

/-! # Shifting an ordered frame away from the coordinate axes -/
noncomputable section
open InnerProductSpace Set Function Topology ContinuousMap unitInterval
open MathlibExt.Analysis.InnerProductSpace.LpShiftOperator
open scoped lp

namespace StableStiefel
local notation "H" => ℓ²(ℕ, ℝ)

private def shift1 : H →ₗᵢ[ℝ] H := ⟨shiftCLM.toLinearMap, norm_shiftCLM_apply⟩

public def shift : ℕ → H →ₗᵢ[ℝ] H
  | 0 => LinearIsometry.id
  | n + 1 => shift1.comp (shift n)

public theorem shift_coord (k : ℕ) (x : H) (j : ℕ) : shift k x j = if j < k then 0 else x
    (j - k) := by
  induction k generalizing j with
  | zero => simp [shift]
  | succ k ih =>
    cases j with
    | zero => simp [shift, shift1, shiftCLM_apply]
    | succ j => simpa [shift, shift1, shiftCLM_apply] using ih j

private def std (k : ℕ) (i : Fin k) : H := lp.single 2 i.val 1

private lemma std_ortho (k : ℕ) : Orthonormal ℝ (std k) := by
  have h := ((bounded_iff _).mp (standardStage k).property).1
  have eq : (standardStage k).val = std k := funext (standardStage_apply k)
  rwa [eq] at h

private def blend (k : ℕ) (t : I) : H →ₗ[ℝ] H :=
  (1 - (t : ℝ)) • LinearMap.id + (t : ℝ) • (shift k).toLinearMap

private lemma blend_inj (k : ℕ) (t : I) : Injective (blend k t) := by
  apply LinearMap.ker_eq_bot.mp; rw [LinearMap.ker_eq_bot']; intro x eq
  have h (j : ℕ) : (1 - (t : ℝ)) * x j + (t : ℝ) * (shift k x j) = 0 :=
    congrArg (fun z : H ↦ z j) eq
  by_cases zero : k = 0
  · subst k; apply lp.ext; funext j; have hj := h j; rw [shift_coord] at hj
    simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero] at hj; change x j = 0; linarith
  -- At intermediate times the first nonzero coordinate cannot be cancelled by its shift.
  by_cases one : t = 1
  · subst t; change (1 - (1 : ℝ)) • x + (1 : ℝ) • shift k x = 0 at eq
    simpa using (shift k).injective (show shift k x = shift k 0 by simpa using eq)
  have nz : 1 - (t : ℝ) ≠ 0 := sub_ne_zero.mpr (fun e ↦ one (Subtype.ext e.symm))
  apply lp.ext; funext j; change x j = 0
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have z : shift k x j = 0 := by
      rw [shift_coord]; split_ifs with lt
      · rfl
      · exact ih _ (by omega)
    exact (mul_eq_zero.mp (by simpa only [z, mul_zero, add_zero] using h j)).resolve_left nz

private def first {k : ℕ} (v : Fin k → H) (t : I) := blend k t ∘ v

private def second {k : ℕ} (v : Fin k → H) (t : I) (i : Fin k) : H :=
  (1 - (t : ℝ)) • shift k (v i) + (t : ℝ) • std k i

private lemma second_ind {k : ℕ} (v : Fin k → H) (h : Orthonormal ℝ v)
    (t : I) : LinearIndependent ℝ (second v t) := by
  by_cases zero : t = 0
  · subst t; have e : second v 0 = shift k ∘ v := by funext i; simp [second]
    rw [e]; exact (h.comp_linearIsometry (shift k)).linearIndependent
  -- Reading the first k coordinates recovers the coefficients as soon as t is positive.
  apply Fintype.linearIndependent_iff.mpr; intro c eq i
  have hi := congrArg (fun z : H ↦ z i.val) eq
  have zz (j : Fin k) : shift k (v j) i.val = 0 := by rw [shift_coord, ite_eq_left i.isLt]
  simp only [lp.coeFn_sum, Finset.sum_apply, second, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, zz, mul_zero, zero_add, std, lp.single_apply, Pi.single_apply,
    lp.coeFn_zero, Pi.zero_apply] at hi
  simpa [← Fin.ext_iff, (show (t : ℝ) ≠ 0 from fun e ↦ zero (Subtype.ext e))] using hi

private def cut (q : ℕ) : Submodule ℝ H where
  carrier := {x | ∀ j, q ≤ j → x j = 0}
  zero_mem' := by simp
  add_mem' := fun h g j hj ↦ by change _ + _ = (0 : ℝ); rw [h j hj, g j hj, add_zero]
  smul_mem' := fun r _ h j hj ↦ by change r * _ = 0; rw [h j hj, mul_zero]

private lemma norm_cut {k q : ℕ} (v : Fin k → H) (h : ∀ i, v i ∈ cut q) (i : Fin k) :
    gramSchmidtNormed ℝ v i ∈ cut q := by
  apply Submodule.smul_mem; apply (Submodule.span_le.mpr ?_) (gramSchmidt_mem_span ℝ v (le_refl i))
  rintro _ ⟨j, _, rfl⟩; exact h j

private lemma moved_cut {k q : ℕ} (v : bounded k q) (i : Fin k) : shift k (v.val i) ∈ cut
    (q + k) := by
  intro j hj; rw [shift_coord, ite_eq_right (by omega)]; exact (bounded_iff _).mp v.2 |>.2 i _
    (by omega)

private lemma cut_first {k q : ℕ} (v : bounded k q) (t : I) (i) : first v.val t i ∈ cut
    (q + k) := by
  exact (cut _).add_mem ((cut _).smul_mem _ (show v.val i ∈ cut (q + k) from fun j hj ↦
    ((bounded_iff _).mp v.2).2 i j (by omega))) ((cut _).smul_mem _ (moved_cut v i))

private lemma cut_second {k q : ℕ} (v : bounded k q) (t : I) (i) : second v.val t i ∈ cut
    (q + k) := by
  apply (cut _).add_mem ((cut _).smul_mem _ (moved_cut v i)); apply (cut _).smul_mem
  intro j hj; simp [std, lp.single_apply, show j ≠ i.val by omega]

private def raw {k : ℕ} (side : Bool) (v : Fin k → H) (t : I) : Fin k → H :=
  if side then second v t else first v t

private lemma raw_ind {k : ℕ} (side : Bool) (v : Fin k → H) (h : Orthonormal ℝ v)
    (t : I) : LinearIndependent ℝ (raw side v t) := by
  cases side
  · exact h.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr (blend_inj k t))
  · exact second_ind v h t

private lemma craw {k q : ℕ} (side : Bool) : Continuous
    (fun z : I × bounded k q ↦ raw side z.2.val z.1) := by
  apply continuous_pi; intro i
  have cv : Continuous (fun z : I × bounded k q ↦ z.2.val i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have ct : Continuous (fun z : I × bounded k q ↦ (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  cases side
  · exact ((continuous_const.sub ct).smul cv).add (ct.smul ((shift k).continuous.comp cv))
  · exact ((continuous_const.sub ct).smul ((shift k).continuous.comp cv)).add
      (ct.smul continuous_const)

public def half {k q : ℕ} (side : Bool) : C(I × bounded k q, bounded k (q + k)) where
  toFun z := by
    refine ⟨gramSchmidtNormed ℝ (raw side z.2.val z.1), (bounded_iff _).mpr ⟨?_, ?_⟩⟩
    · exact gramSchmidtNormed_orthonormal (raw_ind _ _ ((bounded_iff _).mp z.2.2).1 _)
    · intro i; apply norm_cut; intro j; cases side
      · exact cut_first z.2 z.1 j
      · exact cut_second z.2 z.1 j
  continuous_toFun :=
    (continuous_normalize _ (craw side) (fun z ↦ raw_ind _ _
    ((bounded_iff _).mp z.2.2).1 _)).subtype_mk _
private theorem half_eq {k q : ℕ} (side : Bool) (t : I) (v : bounded k q) :
    (half side (t, v)).val = gramSchmidtNormed ℝ (raw side v.val t) := by rfl

public theorem half_formula {k q : ℕ} (side : Bool) (v : bounded k q) (s : I) :
    (half side (s, v)).val = gramSchmidtNormed ℝ (fun i ↦ if side then
      (1 - (s : ℝ)) • shift k (v.val i) + (s : ℝ) • (lp.single 2 i.val 1 : H)
      else (1 - (s : ℝ)) • v.val i + (s : ℝ) • shift k (v.val i)) := by
  cases side <;> rfl

/-- **The two finite-stage frame deformations agree under zero padding.**
Frames in different finite coordinate stages that agree as infinite coordinate families
produce the same infinite coordinate family at every time of either half of the deformation.

Source: Derived here for the stable frame construction in A. Hatcher, *Algebraic Topology*,
author's online edition, §4.2, Example 4.53, pp. 381–382
([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public theorem half_compatible {k q r : ℕ} (side : Bool) (t : I) (v : bounded k q) (w : bounded k r)
    (eq : v.val = w.val) : (half side (t, v)).val = (half side (t, w)).val := by
      rw [half_eq, half_eq, eq]

public theorem half_start {k q : ℕ} (v : bounded k q) : (half false (0, v)).val = v.val := by
  rw [half_eq]; have eq : raw false v.val 0 = v.val := by
    funext i; change (1 - (0 : ℝ)) • v.val i + (0 : ℝ) • shift k (v.val i) = v.val i; simp
  rw [eq, normalize_frame ((bounded_iff _).mp v.2).1]

public theorem half_shift {k q : ℕ} (v : bounded k q) : (half false (1, v)).val = (fun i ↦ shift k
    (v.val i)) ∧
    (half true (0, v)).val = (half false (1, v)).val := by
  have hv := ((bounded_iff _).mp v.2).1.comp_linearIsometry (shift k)
  have e : raw false v.val 1 = shift k ∘ v.val := by
    funext i; change (1 - (1 : ℝ)) • v.val i + (1 : ℝ) • shift k (v.val i) = shift k (v.val i); simp
  have e' : raw true v.val 0 = shift k ∘ v.val := by funext i; simp [raw, second]
  simp only [half_eq, e, e', normalize_frame hv]; exact ⟨rfl, trivial⟩

public theorem half_end {k q : ℕ} (v : bounded k q) : (half true (1, v)).val = (fun i : Fin k ↦
    (lp.single 2 i.val 1 : H)) := by
  change _ = std k; rw [half_eq]; have eq : raw true v.val 1 = std k := by
    funext i; simp [raw, second]
  rw [eq, normalize_frame (std_ortho k)]

end StableStiefel
end
