/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.AkraBazzi.MasterTheorem
import MathlibExt.Computability.AkraBazzi.RecurrenceFamilies

/-!
# Constant-shift and floor-plus-ceiling family checks

Every recurrence below is built by one of the two constructors from a concrete
cost whose hypotheses are proved, not assumed. `shift` is applied to constant
solutions built with `ofFloor`; `ofFloorCeilFamily` is applied to the explicit
solution `n + 1` and to a cost defined by well-founded recursion at the sharp
ceiling cutoff. The accessors read the solution, toll, weights, ratios and
children off the type of the constructed recurrence, so a swapped, repeated or
mis-weighted branch fails these checks.
-/

open Filter Asymptotics Finset Real AkraBazziRecurrence
open scoped Topology

namespace RecurrenceFamiliesTest

section Accessors

variable {α : Type*} [Fintype α] [Nonempty α] {T : ℕ → ℝ} {g : ℝ → ℝ} {a b : α → ℝ}
  {r : α → ℕ → ℕ}

private noncomputable def solution (_R : AkraBazziRecurrence T g a b r) : ℕ → ℝ := T
private noncomputable def toll (_R : AkraBazziRecurrence T g a b r) : ℝ → ℝ := g
private noncomputable def weights (_R : AkraBazziRecurrence T g a b r) : α → ℝ := a
private noncomputable def ratios (_R : AkraBazziRecurrence T g a b r) : α → ℝ := b
private def children (_R : AkraBazziRecurrence T g a b r) : α → ℕ → ℕ := r

/-- No Akra-Bazzi recurrence has the zero solution, whatever its toll, weights, ratios and
children. -/
private theorem no_zero_recurrence (hT : T = 0) (R : AkraBazziRecurrence T g a b r) : False := by
  have h0 := R.T_gt_zero' 0 R.n₀_gt_zero
  simp only [hT, Pi.zero_apply, lt_irrefl] at h0

end Accessors

/-! ## Constant shift -/

private lemma constToll_theta (w : ℝ) (hw1 : w < 1) :
    (fun _ : ℝ => 2 - 2 * w) =Θ[atTop] (fun x : ℝ => x ^ (0 : ℝ)) := by
  simpa only [rpow_zero] using
    isTheta_const_const (l := (atTop : Filter ℝ)) (by linarith : (0 : ℝ) < 2 - 2 * w).ne'
      one_ne_zero

/-- For `0 < w < 1`, the constant solution `2` of `T n = w * T ⌊n / 2⌋₊ + (2 - 2 * w)`,
built with `ofFloor` and cutoff `1`. -/
private noncomputable def constRecurrence (w : ℝ) (hw : 0 < w) (hw1 : w < 1) :
    AkraBazziRecurrence (fun _ : ℕ => (2 : ℝ)) (fun _ : ℝ => 2 - 2 * w) (fun _ : Unit => w)
      (fun _ => (2 : ℝ)⁻¹) (fun _ n => ⌊(n : ℝ) / 2⌋₊) :=
  ofFloor (c := 0) 1 hw (by norm_num) (by decide) (fun _ _ => by linarith)
    (constToll_theta w hw1) (fun _ _ => by norm_num) (fun _ _ => by ring)

private noncomputable def shiftedConst (w : ℝ) (hw : 0 < w) (hw1 : w < 1) :=
  (constRecurrence w hw hw1).shift 2 (fun _ _ => by norm_num)
    (fun _ _ => by simp only [Fintype.sum_unique]; linarith) growsPolynomially_const

/-- Weight `1/2`, solution `2`, toll `1`, shifted by `2`. -/
private noncomputable def shiftedHalf := shiftedConst (1 / 2) (by norm_num) (by norm_num)

/-- Weight `1/4`, solution `2`, toll `3/2`, shifted by `2`. With weight `1/2` the
toll shift `c * (1 - w)` equals `c * w`; weight `1/4` tells them apart. -/
private noncomputable def shiftedQuarter := shiftedConst (1 / 4) (by norm_num) (by norm_num)

private theorem shiftedHalf_data :
    (∀ n, solution shiftedHalf n = 4) ∧ (∀ x, toll shiftedHalf x = 2) ∧
      weights shiftedHalf () = 1 / 2 ∧ ratios shiftedHalf () = 2⁻¹ ∧
      children shiftedHalf = (fun _ (n : ℕ) => ⌊(n : ℝ) / 2⌋₊) ∧
      shiftedHalf.n₀ = (constRecurrence (1 / 2) (by norm_num) (by norm_num)).n₀ := by
  refine ⟨fun _ => ?_, fun _ => ?_, rfl, rfl, rfl, rfl⟩
  · norm_num [solution]
  · norm_num [toll, Fintype.sum_unique]

private theorem shiftedQuarter_data :
    (∀ n, solution shiftedQuarter n = 4) ∧ (∀ x, toll shiftedQuarter x = 3) := by
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · norm_num [solution]
  · norm_num [toll, Fintype.sum_unique]

/-- Shifting the constant solution `2` by `-2` gives the zero solution, which no Akra-Bazzi
recurrence has; so `shift` needs its base-positivity hypothesis. -/
private theorem shift_to_zero_excluded {g : ℝ → ℝ} {a b : Unit → ℝ} {r : Unit → ℕ → ℕ}
    (R : AkraBazziRecurrence (fun n => (fun _ : ℕ => (2 : ℝ)) n + -2) g a b r) : False :=
  no_zero_recurrence (by funext n; norm_num) R

/-- For `T n = 2 * T ⌊n / 2⌋₊ + 1`, shifting by `2` makes the toll
`1 + 2 * (1 - 2) = -1`; so `shift` needs its toll-nonnegativity hypothesis. -/
private theorem shift_toll_negative :
    ¬∀ x ≥ (0 : ℝ), 0 ≤ (fun _ : ℝ => (1 : ℝ)) x + 2 * (1 - ∑ _i : Unit, (2 : ℝ)) := by
  intro h
  have h0 := h 0 le_rfl
  norm_num at h0

/-! ## Paired floor and ceiling children -/

private lemma floor_add_ceil_half (n : ℕ) :
    ((⌊(n : ℝ) / 2⌋₊ : ℕ) : ℝ) + (⌈(n : ℝ) / 2⌉₊ : ℕ) = n := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h : ((2 * k : ℕ) : ℝ) / 2 = k := by push_cast; ring
    rw [h, Nat.floor_natCast, Nat.ceil_natCast]
    push_cast
    ring
  · have hfl : ⌊((2 * k + 1 : ℕ) : ℝ) / 2⌋₊ = k := by
      rw [Nat.floor_eq_iff (by positivity)]
      push_cast
      constructor <;> linarith
    have hce : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉₊ = k + 1 := by
      rw [Nat.ceil_eq_iff (by omega), Nat.add_sub_cancel]
      push_cast
      constructor <;> linarith
    rw [hfl, hce]
    push_cast
    ring

private lemma half_toll_grows : GrowsPolynomially (fun x : ℝ => x / 2) := by
  simpa only [div_eq_inv_mul] using growsPolynomially_id.const_mul (c := (2 : ℝ)⁻¹)

private lemma paired_rec (n : ℕ) :
    (n : ℝ) + 1 = (∑ _i : Unit, 1 / 2 * ((⌊(n : ℝ) / 2⌋₊ : ℝ) + 1))
      + (∑ _i : Unit, 1 / 2 * ((⌈(n : ℝ) / 2⌉₊ : ℝ) + 1)) + (n : ℝ) / 2 := by
  simp only [Fintype.sum_unique]
  linarith [floor_add_ceil_half n]

/-- `T n = n + 1` with one branch, divisor `2`, weight `1/2`, toll `x / 2` and
cutoff `2 = 2 / (2 - 1)`. -/
private noncomputable def pairedRecurrence :=
  ofFloorCeilFamily (κ := Unit) (T := fun n : ℕ => (n : ℝ) + 1) (g := fun x : ℝ => x / 2)
    (a := fun _ => 1 / 2) (d := fun _ => 2) 2 (fun _ => by norm_num) (fun _ => by norm_num)
    (by decide) (fun _ => by norm_num) half_toll_grows (fun _ hx => by linarith)
    (fun _ _ => by positivity) (fun n _ => paired_rec n)

private theorem paired_children_at_three :
    children pairedRecurrence (Sum.inl ()) 3 = 1 ∧
      children pairedRecurrence (Sum.inr ()) 3 = 2 := by
  constructor
  · simp only [children, Sum.elim_inl, Nat.cast_ofNat]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  · simp only [children, Sum.elim_inr, Nat.cast_ofNat]
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num

private theorem paired_weights_ratios :
    weights pairedRecurrence (Sum.inl ()) = 1 / 2 ∧ weights pairedRecurrence (Sum.inr ()) = 1 / 2 ∧
      ratios pairedRecurrence (Sum.inl ()) = 2⁻¹ ∧ ratios pairedRecurrence (Sum.inr ()) = 2⁻¹ ∧
      pairedRecurrence.n₀ = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Sharp ceiling cutoff -/

private lemma floor_shrink {b : ℝ} (hb : 1 < b) (n : ℕ) (hn : 1 ≤ n) :
    ⌊(n : ℝ) / b⌋₊ < n := by
  apply (Nat.floor_lt (div_nonneg (Nat.cast_nonneg n) (by linarith))).2
  exact div_lt_self (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hn)) hb

private lemma ceil_shrink {b : ℝ} {N : ℕ} (hb : 1 < b) (hN : 0 < N)
    (hcut : b / (b - 1) ≤ (N : ℝ)) (n : ℕ) (hn : N ≤ n) :
    ⌈(n : ℝ) / b⌉₊ < n := by
  have hnpos := hN.trans_le hn
  have hbn : b ≤ (n : ℝ) * (b - 1) :=
    (div_le_iff₀ (by linarith : 0 < b - 1)).1 (hcut.trans (by exact_mod_cast hn))
  have hchild : ⌈(n : ℝ) / b⌉₊ ≤ n - 1 := by
    rw [Nat.ceil_le, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hnpos.ne'), Nat.cast_one]
    apply (div_le_iff₀ (by linarith : 0 < b)).2
    nlinarith
  exact hchild.trans_lt (Nat.sub_lt hnpos (by decide))

/-- The cost with value `1` below `3` and, for `n ≥ 3`,
`T n = 1/2 * T ⌊n / (3/2)⌋₊ + 1/2 * T ⌈n / (3/2)⌉₊ + 1`, defined by well-founded recursion;
its cutoff `3` equals `(3/2) / (3/2 - 1)`. -/
private noncomputable def edgeCost (n : ℕ) : ℝ :=
  if _hn : n < 3 then 1
  else 1 / 2 * edgeCost ⌊(n : ℝ) / (3 / 2)⌋₊ + 1 / 2 * edgeCost ⌈(n : ℝ) / (3 / 2)⌉₊ + 1
termination_by n
decreasing_by
  all_goals first
    | exact floor_shrink (by norm_num) n (by omega)
    | exact ceil_shrink (N := 3) (by norm_num) (by decide) (by norm_num) n (by omega)

private lemma edgeCost_base (n : ℕ) (hn : n < 3) : edgeCost n = 1 := by
  rw [edgeCost, dite_eq_left hn]

private lemma edgeCost_step (n : ℕ) (hn : 3 ≤ n) :
    edgeCost n = 1 / 2 * edgeCost ⌊(n : ℝ) / (3 / 2)⌋₊
      + 1 / 2 * edgeCost ⌈(n : ℝ) / (3 / 2)⌉₊ + 1 := by
  rw [edgeCost, dite_eq_right (not_lt_of_ge hn)]

private noncomputable def edgeRecurrence :=
  ofFloorCeilFamily (κ := Unit) (T := edgeCost) (g := fun _ : ℝ => (1 : ℝ))
    (a := fun _ => 1 / 2) (d := fun _ => 3 / 2) 3 (fun _ => by norm_num) (fun _ => by norm_num)
    (by decide) (fun _ => by norm_num) growsPolynomially_const (fun _ _ => zero_le_one)
    (fun n hn => by rw [edgeCost_base n hn]; norm_num)
    (fun n hn => by rw [edgeCost_step n hn]; simp only [Fintype.sum_unique])

/-- For divisor `3/2` the cutoff condition holds at `3` and fails at `2`, hence at every
smaller cutoff. -/
private theorem edge_cutoff_sharp :
    (3 / 2 : ℝ) / (3 / 2 - 1) ≤ ((3 : ℕ) : ℝ) ∧ ¬(3 / 2 : ℝ) / (3 / 2 - 1) ≤ ((2 : ℕ) : ℝ) := by
  norm_num

/-- At the cutoff `3` the ceiling child is `2 < 3`; at `2`, below the cutoff, it
is `2` again and does not shrink. -/
private theorem edge_ceiling_children :
    edgeRecurrence.n₀ = 3 ∧ children edgeRecurrence (Sum.inr ()) 3 = 2 ∧
      children edgeRecurrence (Sum.inr ()) 2 = 2 := by
  refine ⟨rfl, ?_, ?_⟩
  all_goals
    simp only [children, Sum.elim_inr, Nat.cast_ofNat]
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num

end RecurrenceFamiliesTest
