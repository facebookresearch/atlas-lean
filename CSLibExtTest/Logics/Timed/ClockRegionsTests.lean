/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Timed.ClockRegions
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Basic.Unique
import Mathlib.Data.Bool.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

/-!
# Clock region tests

Concrete region-equivalence examples and boundary cardinalities.
-/

@[expose] public section

namespace Cslib.Timed

/-- Nonnegativity side condition for two-clock interpretations. -/
theorem t1_nn {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ x : Fin 2, 0 ≤ ![a, b] x := by
  intro x
  fin_cases x
  · simpa using ha
  · simpa using hb

/-- Nonnegativity side condition for single-clock interpretations. -/
theorem t1_nn1 {a : ℝ} (ha : 0 ≤ a) : ∀ x : Fin 1, 0 ≤ ![a] x := by
  intro x
  have hx : x = 0 := Subsingleton.elim _ _
  subst hx
  simpa using ha

/-- Fractional part of a value in `[0, 1)`. -/
theorem t1_fract_small {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Int.fract r = r :=
  Int.fract_eq_self.mpr ⟨h0, h1⟩

/-- First ceiling of `![2, 1]`, as a real. -/
theorem t1_c0 : (((![2, 1] : Fin 2 → ℕ) 0 : ℕ) : ℝ) = 2 := by simp

/-- Second ceiling of `![2, 1]`, as a real. -/
theorem t1_c1 : (((![2, 1] : Fin 2 → ℕ) 1 : ℕ) : ℝ) = 1 := by simp

/-- The ceiling of `![0]`, as a real. -/
theorem t1e_c0 : (((![0] : Fin 1 → ℕ) 0 : ℕ) : ℝ) = 0 := by simp

noncomputable def t1a_v : ClockInterp (Fin 2) :=
  ⟨![(3 / 10 : ℝ), (7 / 10 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t1a_w : ClockInterp (Fin 2) :=
  ⟨![(2 / 10 : ℝ), (9 / 10 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t1b_w : ClockInterp (Fin 2) :=
  ⟨![(7 / 10 : ℝ), (3 / 10 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t1c_v : ClockInterp (Fin 2) :=
  ⟨![(5 / 2 : ℝ), (1 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t1c_w : ClockInterp (Fin 2) :=
  ⟨![(37 / 10 : ℝ), (1 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

def t1d_v : ClockInterp (Fin 2) :=
  ⟨![(1 : ℝ), (0 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t1d_w : ClockInterp (Fin 2) :=
  ⟨![(1 : ℝ), (1 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t1e_v : ClockInterp (Fin 1) :=
  ⟨![(1 / 2 : ℝ)], t1_nn1 (by norm_num)⟩

def t1e_w : ClockInterp (Fin 1) :=
  ⟨![(0 : ℝ)], t1_nn1 (by norm_num)⟩

/-- `(0.3, 0.7)` is equivalent to `(0.2, 0.9)`. -/
theorem t1_same_order :
    regionEquiv (![2, 1] : Fin 2 → ℕ) t1a_v t1a_w := by
  have v0 : t1a_v.1 0 = (3 / 10 : ℝ) := by simp [t1a_v]
  have v1 : t1a_v.1 1 = (7 / 10 : ℝ) := by simp [t1a_v]
  have w0 : t1a_w.1 0 = (2 / 10 : ℝ) := by simp [t1a_w]
  have w1 : t1a_w.1 1 = (9 / 10 : ℝ) := by simp [t1a_w]
  have fv0 : Int.fract (t1a_v.1 0) = (3 / 10 : ℝ) := by
    rw [v0]
    exact t1_fract_small (by norm_num) (by norm_num)
  have fv1 : Int.fract (t1a_v.1 1) = (7 / 10 : ℝ) := by
    rw [v1]
    exact t1_fract_small (by norm_num) (by norm_num)
  have fw0 : Int.fract (t1a_w.1 0) = (2 / 10 : ℝ) := by
    rw [w0]
    exact t1_fract_small (by norm_num) (by norm_num)
  have fw1 : Int.fract (t1a_w.1 1) = (9 / 10 : ℝ) := by
    rw [w1]
    exact t1_fract_small (by norm_num) (by norm_num)
  have gv0 : Int.floor (t1a_v.1 0) = 0 := by
    rw [v0, Int.floor_eq_iff]
    norm_num
  have gv1 : Int.floor (t1a_v.1 1) = 0 := by
    rw [v1, Int.floor_eq_iff]
    norm_num
  have gw0 : Int.floor (t1a_w.1 0) = 0 := by
    rw [w0, Int.floor_eq_iff]
    norm_num
  have gw1 : Int.floor (t1a_w.1 1) = 0 := by
    rw [w1, Int.floor_eq_iff]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · exact Or.inl (by rw [gv0, gw0])
    · exact Or.inl (by rw [gv1, gw1])
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
    · intro _ _
      rw [fv0, fw0]
      exact iff_of_true (by norm_num) (by norm_num)
    · intro _ _
      rw [fv0, fv1, fw0, fw1]
      exact iff_of_true (by norm_num) (by norm_num)
    · intro _ _
      rw [fv1, fv0, fw1, fw0]
      exact iff_of_false (by norm_num) (by norm_num)
    · intro _ _
      rw [fv1, fw1]
      exact iff_of_true (by norm_num) (by norm_num)
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · intro _
      rw [fv0, fw0]
      exact iff_of_false (by norm_num) (by norm_num)
    · intro _
      rw [fv1, fw1]
      exact iff_of_false (by norm_num) (by norm_num)

/-- `(0.3, 0.7)` is not equivalent to `(0.7, 0.3)`. -/
theorem t1_rev_order :
    ¬ regionEquiv (![2, 1] : Fin 2 → ℕ) t1a_v t1b_w := by
  have v0 : t1a_v.1 0 = (3 / 10 : ℝ) := by simp [t1a_v]
  have v1 : t1a_v.1 1 = (7 / 10 : ℝ) := by simp [t1a_v]
  have w0 : t1b_w.1 0 = (7 / 10 : ℝ) := by simp [t1b_w]
  have w1 : t1b_w.1 1 = (3 / 10 : ℝ) := by simp [t1b_w]
  have fv0 : Int.fract (t1a_v.1 0) = (3 / 10 : ℝ) := by
    rw [v0]
    exact t1_fract_small (by norm_num) (by norm_num)
  have fv1 : Int.fract (t1a_v.1 1) = (7 / 10 : ℝ) := by
    rw [v1]
    exact t1_fract_small (by norm_num) (by norm_num)
  have fw0 : Int.fract (t1b_w.1 0) = (7 / 10 : ℝ) := by
    rw [w0]
    exact t1_fract_small (by norm_num) (by norm_num)
  have fw1 : Int.fract (t1b_w.1 1) = (3 / 10 : ℝ) := by
    rw [w1]
    exact t1_fract_small (by norm_num) (by norm_num)
  intro h
  obtain ⟨-, h2, -⟩ := h
  have hx : t1a_v.1 0 ≤ (((![2, 1] : Fin 2 → ℕ) 0 : ℕ) : ℝ) ∨
      t1b_w.1 0 ≤ (((![2, 1] : Fin 2 → ℕ) 0 : ℕ) : ℝ) :=
    Or.inl (by rw [v0, t1_c0]; norm_num)
  have hy : t1a_v.1 1 ≤ (((![2, 1] : Fin 2 → ℕ) 1 : ℕ) : ℝ) ∨
      t1b_w.1 1 ≤ (((![2, 1] : Fin 2 → ℕ) 1 : ℕ) : ℝ) :=
    Or.inl (by rw [v1, t1_c1]; norm_num)
  have hiff := h2 0 1 hx hy
  rw [fv0, fv1, fw0, fw1] at hiff
  norm_num at hiff

/-- `(2.5, 0.5)` is equivalent to `(3.7, 0.5)`. -/
theorem t1_above_bound :
    regionEquiv (![2, 1] : Fin 2 → ℕ) t1c_v t1c_w := by
  have v0 : t1c_v.1 0 = (5 / 2 : ℝ) := by simp [t1c_v]
  have v1 : t1c_v.1 1 = (1 / 2 : ℝ) := by simp [t1c_v]
  have w0 : t1c_w.1 0 = (37 / 10 : ℝ) := by simp [t1c_w]
  have w1 : t1c_w.1 1 = (1 / 2 : ℝ) := by simp [t1c_w]
  have gv1 : Int.floor (t1c_v.1 1) = 0 := by
    rw [v1, Int.floor_eq_iff]
    norm_num
  have gw1 : Int.floor (t1c_w.1 1) = 0 := by
    rw [w1, Int.floor_eq_iff]
    norm_num
  have fv1 : Int.fract (t1c_v.1 1) = (1 / 2 : ℝ) := by
    rw [v1]
    exact t1_fract_small (by norm_num) (by norm_num)
  have fw1 : Int.fract (t1c_w.1 1) = (1 / 2 : ℝ) := by
    rw [w1]
    exact t1_fract_small (by norm_num) (by norm_num)
  have g0 : ¬ (t1c_v.1 0 ≤ (((![2, 1] : Fin 2 → ℕ) 0 : ℕ) : ℝ) ∨
      t1c_w.1 0 ≤ (((![2, 1] : Fin 2 → ℕ) 0 : ℕ) : ℝ)) := by
    rw [v0, w0, t1_c0]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · refine Or.inr ⟨?_, ?_⟩
      · rw [v0, t1_c0]; norm_num
      · rw [w0, t1_c0]; norm_num
    · exact Or.inl (by rw [gv1, gw1])
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
    · intro hx _
      exact absurd hx g0
    · intro hx _
      exact absurd hx g0
    · intro _ hy
      exact absurd hy g0
    · intro _ _
      rw [fv1, fw1]
  · rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · intro hx
      exact absurd hx g0
    · intro _
      rw [fv1, fw1]

/-- `(1, 0)` is not equivalent to `(1, 0.5)`. -/
theorem t1_point_vs_open :
    ¬ regionEquiv (![2, 1] : Fin 2 → ℕ) t1d_v t1d_w := by
  have v1 : t1d_v.1 1 = (0 : ℝ) := by simp [t1d_v]
  have w1 : t1d_w.1 1 = (1 / 2 : ℝ) := by simp [t1d_w]
  have fv1 : Int.fract (t1d_v.1 1) = 0 := by
    rw [v1]
    exact Int.fract_zero
  have fw1 : Int.fract (t1d_w.1 1) = (1 / 2 : ℝ) := by
    rw [w1]
    exact t1_fract_small (by norm_num) (by norm_num)
  intro h
  obtain ⟨-, -, h3⟩ := h
  have hx : t1d_v.1 1 ≤ (((![2, 1] : Fin 2 → ℕ) 1 : ℕ) : ℝ) ∨
      t1d_w.1 1 ≤ (((![2, 1] : Fin 2 → ℕ) 1 : ℕ) : ℝ) :=
    Or.inl (by rw [v1, t1_c1]; norm_num)
  have hiff := h3 1 hx
  rw [fv1, fw1] at hiff
  norm_num at hiff

/-- `(0.5)` is not equivalent to `(0)` at ceiling `![0]`. -/
theorem t1_boundary_fwd :
    ¬ regionEquiv (![0] : Fin 1 → ℕ) t1e_v t1e_w := by
  have v0 : t1e_v.1 0 = (1 / 2 : ℝ) := by simp [t1e_v]
  have w0 : t1e_w.1 0 = (0 : ℝ) := by simp [t1e_w]
  have fv0 : Int.fract (t1e_v.1 0) = (1 / 2 : ℝ) := by
    rw [v0]
    exact t1_fract_small (by norm_num) (by norm_num)
  have fw0 : Int.fract (t1e_w.1 0) = 0 := by
    rw [w0]
    exact Int.fract_zero
  intro h
  obtain ⟨-, -, h3⟩ := h
  have hx : t1e_v.1 0 ≤ (((![0] : Fin 1 → ℕ) 0 : ℕ) : ℝ) ∨
      t1e_w.1 0 ≤ (((![0] : Fin 1 → ℕ) 0 : ℕ) : ℝ) :=
    Or.inr (by rw [w0, t1e_c0])
  have hiff := h3 0 hx
  rw [fv0, fw0] at hiff
  norm_num at hiff

/-- `(0)` is not equivalent to `(0.5)` at ceiling `![0]`. -/
theorem t1_boundary_rev :
    ¬ regionEquiv (![0] : Fin 1 → ℕ) t1e_w t1e_v := by
  have v0 : t1e_w.1 0 = (0 : ℝ) := by simp [t1e_w]
  have w0 : t1e_v.1 0 = (1 / 2 : ℝ) := by simp [t1e_v]
  have fv0 : Int.fract (t1e_w.1 0) = 0 := by
    rw [v0]
    exact Int.fract_zero
  have fw0 : Int.fract (t1e_v.1 0) = (1 / 2 : ℝ) := by
    rw [w0]
    exact t1_fract_small (by norm_num) (by norm_num)
  intro h
  obtain ⟨-, -, h3⟩ := h
  have hx : t1e_w.1 0 ≤ (((![0] : Fin 1 → ℕ) 0 : ℕ) : ℝ) ∨
      t1e_v.1 0 ≤ (((![0] : Fin 1 → ℕ) 0 : ℕ) : ℝ) :=
    Or.inl (by rw [v0, t1e_c0])
  have hiff := h3 0 hx
  rw [fv0, fw0] at hiff
  norm_num at hiff

/-- The unique clock interpretation over no clocks. -/
def t3a_v0 : ClockInterp (Fin 0) := ⟨Fin.elim0, fun x => Fin.elim0 x⟩

/-- Interpretations over no clocks form a subsingleton. -/
theorem t3a_sub : Subsingleton (ClockInterp (Fin 0)) := by
  have hfun : Subsingleton (Fin 0 → ℝ) :=
    ⟨fun _ _ => funext fun x => Fin.elim0 x⟩
  exact ⟨fun a b => Subtype.ext (hfun.elim _ _)⟩

instance t3a_unique (c : Fin 0 → ℕ) : Unique (Region (Fin 0) c) where
  default := Quotient.mk _ t3a_v0
  uniq := by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    rw [t3a_sub.elim v t3a_v0]

/-- With no clocks there is exactly one region. -/
theorem t3_empty_one (c : Fin 0 → ℕ) :
    Nat.card (Region (Fin 0) c) = 1 := by
  have e : Region (Fin 0) c ≃ Fin 1 := Equiv.ofUnique _ _
  rw [Nat.card_congr e, Nat.card_fin]

def t3b_v0 : ClockInterp (Fin 1) :=
  ⟨![(0 : ℝ)], t1_nn1 (by norm_num)⟩

def t3b_v1 : ClockInterp (Fin 1) :=
  ⟨![(1 : ℝ)], t1_nn1 (by norm_num)⟩

open Classical in
theorem t3b_classify (v w : ClockInterp (Fin 1))
    (h : v.1 0 = 0 ↔ w.1 0 = 0) :
    regionEquiv (![0] : Fin 1 → ℕ) v w := by
  by_cases hv : v.1 0 = 0
  · have hw : w.1 0 = 0 := h.mp hv
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      exact Or.inl (by rw [hv, hw])
    · intro x y _ _
      have hx : x = 0 := Subsingleton.elim _ _
      have hy : y = 0 := Subsingleton.elim _ _
      subst hx
      subst hy
      exact iff_of_true (le_refl _) (le_refl _)
    · intro x _
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      rw [hv, hw]
  · have hw : ¬w.1 0 = 0 := fun h' => hv (h.mpr h')
    have pv : 0 < v.1 0 := lt_of_le_of_ne' (v.2 0) hv
    have pw : 0 < w.1 0 := lt_of_le_of_ne' (w.2 0) hw
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hx : x = 0 := Subsingleton.elim _ _
      subst hx
      refine Or.inr ⟨?_, ?_⟩
      · rw [t1e_c0]
        exact pv
      · rw [t1e_c0]
        exact pw
    · intro x y hx _
      have hx0 : x = 0 := Subsingleton.elim _ _
      subst hx0
      rw [t1e_c0] at hx
      rcases hx with hh | hh
      · exact absurd hh (not_le_of_gt pv)
      · exact absurd hh (not_le_of_gt pw)
    · intro x hx
      have hx0 : x = 0 := Subsingleton.elim _ _
      subst hx0
      rw [t1e_c0] at hx
      rcases hx with hh | hh
      · exact absurd hh (not_le_of_gt pv)
      · exact absurd hh (not_le_of_gt pw)

open Classical in
noncomputable def t3b_equiv :
    Region (Fin 1) (![0] : Fin 1 → ℕ) ≃ Bool where
  toFun := Quotient.lift (fun v => decide (v.1 0 = 0)) (fun v w h => by
    have hkm : 0 ≤ (![0] : Fin 1 → ℕ) 0 := by simp
    have hcmp :=
      regionEquiv_cmp_nat (Fin 1) 0 0 (![0] : Fin 1 → ℕ) v w h hkm
    have hiff : v.1 0 = 0 ↔ w.1 0 = 0 := by
      have e := hcmp.2.2.2.2
      simpa using e
    exact decide_eq_decide.mpr hiff)
  invFun := fun b => cond b (Quotient.mk _ t3b_v0) (Quotient.mk _ t3b_v1)
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    change cond (decide (v.1 0 = 0)) (Quotient.mk _ t3b_v0)
      (Quotient.mk _ t3b_v1) = Quotient.mk _ v
    by_cases hv : v.1 0 = 0
    · rw [decide_eq_true_iff.mpr hv]
      change Quotient.mk _ t3b_v0 = Quotient.mk _ v
      apply Quotient.sound
      apply t3b_classify
      have h0 : t3b_v0.1 0 = (0 : ℝ) := by simp [t3b_v0]
      rw [h0]
      exact iff_of_true rfl hv
    · rw [Bool.decide_false hv]
      change Quotient.mk _ t3b_v1 = Quotient.mk _ v
      apply Quotient.sound
      apply t3b_classify
      have h1 : t3b_v1.1 0 = (1 : ℝ) := by simp [t3b_v1]
      rw [h1]
      exact iff_of_false (by norm_num) hv
  right_inv := by
    intro b
    cases b
    · change decide (t3b_v1.1 0 = 0) = false
      have h1 : t3b_v1.1 0 = (1 : ℝ) := by simp [t3b_v1]
      rw [h1]
      exact Bool.decide_false (by norm_num)
    · change decide (t3b_v0.1 0 = 0) = true
      have h0 : t3b_v0.1 0 = (0 : ℝ) := by simp [t3b_v0]
      rw [h0]
      exact decide_eq_true_iff.mpr rfl

/-- With one clock and ceiling zero there are exactly two regions. -/
theorem t3_single_two :
    Nat.card (Region (Fin 1) (![0] : Fin 1 → ℕ)) = 2 := by
  rw [Nat.card_congr t3b_equiv, Nat.card_eq_fintype_card,
    Fintype.card_bool]

/-- The index bound at `Fin 2`, `![2, 1]` evaluates to `192`. -/
theorem t3_fin_two_bound :
    (Fintype.card (Fin 2)).factorial * 2 ^ Fintype.card (Fin 2) *
      ∏ x, (2 * (![2, 1] : Fin 2 → ℕ) x + 2) = 192 := by
  rw [Fintype.card_fin, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  decide

end Cslib.Timed
