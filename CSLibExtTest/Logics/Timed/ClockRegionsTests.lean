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
import Mathlib.Tactic.IntervalCases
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

/- T2: representatives for the 28 regions at `X := Fin 2`,
`c := ![2, 1]`. Index map (`Nn` = `atNat n`, `On` = `openIvl n`,
`A` = `above`; clock0/clock1):
00:N0/N0 01:N0/O0 02:N0/N1 03:N0/A 04:O0/N0 05:O0/O0(<)
06:O0/O0(=) 07:O0/O0(>) 08:O0/N1 09:O0/A 10:N1/N0 11:N1/O0
12:N1/N1 13:N1/A 14:O1/N0 15:O1/O0(<) 16:O1/O0(=) 17:O1/O0(>)
18:O1/N1 19:O1/A 20:N2/N0 21:N2/O0 22:N2/N1 23:N2/A 24:A/N0
25:A/O0 26:A/N1 27:A/A. -/

/-- Classifier for `atNat` values. -/
theorem t2_atNat {m d : ℕ} {t : ℝ} (ht : 0 ≤ t) (hval : t = (d : ℝ))
    (hle : d ≤ m) : intvClass m t = .atNat d :=
  (intvClass_atNat m d t ht).mpr ⟨hval, hle⟩

/-- Classifier for `openIvl` values. -/
theorem t2_openIvl {m d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (hlo : (d : ℝ) < t) (hhi : t < (d : ℝ) + 1) (hlt : d < m) :
    intvClass m t = .openIvl d :=
  (intvClass_openIvl m d t ht).mpr ⟨hlo, hhi, hlt⟩

/-- Classifier for `above` values. -/
theorem t2_above {m : ℕ} {t : ℝ} (ht : 0 ≤ t) (hgt : (m : ℝ) < t) :
    intvClass m t = .above :=
  (intvClass_above m t ht).mpr hgt

/-- Fractional part of a value in `(1, 2)`. -/
theorem t2_fract_shift {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Int.fract (1 + r) = r := by
  rw [Int.fract_one_add]
  exact Int.fract_eq_self.mpr ⟨h0, h1⟩

noncomputable def t2_r00 : ClockInterp (Fin 2) :=
  ⟨![(0 : ℝ), (0 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r01 : ClockInterp (Fin 2) :=
  ⟨![(0 : ℝ), (1 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r02 : ClockInterp (Fin 2) :=
  ⟨![(0 : ℝ), (1 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r03 : ClockInterp (Fin 2) :=
  ⟨![(0 : ℝ), (3 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r04 : ClockInterp (Fin 2) :=
  ⟨![(1 / 2 : ℝ), (0 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r05 : ClockInterp (Fin 2) :=
  ⟨![(1 / 4 : ℝ), (3 / 4 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r06 : ClockInterp (Fin 2) :=
  ⟨![(1 / 2 : ℝ), (1 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r07 : ClockInterp (Fin 2) :=
  ⟨![(3 / 4 : ℝ), (1 / 4 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r08 : ClockInterp (Fin 2) :=
  ⟨![(1 / 2 : ℝ), (1 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r09 : ClockInterp (Fin 2) :=
  ⟨![(1 / 2 : ℝ), (3 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r10 : ClockInterp (Fin 2) :=
  ⟨![(1 : ℝ), (0 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r11 : ClockInterp (Fin 2) :=
  ⟨![(1 : ℝ), (1 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r12 : ClockInterp (Fin 2) :=
  ⟨![(1 : ℝ), (1 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r13 : ClockInterp (Fin 2) :=
  ⟨![(1 : ℝ), (3 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r14 : ClockInterp (Fin 2) :=
  ⟨![(3 / 2 : ℝ), (0 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r15 : ClockInterp (Fin 2) :=
  ⟨![(5 / 4 : ℝ), (3 / 4 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r16 : ClockInterp (Fin 2) :=
  ⟨![(3 / 2 : ℝ), (1 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r17 : ClockInterp (Fin 2) :=
  ⟨![(7 / 4 : ℝ), (1 / 4 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r18 : ClockInterp (Fin 2) :=
  ⟨![(3 / 2 : ℝ), (1 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r19 : ClockInterp (Fin 2) :=
  ⟨![(3 / 2 : ℝ), (3 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r20 : ClockInterp (Fin 2) :=
  ⟨![(2 : ℝ), (0 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r21 : ClockInterp (Fin 2) :=
  ⟨![(2 : ℝ), (1 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r22 : ClockInterp (Fin 2) :=
  ⟨![(2 : ℝ), (1 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r23 : ClockInterp (Fin 2) :=
  ⟨![(2 : ℝ), (3 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r24 : ClockInterp (Fin 2) :=
  ⟨![(5 / 2 : ℝ), (0 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r25 : ClockInterp (Fin 2) :=
  ⟨![(5 / 2 : ℝ), (1 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r26 : ClockInterp (Fin 2) :=
  ⟨![(5 / 2 : ℝ), (1 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

noncomputable def t2_r27 : ClockInterp (Fin 2) :=
  ⟨![(5 / 2 : ℝ), (3 / 2 : ℝ)], t1_nn (by norm_num) (by norm_num)⟩

/-- The 28 region representatives at `c := ![2, 1]`, in index order. -/
noncomputable def t2Reps : List (ClockInterp (Fin 2)) :=
  [t2_r00, t2_r01, t2_r02, t2_r03, t2_r04, t2_r05, t2_r06,
    t2_r07, t2_r08, t2_r09, t2_r10, t2_r11, t2_r12, t2_r13,
    t2_r14, t2_r15, t2_r16, t2_r17, t2_r18, t2_r19, t2_r20,
    t2_r21, t2_r22, t2_r23, t2_r24, t2_r25, t2_r26, t2_r27]

theorem t2Reps_length : t2Reps.length = 28 := rfl

theorem t2_r00_cls : intvClass 2 (t2_r00.1 0) = .atNat 0 ∧
    intvClass 1 (t2_r00.1 1) = .atNat 0 := by
  have h0 : t2_r00.1 0 = (0 : ℝ) := by simp [t2_r00]
  have h1 : t2_r00.1 1 = (0 : ℝ) := by simp [t2_r00]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r01_cls : intvClass 2 (t2_r01.1 0) = .atNat 0 ∧
    intvClass 1 (t2_r01.1 1) = .openIvl 0 := by
  have h0 : t2_r01.1 0 = (0 : ℝ) := by simp [t2_r01]
  have h1 : t2_r01.1 1 = (1 / 2 : ℝ) := by simp [t2_r01]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r02_cls : intvClass 2 (t2_r02.1 0) = .atNat 0 ∧
    intvClass 1 (t2_r02.1 1) = .atNat 1 := by
  have h0 : t2_r02.1 0 = (0 : ℝ) := by simp [t2_r02]
  have h1 : t2_r02.1 1 = (1 : ℝ) := by simp [t2_r02]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r03_cls : intvClass 2 (t2_r03.1 0) = .atNat 0 ∧
    intvClass 1 (t2_r03.1 1) = .above := by
  have h0 : t2_r03.1 0 = (0 : ℝ) := by simp [t2_r03]
  have h1 : t2_r03.1 1 = (3 / 2 : ℝ) := by simp [t2_r03]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_above (by norm_num) (by norm_num)

theorem t2_r04_cls : intvClass 2 (t2_r04.1 0) = .openIvl 0 ∧
    intvClass 1 (t2_r04.1 1) = .atNat 0 := by
  have h0 : t2_r04.1 0 = (1 / 2 : ℝ) := by simp [t2_r04]
  have h1 : t2_r04.1 1 = (0 : ℝ) := by simp [t2_r04]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r05_cls : intvClass 2 (t2_r05.1 0) = .openIvl 0 ∧
    intvClass 1 (t2_r05.1 1) = .openIvl 0 := by
  have h0 : t2_r05.1 0 = (1 / 4 : ℝ) := by simp [t2_r05]
  have h1 : t2_r05.1 1 = (3 / 4 : ℝ) := by simp [t2_r05]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r06_cls : intvClass 2 (t2_r06.1 0) = .openIvl 0 ∧
    intvClass 1 (t2_r06.1 1) = .openIvl 0 := by
  have h0 : t2_r06.1 0 = (1 / 2 : ℝ) := by simp [t2_r06]
  have h1 : t2_r06.1 1 = (1 / 2 : ℝ) := by simp [t2_r06]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r07_cls : intvClass 2 (t2_r07.1 0) = .openIvl 0 ∧
    intvClass 1 (t2_r07.1 1) = .openIvl 0 := by
  have h0 : t2_r07.1 0 = (3 / 4 : ℝ) := by simp [t2_r07]
  have h1 : t2_r07.1 1 = (1 / 4 : ℝ) := by simp [t2_r07]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r08_cls : intvClass 2 (t2_r08.1 0) = .openIvl 0 ∧
    intvClass 1 (t2_r08.1 1) = .atNat 1 := by
  have h0 : t2_r08.1 0 = (1 / 2 : ℝ) := by simp [t2_r08]
  have h1 : t2_r08.1 1 = (1 : ℝ) := by simp [t2_r08]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r09_cls : intvClass 2 (t2_r09.1 0) = .openIvl 0 ∧
    intvClass 1 (t2_r09.1 1) = .above := by
  have h0 : t2_r09.1 0 = (1 / 2 : ℝ) := by simp [t2_r09]
  have h1 : t2_r09.1 1 = (3 / 2 : ℝ) := by simp [t2_r09]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_above (by norm_num) (by norm_num)

theorem t2_r10_cls : intvClass 2 (t2_r10.1 0) = .atNat 1 ∧
    intvClass 1 (t2_r10.1 1) = .atNat 0 := by
  have h0 : t2_r10.1 0 = (1 : ℝ) := by simp [t2_r10]
  have h1 : t2_r10.1 1 = (0 : ℝ) := by simp [t2_r10]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r11_cls : intvClass 2 (t2_r11.1 0) = .atNat 1 ∧
    intvClass 1 (t2_r11.1 1) = .openIvl 0 := by
  have h0 : t2_r11.1 0 = (1 : ℝ) := by simp [t2_r11]
  have h1 : t2_r11.1 1 = (1 / 2 : ℝ) := by simp [t2_r11]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r12_cls : intvClass 2 (t2_r12.1 0) = .atNat 1 ∧
    intvClass 1 (t2_r12.1 1) = .atNat 1 := by
  have h0 : t2_r12.1 0 = (1 : ℝ) := by simp [t2_r12]
  have h1 : t2_r12.1 1 = (1 : ℝ) := by simp [t2_r12]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r13_cls : intvClass 2 (t2_r13.1 0) = .atNat 1 ∧
    intvClass 1 (t2_r13.1 1) = .above := by
  have h0 : t2_r13.1 0 = (1 : ℝ) := by simp [t2_r13]
  have h1 : t2_r13.1 1 = (3 / 2 : ℝ) := by simp [t2_r13]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_above (by norm_num) (by norm_num)

theorem t2_r14_cls : intvClass 2 (t2_r14.1 0) = .openIvl 1 ∧
    intvClass 1 (t2_r14.1 1) = .atNat 0 := by
  have h0 : t2_r14.1 0 = (3 / 2 : ℝ) := by simp [t2_r14]
  have h1 : t2_r14.1 1 = (0 : ℝ) := by simp [t2_r14]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r15_cls : intvClass 2 (t2_r15.1 0) = .openIvl 1 ∧
    intvClass 1 (t2_r15.1 1) = .openIvl 0 := by
  have h0 : t2_r15.1 0 = (5 / 4 : ℝ) := by simp [t2_r15]
  have h1 : t2_r15.1 1 = (3 / 4 : ℝ) := by simp [t2_r15]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r16_cls : intvClass 2 (t2_r16.1 0) = .openIvl 1 ∧
    intvClass 1 (t2_r16.1 1) = .openIvl 0 := by
  have h0 : t2_r16.1 0 = (3 / 2 : ℝ) := by simp [t2_r16]
  have h1 : t2_r16.1 1 = (1 / 2 : ℝ) := by simp [t2_r16]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r17_cls : intvClass 2 (t2_r17.1 0) = .openIvl 1 ∧
    intvClass 1 (t2_r17.1 1) = .openIvl 0 := by
  have h0 : t2_r17.1 0 = (7 / 4 : ℝ) := by simp [t2_r17]
  have h1 : t2_r17.1 1 = (1 / 4 : ℝ) := by simp [t2_r17]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r18_cls : intvClass 2 (t2_r18.1 0) = .openIvl 1 ∧
    intvClass 1 (t2_r18.1 1) = .atNat 1 := by
  have h0 : t2_r18.1 0 = (3 / 2 : ℝ) := by simp [t2_r18]
  have h1 : t2_r18.1 1 = (1 : ℝ) := by simp [t2_r18]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r19_cls : intvClass 2 (t2_r19.1 0) = .openIvl 1 ∧
    intvClass 1 (t2_r19.1 1) = .above := by
  have h0 : t2_r19.1 0 = (3 / 2 : ℝ) := by simp [t2_r19]
  have h1 : t2_r19.1 1 = (3 / 2 : ℝ) := by simp [t2_r19]
  refine ⟨?_, ?_⟩
  · rw [h0]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_above (by norm_num) (by norm_num)

theorem t2_r20_cls : intvClass 2 (t2_r20.1 0) = .atNat 2 ∧
    intvClass 1 (t2_r20.1 1) = .atNat 0 := by
  have h0 : t2_r20.1 0 = (2 : ℝ) := by simp [t2_r20]
  have h1 : t2_r20.1 1 = (0 : ℝ) := by simp [t2_r20]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r21_cls : intvClass 2 (t2_r21.1 0) = .atNat 2 ∧
    intvClass 1 (t2_r21.1 1) = .openIvl 0 := by
  have h0 : t2_r21.1 0 = (2 : ℝ) := by simp [t2_r21]
  have h1 : t2_r21.1 1 = (1 / 2 : ℝ) := by simp [t2_r21]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r22_cls : intvClass 2 (t2_r22.1 0) = .atNat 2 ∧
    intvClass 1 (t2_r22.1 1) = .atNat 1 := by
  have h0 : t2_r22.1 0 = (2 : ℝ) := by simp [t2_r22]
  have h1 : t2_r22.1 1 = (1 : ℝ) := by simp [t2_r22]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r23_cls : intvClass 2 (t2_r23.1 0) = .atNat 2 ∧
    intvClass 1 (t2_r23.1 1) = .above := by
  have h0 : t2_r23.1 0 = (2 : ℝ) := by simp [t2_r23]
  have h1 : t2_r23.1 1 = (3 / 2 : ℝ) := by simp [t2_r23]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_atNat (by norm_num) (by norm_num) (by decide)
  · rw [h1]; exact t2_above (by norm_num) (by norm_num)

theorem t2_r24_cls : intvClass 2 (t2_r24.1 0) = .above ∧
    intvClass 1 (t2_r24.1 1) = .atNat 0 := by
  have h0 : t2_r24.1 0 = (5 / 2 : ℝ) := by simp [t2_r24]
  have h1 : t2_r24.1 1 = (0 : ℝ) := by simp [t2_r24]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_above (by norm_num) (by norm_num)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r25_cls : intvClass 2 (t2_r25.1 0) = .above ∧
    intvClass 1 (t2_r25.1 1) = .openIvl 0 := by
  have h0 : t2_r25.1 0 = (5 / 2 : ℝ) := by simp [t2_r25]
  have h1 : t2_r25.1 1 = (1 / 2 : ℝ) := by simp [t2_r25]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_above (by norm_num) (by norm_num)
  · rw [h1]
    exact t2_openIvl (by norm_num) (by norm_num) (by norm_num) (by decide)

theorem t2_r26_cls : intvClass 2 (t2_r26.1 0) = .above ∧
    intvClass 1 (t2_r26.1 1) = .atNat 1 := by
  have h0 : t2_r26.1 0 = (5 / 2 : ℝ) := by simp [t2_r26]
  have h1 : t2_r26.1 1 = (1 : ℝ) := by simp [t2_r26]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_above (by norm_num) (by norm_num)
  · rw [h1]; exact t2_atNat (by norm_num) (by norm_num) (by decide)

theorem t2_r27_cls : intvClass 2 (t2_r27.1 0) = .above ∧
    intvClass 1 (t2_r27.1 1) = .above := by
  have h0 : t2_r27.1 0 = (5 / 2 : ℝ) := by simp [t2_r27]
  have h1 : t2_r27.1 1 = (3 / 2 : ℝ) := by simp [t2_r27]
  refine ⟨?_, ?_⟩
  · rw [h0]; exact t2_above (by norm_num) (by norm_num)
  · rw [h1]; exact t2_above (by norm_num) (by norm_num)

theorem t2_r05_fract :
    Int.fract (t2_r05.1 0) < Int.fract (t2_r05.1 1) := by
  have h0 : t2_r05.1 0 = (1 / 4 : ℝ) := by simp [t2_r05]
  have h1 : t2_r05.1 1 = (3 / 4 : ℝ) := by simp [t2_r05]
  have f0 : Int.fract (t2_r05.1 0) = (1 / 4 : ℝ) := by
    rw [h0]; exact t1_fract_small (by norm_num) (by norm_num)
  have f1 : Int.fract (t2_r05.1 1) = (3 / 4 : ℝ) := by
    rw [h1]; exact t1_fract_small (by norm_num) (by norm_num)
  rw [f0, f1]; norm_num

theorem t2_r06_fract :
    Int.fract (t2_r06.1 0) = Int.fract (t2_r06.1 1) := by
  have h0 : t2_r06.1 0 = (1 / 2 : ℝ) := by simp [t2_r06]
  have h1 : t2_r06.1 1 = (1 / 2 : ℝ) := by simp [t2_r06]
  have f0 : Int.fract (t2_r06.1 0) = (1 / 2 : ℝ) := by
    rw [h0]; exact t1_fract_small (by norm_num) (by norm_num)
  have f1 : Int.fract (t2_r06.1 1) = (1 / 2 : ℝ) := by
    rw [h1]; exact t1_fract_small (by norm_num) (by norm_num)
  rw [f0, f1]

theorem t2_r07_fract :
    Int.fract (t2_r07.1 0) > Int.fract (t2_r07.1 1) := by
  have h0 : t2_r07.1 0 = (3 / 4 : ℝ) := by simp [t2_r07]
  have h1 : t2_r07.1 1 = (1 / 4 : ℝ) := by simp [t2_r07]
  have f0 : Int.fract (t2_r07.1 0) = (3 / 4 : ℝ) := by
    rw [h0]; exact t1_fract_small (by norm_num) (by norm_num)
  have f1 : Int.fract (t2_r07.1 1) = (1 / 4 : ℝ) := by
    rw [h1]; exact t1_fract_small (by norm_num) (by norm_num)
  rw [f0, f1]; norm_num

theorem t2_r15_fract :
    Int.fract (t2_r15.1 0) < Int.fract (t2_r15.1 1) := by
  have h0 : t2_r15.1 0 = (5 / 4 : ℝ) := by simp [t2_r15]
  have h1 : t2_r15.1 1 = (3 / 4 : ℝ) := by simp [t2_r15]
  have f0 : Int.fract (t2_r15.1 0) = (1 / 4 : ℝ) := by
    rw [h0, show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num]
    exact t2_fract_shift (by norm_num) (by norm_num)
  have f1 : Int.fract (t2_r15.1 1) = (3 / 4 : ℝ) := by
    rw [h1]; exact t1_fract_small (by norm_num) (by norm_num)
  rw [f0, f1]; norm_num

theorem t2_r16_fract :
    Int.fract (t2_r16.1 0) = Int.fract (t2_r16.1 1) := by
  have h0 : t2_r16.1 0 = (3 / 2 : ℝ) := by simp [t2_r16]
  have h1 : t2_r16.1 1 = (1 / 2 : ℝ) := by simp [t2_r16]
  have f0 : Int.fract (t2_r16.1 0) = (1 / 2 : ℝ) := by
    rw [h0, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    exact t2_fract_shift (by norm_num) (by norm_num)
  have f1 : Int.fract (t2_r16.1 1) = (1 / 2 : ℝ) := by
    rw [h1]; exact t1_fract_small (by norm_num) (by norm_num)
  rw [f0, f1]

theorem t2_r17_fract :
    Int.fract (t2_r17.1 0) > Int.fract (t2_r17.1 1) := by
  have h0 : t2_r17.1 0 = (7 / 4 : ℝ) := by simp [t2_r17]
  have h1 : t2_r17.1 1 = (1 / 4 : ℝ) := by simp [t2_r17]
  have f0 : Int.fract (t2_r17.1 0) = (3 / 4 : ℝ) := by
    rw [h0, show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num]
    exact t2_fract_shift (by norm_num) (by norm_num)
  have f1 : Int.fract (t2_r17.1 1) = (1 / 4 : ℝ) := by
    rw [h1]; exact t1_fract_small (by norm_num) (by norm_num)
  rw [f0, f1]; norm_num

/-- First ceiling of `![2, 1]` at clock `0`. -/
theorem t2_c0 : ((![2, 1] : Fin 2 → ℕ) 0) = 2 := by simp

/-- Second ceiling of `![2, 1]` at clock `1`. -/
theorem t2_c1 : ((![2, 1] : Fin 2 → ℕ) 1) = 1 := by simp

/-- Representatives differing in class at one clock are inequivalent. -/
theorem t2_ne_of_cls {v w : ClockInterp (Fin 2)} {x : Fin 2} {m : ℕ}
    (hc : ((![2, 1] : Fin 2 → ℕ) x) = m)
    (hne : intvClass m (v.1 x) ≠ intvClass m (w.1 x)) :
    ¬ regionEquiv (![2, 1] : Fin 2 → ℕ) v w := by
  intro h
  have hs := (regionEquiv_iff_sigEquiv _ _ _ _).mp h
  have e := hs.1 x
  rw [hc] at e
  exact hne e

/-- Both-open representatives separated by `≤`, true on the first. -/
theorem t2_ne_of_fract_pos {v w : ClockInterp (Fin 2)} {x y : Fin 2}
    {m n d e : ℕ} (hcx : ((![2, 1] : Fin 2 → ℕ) x) = m)
    (hcy : ((![2, 1] : Fin 2 → ℕ) y) = n)
    (hxv : intvClass m (v.1 x) = .openIvl d)
    (hyv : intvClass n (v.1 y) = .openIvl e)
    (hv : Int.fract (v.1 x) ≤ Int.fract (v.1 y))
    (hw : ¬ Int.fract (w.1 x) ≤ Int.fract (w.1 y)) :
    ¬ regionEquiv (![2, 1] : Fin 2 → ℕ) v w := by
  intro h
  have hs := (regionEquiv_iff_sigEquiv _ _ _ _).mp h
  obtain ⟨-, hfr⟩ := hs
  have hx0 : intvClass ((![2, 1] : Fin 2 → ℕ) x) (v.1 x) = .openIvl d := by
    rw [hcx]; exact hxv
  have hy0 : intvClass ((![2, 1] : Fin 2 → ℕ) y) (v.1 y) = .openIvl e := by
    rw [hcy]; exact hyv
  have hiff := hfr x y d e hx0 hy0
  exact hw (hiff.mp hv)

/-- Both-open representatives separated by `≤`, false on the first. -/
theorem t2_ne_of_fract_neg {v w : ClockInterp (Fin 2)} {x y : Fin 2}
    {m n d e : ℕ} (hcx : ((![2, 1] : Fin 2 → ℕ) x) = m)
    (hcy : ((![2, 1] : Fin 2 → ℕ) y) = n)
    (hxv : intvClass m (v.1 x) = .openIvl d)
    (hyv : intvClass n (v.1 y) = .openIvl e)
    (hv : ¬ Int.fract (v.1 x) ≤ Int.fract (v.1 y))
    (hw : Int.fract (w.1 x) ≤ Int.fract (w.1 y)) :
    ¬ regionEquiv (![2, 1] : Fin 2 → ℕ) v w := by
  intro h
  have hs := (regionEquiv_iff_sigEquiv _ _ _ _).mp h
  obtain ⟨-, hfr⟩ := hs
  have hx0 : intvClass ((![2, 1] : Fin 2 → ℕ) x) (v.1 x) = .openIvl d := by
    rw [hcx]; exact hxv
  have hy0 : intvClass ((![2, 1] : Fin 2 → ℕ) y) (v.1 y) = .openIvl e := by
    rw [hcy]; exact hyv
  have hiff := hfr x y d e hx0 hy0
  exact hv (hiff.mpr hw)

/-- All class facts for the 28 representatives, as one conjunction. -/
theorem t2_cls_all :
    (intvClass 2 (t2_r00.1 0) = .atNat 0 ∧ intvClass 1 (t2_r00.1 1) = .atNat 0) ∧
    (intvClass 2 (t2_r01.1 0) = .atNat 0 ∧ intvClass 1 (t2_r01.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r02.1 0) = .atNat 0 ∧ intvClass 1 (t2_r02.1 1) = .atNat 1) ∧
    (intvClass 2 (t2_r03.1 0) = .atNat 0 ∧ intvClass 1 (t2_r03.1 1) = .above) ∧
    (intvClass 2 (t2_r04.1 0) = .openIvl 0 ∧ intvClass 1 (t2_r04.1 1) = .atNat 0) ∧
    (intvClass 2 (t2_r05.1 0) = .openIvl 0 ∧ intvClass 1 (t2_r05.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r06.1 0) = .openIvl 0 ∧ intvClass 1 (t2_r06.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r07.1 0) = .openIvl 0 ∧ intvClass 1 (t2_r07.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r08.1 0) = .openIvl 0 ∧ intvClass 1 (t2_r08.1 1) = .atNat 1) ∧
    (intvClass 2 (t2_r09.1 0) = .openIvl 0 ∧ intvClass 1 (t2_r09.1 1) = .above) ∧
    (intvClass 2 (t2_r10.1 0) = .atNat 1 ∧ intvClass 1 (t2_r10.1 1) = .atNat 0) ∧
    (intvClass 2 (t2_r11.1 0) = .atNat 1 ∧ intvClass 1 (t2_r11.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r12.1 0) = .atNat 1 ∧ intvClass 1 (t2_r12.1 1) = .atNat 1) ∧
    (intvClass 2 (t2_r13.1 0) = .atNat 1 ∧ intvClass 1 (t2_r13.1 1) = .above) ∧
    (intvClass 2 (t2_r14.1 0) = .openIvl 1 ∧ intvClass 1 (t2_r14.1 1) = .atNat 0) ∧
    (intvClass 2 (t2_r15.1 0) = .openIvl 1 ∧ intvClass 1 (t2_r15.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r16.1 0) = .openIvl 1 ∧ intvClass 1 (t2_r16.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r17.1 0) = .openIvl 1 ∧ intvClass 1 (t2_r17.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r18.1 0) = .openIvl 1 ∧ intvClass 1 (t2_r18.1 1) = .atNat 1) ∧
    (intvClass 2 (t2_r19.1 0) = .openIvl 1 ∧ intvClass 1 (t2_r19.1 1) = .above) ∧
    (intvClass 2 (t2_r20.1 0) = .atNat 2 ∧ intvClass 1 (t2_r20.1 1) = .atNat 0) ∧
    (intvClass 2 (t2_r21.1 0) = .atNat 2 ∧ intvClass 1 (t2_r21.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r22.1 0) = .atNat 2 ∧ intvClass 1 (t2_r22.1 1) = .atNat 1) ∧
    (intvClass 2 (t2_r23.1 0) = .atNat 2 ∧ intvClass 1 (t2_r23.1 1) = .above) ∧
    (intvClass 2 (t2_r24.1 0) = .above ∧ intvClass 1 (t2_r24.1 1) = .atNat 0) ∧
    (intvClass 2 (t2_r25.1 0) = .above ∧ intvClass 1 (t2_r25.1 1) = .openIvl 0) ∧
    (intvClass 2 (t2_r26.1 0) = .above ∧ intvClass 1 (t2_r26.1 1) = .atNat 1) ∧
    (intvClass 2 (t2_r27.1 0) = .above ∧ intvClass 1 (t2_r27.1 1) = .above) :=
  ⟨t2_r00_cls, t2_r01_cls, t2_r02_cls, t2_r03_cls,
    t2_r04_cls, t2_r05_cls, t2_r06_cls, t2_r07_cls, t2_r08_cls,
    t2_r09_cls, t2_r10_cls, t2_r11_cls, t2_r12_cls, t2_r13_cls,
    t2_r14_cls, t2_r15_cls, t2_r16_cls, t2_r17_cls, t2_r18_cls,
    t2_r19_cls, t2_r20_cls, t2_r21_cls, t2_r22_cls, t2_r23_cls,
    t2_r24_cls, t2_r25_cls, t2_r26_cls, t2_r27_cls⟩

/-- The 28 representatives are pairwise region-inequivalent. -/
theorem t2Reps_pairwise :
    t2Reps.Pairwise (fun v w => ¬ regionEquiv (![2, 1] : Fin 2 → ℕ) v w) := by
  unfold t2Reps
  repeat' (refine List.Pairwise.cons ?_ ?_)
  all_goals
    (first
      | exact List.Pairwise.nil
      | (intro x hx
         simp only [List.mem_cons, List.not_mem_nil] at hx
         repeat'
          (first
            | (rcases hx with rfl | hx)
            | exact t2_ne_of_cls t2_c0 (by
                simp only [t2_cls_all]
                decide)
            | exact t2_ne_of_cls t2_c1 (by
                simp only [t2_cls_all]
                decide)
            | exact t2_ne_of_fract_pos t2_c0 t2_c1 t2_r05_cls.1 t2_r05_cls.2
                (le_of_lt t2_r05_fract) (not_le.mpr t2_r07_fract)
            | exact t2_ne_of_fract_pos t2_c0 t2_c1 t2_r06_cls.1 t2_r06_cls.2
                t2_r06_fract.le (not_le.mpr t2_r07_fract)
            | exact t2_ne_of_fract_neg t2_c1 t2_c0 t2_r05_cls.2 t2_r05_cls.1
                (not_le.mpr t2_r05_fract) t2_r06_fract.symm.le
            | exact t2_ne_of_fract_pos t2_c0 t2_c1 t2_r15_cls.1 t2_r15_cls.2
                (le_of_lt t2_r15_fract) (not_le.mpr t2_r17_fract)
            | exact t2_ne_of_fract_pos t2_c0 t2_c1 t2_r16_cls.1 t2_r16_cls.2
                t2_r16_fract.le (not_le.mpr t2_r17_fract)
            | exact t2_ne_of_fract_neg t2_c1 t2_c0 t2_r15_cls.2 t2_r15_cls.1
                (not_le.mpr t2_r15_fract) t2_r16_fract.symm.le)))

/-- Canonical map from interpretations to regions at `![2, 1]`. -/
noncomputable def t2mk (v : ClockInterp (Fin 2)) :
    Region (Fin 2) (![2, 1] : Fin 2 → ℕ) :=
  Quotient.mk _ v

/-- The 28 representatives give 28 distinct regions. -/
theorem t2_regions_nodup : (t2Reps.map t2mk).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact t2Reps_pairwise.imp (fun hab hcon => hab (Quotient.exact hcon))

/-- Fractional-order agreement on both-open clocks. -/
def t2FractAgree (v w : ClockInterp (Fin 2)) : Prop :=
  ∀ d1 d2 : ℕ, intvClass 2 (v.1 0) = .openIvl d1 →
    intvClass 1 (v.1 1) = .openIvl d2 →
    (Int.fract (v.1 0) ≤ Int.fract (v.1 1) ↔
      Int.fract (w.1 0) ≤ Int.fract (w.1 1)) ∧
    (Int.fract (v.1 1) ≤ Int.fract (v.1 0) ↔
      Int.fract (w.1 1) ≤ Int.fract (w.1 0))

/-- Agreement lemma: matching classes plus matching fractional order
gives signature equivalence at `![2, 1]`. -/
theorem t2_sig_of_cls_fract (v w : ClockInterp (Fin 2))
    (h0 : intvClass 2 (v.1 0) = intvClass 2 (w.1 0))
    (h1 : intvClass 1 (v.1 1) = intvClass 1 (w.1 1))
    (hf : t2FractAgree v w) :
    sigEquiv (![2, 1] : Fin 2 → ℕ) v w := by
  constructor
  · rw [Fin.forall_fin_two]
    constructor
    · rw [t2_c0]
      exact h0
    · rw [t2_c1]
      exact h1
  · intro x y d1 d2 hx hy
    fin_cases x <;> fin_cases y
    · exact iff_of_true le_rfl le_rfl
    · have hx2 : intvClass 2 (v.1 0) = .openIvl d1 := by
        simpa using hx
      have hy2 : intvClass 1 (v.1 1) = .openIvl d2 := by
        simpa using hy
      exact (hf d1 d2 hx2 hy2).1
    · have hx2 : intvClass 1 (v.1 1) = .openIvl d1 := by
        simpa using hx
      have hy2 : intvClass 2 (v.1 0) = .openIvl d2 := by
        simpa using hy
      exact (hf d2 d1 hy2 hx2).2
    · exact iff_of_true le_rfl le_rfl

/-- Coverage witness from a representative with matching classes. -/
theorem t2_cover_of_rep (v w : ClockInterp (Fin 2)) (hmem : w ∈ t2Reps)
    (h0 : intvClass 2 (v.1 0) = intvClass 2 (w.1 0))
    (h1 : intvClass 1 (v.1 1) = intvClass 1 (w.1 1))
    (hf : t2FractAgree v w) :
    ∃ r ∈ t2Reps, regionEquiv (![2, 1] : Fin 2 → ℕ) v r :=
  ⟨w, hmem, (regionEquiv_iff_sigEquiv _ _ _ _).mpr
    (t2_sig_of_cls_fract v w h0 h1 hf)⟩

/-- Fractional agreement when both sides are ordered `(<)`. -/
theorem t2_fract_agree_lt (v w : ClockInterp (Fin 2))
    (hlt : Int.fract (v.1 0) < Int.fract (v.1 1))
    (hwl : Int.fract (w.1 0) < Int.fract (w.1 1)) :
    t2FractAgree v w := by
  intro _ _ _ _
  exact ⟨iff_of_true (le_of_lt hlt) (le_of_lt hwl),
    iff_of_false (not_le.mpr hlt) (not_le.mpr hwl)⟩

/-- Fractional agreement when both sides are equal. -/
theorem t2_fract_agree_eq (v w : ClockInterp (Fin 2))
    (heq : Int.fract (v.1 0) = Int.fract (v.1 1))
    (hwe : Int.fract (w.1 0) = Int.fract (w.1 1)) :
    t2FractAgree v w := by
  intro _ _ _ _
  exact ⟨iff_of_true (le_of_eq heq) (le_of_eq hwe),
    iff_of_true (le_of_eq heq.symm) (le_of_eq hwe.symm)⟩

/-- Fractional agreement when both sides are ordered `(>)`. -/
theorem t2_fract_agree_gt (v w : ClockInterp (Fin 2))
    (hgt : Int.fract (v.1 0) > Int.fract (v.1 1))
    (hwg : Int.fract (w.1 0) > Int.fract (w.1 1)) :
    t2FractAgree v w := by
  intro _ _ _ _
  exact ⟨iff_of_false (not_le.mpr hgt) (not_le.mpr hwg),
    iff_of_true (le_of_lt hgt) (le_of_lt hwg)⟩

/-- Clock-0 classes at ceiling 2. -/
theorem t2_cls0_cases (v : ClockInterp (Fin 2)) :
    intvClass 2 (v.1 0) = .atNat 0 ∨
      intvClass 2 (v.1 0) = .atNat 1 ∨
      intvClass 2 (v.1 0) = .atNat 2 ∨
      intvClass 2 (v.1 0) = .openIvl 0 ∨
      intvClass 2 (v.1 0) = .openIvl 1 ∨
      intvClass 2 (v.1 0) = .above := by
  obtain ⟨C, hC⟩ : ∃ C, intvClass 2 (v.1 0) = C := ⟨_, rfl⟩
  cases C with
  | atNat d =>
    have hd : d ≤ 2 := ((intvClass_atNat 2 d (v.1 0) (v.2 0)).mp hC).2
    interval_cases d
    · exact Or.inl hC
    · exact Or.inr (Or.inl hC)
    · exact Or.inr (Or.inr (Or.inl hC))
  | openIvl d =>
    have hd : d < 2 :=
      ((intvClass_openIvl 2 d (v.1 0) (v.2 0)).mp hC).2.2
    interval_cases d
    · exact Or.inr (Or.inr (Or.inr (Or.inl hC)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hC))))
  | above => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hC))))

/-- Clock-1 classes at ceiling 1. -/
theorem t2_cls1_cases (v : ClockInterp (Fin 2)) :
    intvClass 1 (v.1 1) = .atNat 0 ∨
      intvClass 1 (v.1 1) = .atNat 1 ∨
      intvClass 1 (v.1 1) = .openIvl 0 ∨
      intvClass 1 (v.1 1) = .above := by
  obtain ⟨C, hC⟩ : ∃ C, intvClass 1 (v.1 1) = C := ⟨_, rfl⟩
  cases C with
  | atNat e =>
    have he : e ≤ 1 := ((intvClass_atNat 1 e (v.1 1) (v.2 1)).mp hC).2
    interval_cases e
    · exact Or.inl hC
    · exact Or.inr (Or.inl hC)
  | openIvl e =>
    have he : e < 1 := ((intvClass_openIvl 1 e (v.1 1) (v.2 1)).mp hC).2.2
    interval_cases e
    · exact Or.inr (Or.inr (Or.inl hC))
  | above => exact Or.inr (Or.inr (Or.inr hC))

/-- Every interpretation matches one of the 28 representatives. -/
theorem t2_coverage (v : ClockInterp (Fin 2)) :
    ∃ r ∈ t2Reps, regionEquiv (![2, 1] : Fin 2 → ℕ) v r := by
  rcases t2_cls0_cases v with hC0 | hC0 | hC0 | hC0 | hC0 | hC0
  · rcases t2_cls1_cases v with hC1 | hC1 | hC1 | hC1
    · exact t2_cover_of_rep v t2_r00 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r02 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r01 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r03 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
  · rcases t2_cls1_cases v with hC1 | hC1 | hC1 | hC1
    · exact t2_cover_of_rep v t2_r10 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r12 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r11 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r13 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
  · rcases t2_cls1_cases v with hC1 | hC1 | hC1 | hC1
    · exact t2_cover_of_rep v t2_r20 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r22 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r21 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r23 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
  · rcases t2_cls1_cases v with hC1 | hC1 | hC1 | hC1
    · exact t2_cover_of_rep v t2_r04 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ _ hy; rw [hC1] at hy; simp at hy)
    · exact t2_cover_of_rep v t2_r08 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ _ hy; rw [hC1] at hy; simp at hy)
    · rcases lt_trichotomy (Int.fract (v.1 0)) (Int.fract (v.1 1)) with
        hlt | heq | hgt
      · exact t2_cover_of_rep v t2_r05 (by simp [t2Reps])
          (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
          (t2_fract_agree_lt v t2_r05 hlt t2_r05_fract)
      · exact t2_cover_of_rep v t2_r06 (by simp [t2Reps])
          (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
          (t2_fract_agree_eq v t2_r06 heq t2_r06_fract)
      · exact t2_cover_of_rep v t2_r07 (by simp [t2Reps])
          (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
          (t2_fract_agree_gt v t2_r07 hgt t2_r07_fract)
    · exact t2_cover_of_rep v t2_r09 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ _ hy; rw [hC1] at hy; simp at hy)
  · rcases t2_cls1_cases v with hC1 | hC1 | hC1 | hC1
    · exact t2_cover_of_rep v t2_r14 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ _ hy; rw [hC1] at hy; simp at hy)
    · exact t2_cover_of_rep v t2_r18 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ _ hy; rw [hC1] at hy; simp at hy)
    · rcases lt_trichotomy (Int.fract (v.1 0)) (Int.fract (v.1 1)) with
        hlt | heq | hgt
      · exact t2_cover_of_rep v t2_r15 (by simp [t2Reps])
          (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
          (t2_fract_agree_lt v t2_r15 hlt t2_r15_fract)
      · exact t2_cover_of_rep v t2_r16 (by simp [t2Reps])
          (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
          (t2_fract_agree_eq v t2_r16 heq t2_r16_fract)
      · exact t2_cover_of_rep v t2_r17 (by simp [t2Reps])
          (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
          (t2_fract_agree_gt v t2_r17 hgt t2_r17_fract)
    · exact t2_cover_of_rep v t2_r19 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ _ hy; rw [hC1] at hy; simp at hy)
  · rcases t2_cls1_cases v with hC1 | hC1 | hC1 | hC1
    · exact t2_cover_of_rep v t2_r24 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r26 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r25 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)
    · exact t2_cover_of_rep v t2_r27 (by simp [t2Reps])
        (by simp only [t2_cls_all, hC0]) (by simp only [t2_cls_all, hC1])
        (by intro _ _ hx _; rw [hC0] at hx; simp at hx)

/-- Finiteness of regions at `![2, 1]`, as an instance. -/
noncomputable instance t2_finite_regions :
    Finite (Region (Fin 2) (![2, 1] : Fin 2 → ℕ)) :=
  regions_finite (Fin 2) (![2, 1] : Fin 2 → ℕ)

/-- The regions at `![2, 1]` form a fintype. -/
noncomputable instance t2_fintype_regions :
    Fintype (Region (Fin 2) (![2, 1] : Fin 2 → ℕ)) :=
  Fintype.ofFinite _

/-- Exactly 28 regions at `X := Fin 2`, `c := ![2, 1]`. -/
theorem t2_card_regions_2_1 :
    Nat.card (Region (Fin 2) (![2, 1] : Fin 2 → ℕ)) = 28 := by
  classical
  have hlen : (t2Reps.map t2mk).length = 28 := by
    rw [List.length_map, t2Reps_length]
  have hmem : ∀ q : Region (Fin 2) (![2, 1] : Fin 2 → ℕ),
      q ∈ t2Reps.map t2mk := by
    intro q
    refine Quotient.inductionOn q ?_
    intro v
    obtain ⟨r, hr, heq⟩ := t2_coverage v
    have hqr : (Quotient.mk _ v : Region (Fin 2) (![2, 1] : Fin 2 → ℕ)) =
        Quotient.mk _ r := Quotient.sound heq
    rw [hqr]
    exact List.mem_map_of_mem (f := t2mk) hr
  have huniv : (t2Reps.map t2mk).toFinset = Finset.univ := by
    ext q
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    exact hmem q
  have hcard : (t2Reps.map t2mk).toFinset.card = 28 := by
    rw [List.toFinset_card_of_nodup t2_regions_nodup, hlen]
  rw [Nat.card_eq_fintype_card]
  change Finset.univ.card = 28
  rw [← huniv]
  exact hcard

/-- The exact count lies below the general index bound value `192`. -/
theorem t2_card_le_192 :
    Nat.card (Region (Fin 2) (![2, 1] : Fin 2 → ℕ)) ≤ 192 := by
  have h := (regions_finite_index (Fin 2) (![2, 1] : Fin 2 → ℕ)).2
  rwa [t3_fin_two_bound] at h

end Cslib.Timed
