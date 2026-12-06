/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A perceptron mistake bound

Novikoff's perceptron convergence bound, with features mapped through a linear isometry `M`.
Suppose the iterates `u` start at `0` and update `u (n+1) = u n + y n • M (ψ n)` on each of `m`
mistakes (`y n ⟪u n, M (ψ n)⟫ ≤ 0`), with labels `y n = ±1`, `‖ψ n‖ ≤ R`, and a separator `w`
with positive margin `ε > 0` satisfying `ε ≤ y n ⟪w, M (ψ n)⟫` and `‖w‖ ≤ W`. Then `m ε² ≤ W² R²`: `⟪w, u m⟫ ≥ m ε` grows
linearly while `‖u m‖² ≤ m R²` grows at most linearly.
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace InnerProductSpace

/-- **Perceptron mistake bound** (Novikoff): `m` mistakes with positive margin `ε > 0`, feature norms
at most `R` and separator norm at most `W` force `m ε² ≤ W² R²`. -/
theorem perceptron_mistake_bound
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (m : ℕ) (ε R W : ℝ)
    (hε : ε > 0) (hR : 0 ≤ R) (hW : 0 ≤ W)
    (ψ : ℕ → V) (y : ℕ → ℝ) (M : V →ₗᵢ[ℝ] V)
    (w : V) (u : ℕ → V)
    (hu0 : u 0 = 0)
    (hupdate : ∀ n, m > n → u (n + 1) = u n + (y n) • M (ψ n))
    (hlabel : ∀ n, m > n → (y n) ^ 2 = 1)
    (hbound : ∀ n, m > n → ‖ψ n‖ ≤ R)
    (hmargin : ∀ n, m > n → ε ≤ y n * inner ℝ w (M (ψ n)))
    (hmistake : ∀ n, m > n → y n * inner ℝ (u n) (M (ψ n)) ≤ 0)
    (hw : ‖w‖ ≤ W) :
    (m : ℝ) * ε ^ 2 ≤ W ^ 2 * R ^ 2 := by
  have hprogress : ∀ k : ℕ, k ≤ m →
      (k : ℝ) * ε ≤ inner ℝ w (u k) := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp [hu0]
    | succ k ih =>
        intro hk
        have hkm : m > k := Nat.lt_of_succ_le hk
        have hki : k ≤ m := Nat.le_of_lt hkm
        have hi := ih hki
        have hmarg := hmargin k hkm
        rw [hupdate k hkm]
        simp only [Nat.cast_add, Nat.cast_one, inner_add_right,
          real_inner_smul_right]
        nlinarith
  have henergy : ∀ k : ℕ, k ≤ m →
      inner ℝ (u k) (u k) ≤ (k : ℝ) * R ^ 2 := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp [hu0]
    | succ k ih =>
        intro hk
        have hkm : m > k := Nat.lt_of_succ_le hk
        have hki : k ≤ m := Nat.le_of_lt hkm
        have hih := ih hki
        have hxnorm : ‖M (ψ k)‖ ≤ R := by
          calc
            ‖M (ψ k)‖ = ‖ψ k‖ := M.norm_map (ψ k)
            _ ≤ R := hbound k hkm
        have hfactor :
            0 ≤ (R - ‖M (ψ k)‖) * (R + ‖M (ψ k)‖) :=
          mul_nonneg (sub_nonneg.mpr hxnorm)
            (add_nonneg hR (norm_nonneg (M (ψ k))))
        have hxnormsq : ‖M (ψ k)‖ ^ 2 ≤ R ^ 2 := by
          nlinarith
        have hxinner : inner ℝ (M (ψ k)) (M (ψ k)) ≤ R ^ 2 := by
          rw [real_inner_self_eq_norm_sq]
          exact hxnormsq
        have hexpand :
            inner ℝ (u k + (y k) • M (ψ k))
                (u k + (y k) • M (ψ k)) =
              inner ℝ (u k) (u k) +
                2 * y k * inner ℝ (u k) (M (ψ k)) +
                (y k) ^ 2 * inner ℝ (M (ψ k)) (M (ψ k)) := by
          simp only [inner_add_left, inner_add_right,
            real_inner_smul_left, real_inner_smul_right]
          rw [real_inner_comm (M (ψ k)) (u k)]
          ring
        have hstep :
            inner ℝ (u k + (y k) • M (ψ k))
                (u k + (y k) • M (ψ k))
              ≤ inner ℝ (u k) (u k) + R ^ 2 := by
          rw [hexpand, hlabel k hkm]
          simp only [one_mul]
          nlinarith [hxinner, hmistake k hkm]
        rw [hupdate k hkm]
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith
  have hp :
      (m : ℝ) * ε ≤ inner ℝ w (u m) :=
    hprogress m le_rfl
  have hu_sq :
      ‖u m‖ ^ 2 ≤ (m : ℝ) * R ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq] using henergy m le_rfl
  have hc :
      |inner ℝ w (u m)| ≤ ‖w‖ * ‖u m‖ :=
    abs_real_inner_le_norm w (u m)
  have hp_norm :
      inner ℝ w (u m) ≤ ‖w‖ * ‖u m‖ :=
    le_trans (le_abs_self (inner ℝ w (u m))) hc
  have hpW :
      inner ℝ w (u m) ≤ W * ‖u m‖ :=
    le_trans hp_norm
      (mul_le_mul_of_nonneg_right hw (norm_nonneg (u m)))
  have ha : 0 ≤ (m : ℝ) := by
    positivity
  have hl : 0 ≤ (m : ℝ) * ε :=
    mul_nonneg ha (le_of_lt hε)
  have hp0 : 0 ≤ inner ℝ w (u m) :=
    le_trans hl hp
  have hq0 : 0 ≤ W * ‖u m‖ :=
    mul_nonneg hW (norm_nonneg (u m))
  have hsq1 :
      ((m : ℝ) * ε) ^ 2 ≤ (inner ℝ w (u m)) ^ 2 := by
    have hfac :
        0 ≤ (inner ℝ w (u m) - (m : ℝ) * ε) *
          (inner ℝ w (u m) + (m : ℝ) * ε) :=
      mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hp0 hl)
    nlinarith
  have hsq2 :
      (inner ℝ w (u m)) ^ 2 ≤ (W * ‖u m‖) ^ 2 := by
    have hfac :
        0 ≤ (W * ‖u m‖ - inner ℝ w (u m)) *
          (W * ‖u m‖ + inner ℝ w (u m)) :=
      mul_nonneg (sub_nonneg.mpr hpW) (add_nonneg hq0 hp0)
    nlinarith
  have hupper :
      (W * ‖u m‖) ^ 2 ≤ W ^ 2 * ((m : ℝ) * R ^ 2) := by
    calc
      (W * ‖u m‖) ^ 2 = W ^ 2 * ‖u m‖ ^ 2 := by ring
      _ ≤ W ^ 2 * ((m : ℝ) * R ^ 2) :=
        mul_le_mul_of_nonneg_left hu_sq (sq_nonneg W)
  have hcancel :
      (m : ℝ) * ((m : ℝ) * ε ^ 2)
        ≤ (m : ℝ) * (W ^ 2 * R ^ 2) := by
    calc
      (m : ℝ) * ((m : ℝ) * ε ^ 2) =
          ((m : ℝ) * ε) ^ 2 := by ring
      _ ≤ (inner ℝ w (u m)) ^ 2 := hsq1
      _ ≤ (W * ‖u m‖) ^ 2 := hsq2
      _ ≤ W ^ 2 * ((m : ℝ) * R ^ 2) := hupper
      _ = (m : ℝ) * (W ^ 2 * R ^ 2) := by ring
  by_cases hm : m = 0
  · subst m
    simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (sq_nonneg W) (sq_nonneg R)
  · have hmnat : m > 0 := Nat.pos_of_ne_zero hm
    have hmpos : (m : ℝ) > 0 := by
      exact_mod_cast hmnat
    apply le_of_not_gt
    intro hstrict
    have hstrict' :
        (m : ℝ) * (W ^ 2 * R ^ 2) <
          (m : ℝ) * ((m : ℝ) * ε ^ 2) :=
      mul_lt_mul_of_pos_left hstrict hmpos
    exact (not_lt_of_ge hcancel) hstrict'

end InnerProductSpace
