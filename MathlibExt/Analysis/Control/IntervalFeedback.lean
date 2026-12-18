/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Scalar feedback and pairs of future deadlines

At time `i` a rule chooses a nominal next state between `x + a i` and `x + b i`.
Only then is a disturbance between `p i` and `q i` added. We ask whether one rule can
keep the state inside all the prescribed intervals, starting from a given point.

A lower deadline is tested against the smallest disturbances and an upper deadline
against the largest ones. From the same current state the rule must make a single
choice that can handle both continuations, even when the two deadlines differ.
-/

public section

namespace MathlibExt.Analysis.Control

open Finset

private theorem drift (x B : ℕ → ℝ) (i : ℕ)
    (h : ∀ n ≥ i, x (n + 1) - B (n + 1) ≤ x n - B n) :
    ∀ j ≥ i, x j - B j ≤ x i - B i := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => exact (h j hj).trans ih

/-- For a scalar state starting at `c`, suppose the allowed control increments `[a i, b i]`
and disturbances `[p i, q i]` are nonempty at each time. A single time-dependent state
feedback rule, choosing the nominal next state before the disturbance, keeps the state in
`[L i, U i]` at every natural time for every disturbance sequence if and only if the
initial state meets all propagated bounds and each pair of future lower and upper deadlines
allows a common decision. Here `A` accumulates `a + q` and `B` accumulates `b + p`, each
strictly before the indicated time. The rule obeys the increment limits at every state. -/
theorem exists_interval_feedback_iff (c : ℝ) (a b p q L U : ℕ → ℝ)
    (hab : ∀ i, a i ≤ b i) (hpq : ∀ i, p i ≤ q i) :
    (∃ F : ℕ → ℝ → ℝ, (∀ i y, y + a i ≤ F i y ∧ F i y ≤ y + b i) ∧
      ∀ w : ℕ → ℝ, (∀ i, p i ≤ w i ∧ w i ≤ q i) →
        ∃ x : ℕ → ℝ, x 0 = c ∧ (∀ i, x (i + 1) = F i (x i) + w i) ∧
          ∀ i, L i ≤ x i ∧ x i ≤ U i) ↔
    let A := fun n => ∑ i ∈ range n, (a i + q i)
    let B := fun n => ∑ i ∈ range n, (b i + p i)
    (∀ j, L j - B j ≤ c ∧ c ≤ U j - A j) ∧
      ∀ i j k : ℕ, i < j → i < k →
        L j - B j + B i + b i ≤ U k - A k + A i + a i := by
  let A := fun n => ∑ i ∈ range n, (a i + q i)
  let B := fun n => ∑ i ∈ range n, (b i + p i)
  have hA (i : ℕ) : A (i + 1) = A i + (a i + q i) := sum_range_succ _ _
  have hB (i : ℕ) : B (i + 1) = B i + (b i + p i) := sum_range_succ _ _
  have hA0 : A 0 = 0 := by simp [A]
  have hB0 : B 0 = 0 := by simp [B]
  constructor
  · rintro ⟨F, hF, safe⟩
    obtain ⟨x, hx, ex, sx⟩ := safe p (fun i => ⟨le_rfl, hpq i⟩)
    have low (i j : ℕ) (hij : i ≤ j) : L j - B j ≤ x i - B i := by
      have h := drift x B i (fun n _ => by linarith only [ex n, hB n, (hF n (x n)).2]) j hij
      linarith only [h, (sx j).1]
    have high (y : ℕ → ℝ) (i : ℕ) (ey : ∀ n ≥ i, y (n + 1) = F n (y n) + q n)
        (sy : ∀ n, L n ≤ y n ∧ y n ≤ U n) (k : ℕ) (hik : i ≤ k) :
        y i - A i ≤ U k - A k := by
      have h := drift A y i (fun n hn => by linarith only [hA n, ey n hn, (hF n (y n)).1]) k hik
      linarith only [h, (sy k).2]
    constructor
    · obtain ⟨y, hy, ey, sy⟩ := safe q (fun i => ⟨hpq i, le_rfl⟩)
      intro j
      exact ⟨by simpa only [hx, hB0, sub_zero] using low 0 j (Nat.zero_le _),
        by simpa only [hy, hA0, sub_zero] using high y 0 (fun n _ => ey n) sy j (Nat.zero_le _)⟩
    · intro i j k hij hik
      -- Switch the disturbance only after the decision at time i has been determined.
      let w (n : ℕ) := if n < i then p n else q n
      obtain ⟨y, hy, ey, sy⟩ := safe w (fun n => by unfold w; split <;> simp [hpq n])
      have same (n : ℕ) (hn : n ≤ i) : y n = x n := by
        induction n with
        | zero => exact hy.trans hx.symm
        | succ n ih =>
          rw [ey, ex, ih (by omega), show w n = p n from ite_eq_left (by omega)]
      have tail (n : ℕ) (hn : i ≤ n) : y (n + 1) = F n (y n) + q n := by
        rw [ey, show w n = q n from ite_eq_right (not_lt.mpr hn)]
      have hs := tail i le_rfl
      rw [same i le_rfl] at hs
      have hu := high y (i + 1) (fun n hn => tail n (by omega)) sy k hik
      linarith only [low (i + 1) j hij, hu, hs, ex i, hA i, hB i]
  · rintro ⟨init, pair⟩
    let S (i : ℕ) := {r : ℝ | ∃ j > i, r = L j - B j + B i + b i}
    have ne (i : ℕ) : (S i).Nonempty := ⟨_, i + 1, Nat.lt_succ_self _, rfl⟩
    have cap (i k : ℕ) (hk : i < k) : U k - A k + A i + a i ∈ upperBounds (S i) := by
      rintro _ ⟨j, hj, rfl⟩
      exact pair i j k hj hk
    let F (i : ℕ) (y : ℝ) := max (y + a i) (min (y + b i) (sSup (S i)))
    refine ⟨F, fun i y => ⟨le_max_left _ _, max_le (by linarith [hab i]) (min_le_left _ _)⟩, ?_⟩
    intro w hw
    let x : ℕ → ℝ := Nat.rec c (fun i y => F i y + w i)
    have ex (i : ℕ) : x (i + 1) = F i (x i) + w i := rfl
    refine ⟨x, rfl, ex, fun i => ?_⟩
    have inv (n : ℕ) : ∀ j ≥ n, L j - B j ≤ x n - B n ∧ x n - A n ≤ U j - A j := by
      induction n with
      | zero =>
        intro j _
        simpa only [show x 0 = c from rfl, hA0, hB0, sub_zero] using init j
      | succ n ih =>
        intro j hj
        have hv := ih j (by omega)
        have top := cap n j hj
        have hl : L j - B j + B n + b n ≤ F n (x n) := by
          apply le_max_of_le_right
          exact le_min (by linarith only [hv.1]) (le_csSup ⟨_, top⟩ ⟨j, hj, rfl⟩)
        have hu : F n (x n) ≤ U j - A j + A n + a n :=
          max_le (by linarith only [hv.2]) ((min_le_right _ _).trans (csSup_le (ne n) top))
        rw [ex, hA, hB]
        constructor <;> linarith only [hl, hu, (hw n).1, (hw n).2]
    exact ⟨by linarith only [(inv i i le_rfl).1], by linarith only [(inv i i le_rfl).2]⟩

end MathlibExt.Analysis.Control
