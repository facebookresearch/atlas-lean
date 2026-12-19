/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Taut paths in a discrete corridor

On a nonuniform mesh, a path may bend upward only at the ceiling and downward only
at the floor. One such path exists on the entire sequence of vertices, without uniform
bounds on the corridor or a positive lower bound on the widths. On every finite stretch it
minimizes the sum of width times any convex function of slope, with the two ends
of that stretch fixed. Pinning a band to a singleton prescribes a waypoint.
-/

@[expose] public section

namespace MathlibExt.Analysis.Variational

open Finset

/-- Slope of the segment starting at vertex `i`, of horizontal width `w i`. -/
noncomputable def corridorSlope (w x : ℕ → ℝ) (i : ℕ) : ℝ := (x (i + 1) - x i) / w i

/-- A path between `L` and `U` whose strict increases of slope occur at the upper
wall and whose strict decreases of slope occur at the lower wall. -/
def TautCorridor (w L U x : ℕ → ℝ) : Prop :=
  (∀ i, L i ≤ x i ∧ x i ≤ U i) ∧ ∀ i,
    (corridorSlope w x i < corridorSlope w x (i + 1) → x (i + 1) = U (i + 1)) ∧
    (corridorSlope w x (i + 1) < corridorSlope w x i → x (i + 1) = L (i + 1))

variable {w L U x y : ℕ → ℝ}

/-- Every sequence of nonempty closed bounded bands on a positive mesh has a taut
path starting at any prescribed point of the first band. No condition at infinity
is imposed. -/
theorem exists_tautCorridor (hw : ∀ i, 0 < w i) (hLU : ∀ i, L i ≤ U i)
    {c : ℝ} (hc : L 0 ≤ c ∧ c ≤ U 0) : ∃ x, x 0 = c ∧ TautCorridor w L U x := by
  -- Interpolate from the two neighbours, then clip to the band.
  let avg (z : ℕ → ℝ) (i : ℕ) :=
    (z i * w (i + 1) + z (i + 2) * w i) / (w i + w (i + 1))
  let T (z : ℕ → ℝ) : ℕ → ℝ
    | 0 => c
    | i + 1 => max (L (i + 1)) (min (U (i + 1)) (avg z i))
  have box (z : ℕ → ℝ) (i : ℕ) : L i ≤ T z i ∧ T z i ≤ U i := by
    cases i with
    | zero => exact hc
    | succ i => exact ⟨le_max_left _ _, max_le (hLU _) (min_le_left _ _)⟩
  have mono : Monotone T := by
    intro z v hz i
    cases i with
    | zero => exact le_rfl
    | succ i =>
      exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
        (add_le_add (mul_le_mul_of_nonneg_right (hz i) (hw _).le)
          (mul_le_mul_of_nonneg_right (hz (i + 2)) (hw _).le))
        (add_pos (hw i) (hw (i + 1))).le))
  -- Supremize the paths lying below their own update, one coordinate at a time.
  let S (i : ℕ) := {r : ℝ | ∃ z, z ≤ T z ∧ z i = r}
  let z (i : ℕ) := sSup (S i)
  have below (v : ℕ → ℝ) (hv : v ≤ T v) : v ≤ z := by
    intro i
    have bounded : BddAbove (S i) := by
      refine ⟨U i, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (hu i).trans (box u i).2
    exact le_csSup bounded ⟨v, hv, rfl⟩
  have lift : z ≤ T z := by
    intro i
    apply csSup_le (s := S i) ⟨L i, L, fun j => (box L j).1, rfl⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (hv i).trans (mono (below v hv) i)
  have fixed : z = T z := le_antisymm lift (below (T z) (mono lift))
  refine ⟨z, congrFun fixed 0, fun i => ?_, fun i => ?_⟩
  · rw [congrFun fixed i]
    exact box z i
  have e : z (i + 1) = max (L (i + 1)) (min (U (i + 1)) (avg z i)) :=
    congrFun fixed (i + 1)
  have bounds : L (i + 1) ≤ z (i + 1) ∧ z (i + 1) ≤ U (i + 1) := by
    rw [congrFun fixed (i + 1)]
    exact box z _
  constructor
  · intro h
    have h' := (div_lt_div_iff₀ (hw i) (hw (i + 1))).mp h
    have up : z (i + 1) < avg z i := by
      apply (lt_div_iff₀ (add_pos (hw i) (hw (i + 1)))).mpr
      linarith only [h']
    apply le_antisymm bounds.2
    by_contra! hU
    exact (ne_of_lt ((lt_min hU up).trans_le (le_max_right _ _))) e
  · intro h
    have h' := (div_lt_div_iff₀ (hw (i + 1)) (hw i)).mp h
    have down : avg z i < z (i + 1) := by
      apply (div_lt_iff₀ (add_pos (hw i) (hw (i + 1)))).mpr
      linarith only [h']
    apply le_antisymm _ bounds.1
    by_contra! hL
    exact (ne_of_lt (max_lt hL ((min_le_right _ _).trans_lt down))) e.symm

private theorem supporting {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ) :
    ∃ p : ℝ → ℝ, Monotone p ∧ ∀ a b, p a * (b - a) ≤ φ b - φ a := by
  let S (a : ℝ) := {r : ℝ | ∃ t < a, (φ a - φ t) / (a - t) = r}
  let p (a : ℝ) := sSup (S a)
  have upper {a b : ℝ} (h : a < b) : (φ b - φ a) / (b - a) ∈ upperBounds (S a) := by
    rintro _ ⟨t, ht, rfl⟩
    exact hφ.slope_mono_adjacent (Set.mem_univ t) (Set.mem_univ b) ht h
  have right {a b : ℝ} (h : a < b) : p a ≤ (φ b - φ a) / (b - a) :=
    csSup_le ⟨_, a - 1, by linarith, rfl⟩ (upper h)
  have left {a b : ℝ} (h : a < b) : (φ b - φ a) / (b - a) ≤ p b :=
    le_csSup ⟨_, upper (show b < b + 1 by linarith)⟩ ⟨a, h, rfl⟩
  refine ⟨p, ?_, ?_⟩
  · intro a b h
    rcases h.eq_or_lt with rfl | ht
    · exact le_rfl
    · exact (right ht).trans (left ht)
  · intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · exact (le_div_iff₀ (sub_pos.mpr h)).mp (right h)
    · simp
    · linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp (left h)]

-- A monotone price on each slope yields a telescoping lower bound. At an
-- interior vertex, switching to the next price cannot increase the product
-- with the competitor's signed height difference, by the contact rules.
private theorem comparison (hw : ∀ i, 0 < w i) (hx : TautCorridor w L U x)
    (m n : ℕ) (hy : ∀ j ≤ n, L (m + j) ≤ y (m + j) ∧ y (m + j) ≤ U (m + j))
    (h₀ : y m = x m) (h₁ : y (m + n) = x (m + n)) {p : ℝ → ℝ} (hp : Monotone p) :
    0 ≤ ∑ i ∈ range n, w (m + i) * (p (corridorSlope w x (m + i)) *
      (corridorSlope w y (m + i) - corridorSlope w x (m + i))) := by
  let d (k : ℕ) := y k - x k
  let q (k : ℕ) := p (corridorSlope w x k)
  let v (i : ℕ) := q (m + i) * d (m + i)
  have switch (k : ℕ) (hk : L (k + 1) ≤ y (k + 1) ∧ y (k + 1) ≤ U (k + 1)) :
      q (k + 1) * d (k + 1) ≤ q k * d (k + 1) := by
    rcases lt_trichotomy (corridorSlope w x k) (corridorSlope w x (k + 1)) with h | h | h
    · exact mul_le_mul_of_nonpos_right (hp h.le)
        (sub_nonpos.mpr (hk.2.trans_eq ((hx.2 k).1 h).symm))
    · unfold q
      rw [h]
    · exact mul_le_mul_of_nonneg_right (hp h.le)
        (sub_nonneg.mpr (((hx.2 k).2 h).trans_le hk.1))
  calc
    0 = ∑ i ∈ range n, (v (i + 1) - v i) := by rw [sum_range_sub]; simp [v, d, h₁, h₀]
    _ ≤ _ := by
      refine sum_le_sum fun i hi => ?_
      let k := m + i
      have hs := switch k (hy (i + 1) (mem_range.mp hi))
      change q (k + 1) * d (k + 1) - q k * d k ≤
        w k * (q k * (corridorSlope w y k - corridorSlope w x k))
      rw [mul_left_comm (w k) (q k), mul_sub (w k), corridorSlope, corridorSlope,
        mul_div_cancel₀ _ (hw k).ne', mul_div_cancel₀ _ (hw k).ne']
      unfold d at hs ⊢
      linarith only [hs]

/-- On any finite stretch of a taut path, every convex function of slope has least
width-weighted sum among paths in the corridor with those two endpoint values.
The path is chosen independently of both the stretch and the convex function. -/
theorem tautCorridor_minimizes (hw : ∀ i, 0 < w i) (hx : TautCorridor w L U x)
    (m n : ℕ) (hy : ∀ j ≤ n, L (m + j) ≤ y (m + j) ∧ y (m + j) ≤ U (m + j))
    (h₀ : y m = x m) (h₁ : y (m + n) = x (m + n)) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) :
    ∑ i ∈ range n, w (m + i) * φ (corridorSlope w x (m + i)) ≤
      ∑ i ∈ range n, w (m + i) * φ (corridorSlope w y (m + i)) := by
  obtain ⟨p, hp, h⟩ := supporting hφ
  apply sub_nonneg.mp
  rw [← sum_sub_distrib]
  refine (comparison hw hx m n hy h₀ h₁ hp).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub]
  exact mul_le_mul_of_nonneg_left (h _ _) (hw _).le

/-- For squared slopes the excess over the minimum dominates the full weighted
squared distance between the two slope vectors. -/
theorem tautCorridor_energy_gap (hw : ∀ i, 0 < w i) (hx : TautCorridor w L U x)
    (m n : ℕ) (hy : ∀ j ≤ n, L (m + j) ≤ y (m + j) ∧ y (m + j) ≤ U (m + j))
    (h₀ : y m = x m) (h₁ : y (m + n) = x (m + n)) :
    ∑ i ∈ range n, w (m + i) * (corridorSlope w y (m + i) - corridorSlope w x (m + i)) ^ 2 ≤
      (∑ i ∈ range n, w (m + i) * (corridorSlope w y (m + i)) ^ 2) -
      ∑ i ∈ range n, w (m + i) * (corridorSlope w x (m + i)) ^ 2 := by
  apply sub_nonneg.mp
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine (comparison hw hx m n hy h₀ h₁ (p := fun a => 2 * a)
    (fun _ _ h => mul_le_mul_of_nonneg_left h (by norm_num))).trans_eq ?_
  exact sum_congr rfl fun _ _ => by ring

end MathlibExt.Analysis.Variational
