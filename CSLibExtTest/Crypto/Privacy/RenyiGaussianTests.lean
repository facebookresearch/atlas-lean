/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Privacy.RenyiGaussian

/-!
# Tests for Rényi differential privacy of the Gaussian mechanism

* Numeric instances at order `2`: the identity query with `σ = 2`, a query of sensitivity `3`,
  and the least budget, which shows the bound is attained.
* Mironov's Corollary 3 as stated (sensitivity `1`), and the variance form `α Δ² / (2 v)`.
* Boundaries: orders `1` and `1 / 2`, a negative budget, zero noise, zero sensitivity, and no
  neighbours; monotonicity of the budget.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace CSLibExtTest.Crypto.Privacy.RenyiGaussianTests

open Cslib.Crypto.Privacy MathlibExt.InformationTheory.RenyiDivergence

/-- Identity query, neighbours at distance at most `1`, `σ = 2`, order `2`:
`2 · 1² / (2 · 2²) = 1 / 4`. -/
example :
    RenyiDifferentiallyPrivate (fun x y : ℝ ↦ |x - y| ≤ 1) (fun x ↦ gaussianReal x 4) 2
      (1 / 4) := by
  have h := gaussianMechanism_renyiDifferentiallyPrivate (f := fun x : ℝ ↦ x)
    (Adj := fun x y : ℝ ↦ |x - y| ≤ 1) (Δ := 1) (σ := 2) (α := 2) (by norm_num) (by norm_num)
    (fun _ _ h ↦ h)
  have hv : ((2 : ℝ) ^ 2).toNNReal = 4 := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]
    norm_num
  rw [hv] at h
  convert h using 1
  norm_num

/-- The budget `1 / 4` is the least at order `2`: the neighbours `0` and `1` have divergence
exactly `1 / 4`, so the bound `1 / 5` fails. -/
example :
    ¬ RenyiDifferentiallyPrivate (fun x y : ℝ ↦ |x - y| ≤ 1) (fun x ↦ gaussianReal x 4) 2
      (1 / 5) := by
  intro h
  have h01 := h.2.2 (x := 0) (y := 1) (by norm_num)
  rw [renyiDiv_gaussianReal 0 1 (by norm_num) (by norm_num), EReal.coe_le_coe_iff] at h01
  norm_num at h01

/-- A query of sensitivity `3`, `x ↦ 3 x`, with `σ = 3`, order `2`: `2 · 3² / (2 · 3²) = 1`. -/
example :
    RenyiDifferentiallyPrivate (fun x y : ℝ ↦ |x - y| ≤ 1) (fun x ↦ gaussianReal (3 * x) 9) 2
      1 := by
  have h := gaussianMechanism_renyiDifferentiallyPrivate (f := fun x : ℝ ↦ 3 * x)
    (Adj := fun x y : ℝ ↦ |x - y| ≤ 1) (Δ := 3) (σ := 3) (α := 2) (by norm_num) (by norm_num)
    (fun x y h ↦ by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith)
  have hv : ((3 : ℝ) ^ 2).toNNReal = 9 := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (by positivity)]
    norm_num
  rw [hv] at h
  convert h using 1
  norm_num

/-- Mironov's Corollary 3 as stated: sensitivity `1` gives `(α, α / (2 σ²))`-RDP. -/
example {X : Type*} {Adj : X → X → Prop} {f : X → ℝ} {σ α : ℝ} (hσ : σ ≠ 0) (hα : 1 < α)
    (hf : ∀ ⦃x y⦄, Adj x y → |f x - f y| ≤ 1) :
    RenyiDifferentiallyPrivate Adj (fun x ↦ gaussianReal (f x) (σ ^ 2).toNNReal) α
      (α / (2 * σ ^ 2)) := by
  simpa using gaussianMechanism_renyiDifferentiallyPrivate hσ hα hf

/-- Variance form: for a variance `v ≠ 0`, the budget is `α Δ² / (2 v)`. -/
example {X : Type*} {Adj : X → X → Prop} {f : X → ℝ} {Δ α : ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (hα : 1 < α) (hf : ∀ ⦃x y⦄, Adj x y → |f x - f y| ≤ Δ) :
    RenyiDifferentiallyPrivate Adj (fun x ↦ gaussianReal (f x) v) α (α * Δ ^ 2 / (2 * v)) := by
  have hσ : √(v : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
  have h := gaussianMechanism_renyiDifferentiallyPrivate hσ hα hf
  rwa [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe] at h

/-- Orders `1` and `1 / 2` are outside the definition, whatever the mechanism. -/
example {X Ω : Type*} [MeasurableSpace Ω] (Adj : X → X → Prop) (M : X → Measure Ω) (ε : ℝ) :
    ¬ RenyiDifferentiallyPrivate Adj M 1 ε ∧ ¬ RenyiDifferentiallyPrivate Adj M (1 / 2) ε :=
  ⟨fun h ↦ lt_irrefl _ h.2.1, fun h ↦ by linarith [h.2.1]⟩

/-- A negative budget is never a budget. -/
example {X Ω : Type*} [MeasurableSpace Ω] (Adj : X → X → Prop) (M : X → Measure Ω) (α : ℝ) :
    ¬ RenyiDifferentiallyPrivate Adj M α (-1) :=
  fun h ↦ by linarith [h.1]

/-- Zero noise: point masses at different points have divergence `⊤`, while the formula gives
`2 · 1² / (2 · 0²) = 0` (Lean's `x / 0 = 0`), so `hσ` cannot be dropped. -/
example :
    ¬ RenyiDifferentiallyPrivate (fun x y : ℝ ↦ |x - y| ≤ 1)
      (fun x ↦ gaussianReal x ((0 : ℝ) ^ 2).toNNReal) 2 (2 * 1 ^ 2 / (2 * 0 ^ 2)) := by
  intro h
  have h01 := h.2.2 (x := 0) (y := 1) (by norm_num)
  have hz : ((0 : ℝ) ^ 2).toNNReal = 0 := by norm_num
  have hac : ¬ Measure.dirac (0 : ℝ) ≪ Measure.dirac 1 := by
    intro hac
    have h1 := hac (show Measure.dirac (1 : ℝ) {0} = 0 by simp)
    simp at h1
  simp only [hz, gaussianReal_zero_var] at h01
  rw [renyiDiv_of_not_ac hac] at h01
  exact EReal.coe_ne_top _ (top_le_iff.mp h01)

/-- Zero sensitivity: a constant query on all pairs of `Bool` gets the budget `0`. -/
example : RenyiDifferentiallyPrivate (fun _ _ : Bool ↦ True) (fun _ ↦ gaussianReal 3 1) 2 0 := by
  simpa using gaussianMechanism_renyiDifferentiallyPrivate (f := fun _ : Bool ↦ (3 : ℝ))
    (Adj := fun _ _ ↦ True) (Δ := 0) (σ := 1) (α := 2) one_ne_zero (by norm_num) (by simp)

/-- With no neighbours the definition asserts only `0 ≤ ε` and `1 < α`. -/
example {X Ω : Type*} [MeasurableSpace Ω] (M : X → Measure Ω) (α ε : ℝ) :
    RenyiDifferentiallyPrivate (fun _ _ : X ↦ False) M α ε ↔ 0 ≤ ε ∧ 1 < α := by
  simp [RenyiDifferentiallyPrivate]

/-- Monotonicity: the identity query with `σ = 2` is also `(2, 1)`-RDP. -/
example :
    RenyiDifferentiallyPrivate (fun x y : ℝ ↦ |x - y| ≤ 1)
      (fun x ↦ gaussianReal x ((2 : ℝ) ^ 2).toNNReal) 2 1 :=
  (gaussianMechanism_renyiDifferentiallyPrivate (f := fun x : ℝ ↦ x)
    (Adj := fun x y : ℝ ↦ |x - y| ≤ 1) (Δ := 1) (σ := 2) (α := 2) (by norm_num) (by norm_num)
    (fun _ _ h ↦ h)).mono (by norm_num)

end CSLibExtTest.Crypto.Privacy.RenyiGaussianTests
