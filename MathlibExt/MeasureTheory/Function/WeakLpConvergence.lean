/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Weak convergence expressed by integral pairings

Real weak `L²` and weak-* `L∞` convergence, expressed directly on function representatives
with their `MemLp` hypotheses. A uniform bound on the `L∞` sequence allows the test function
to converge strongly in `L¹` instead of being fixed.
-/

@[expose] public section

namespace MathlibExt.MeasureTheory

open _root_.MeasureTheory Filter
open scoped ENNReal Topology

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Weak convergence in real `L²(μ)`, with actual `L²` representatives at every index and at
 the limit. -/
structure WeakL2Convergence (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ) : Prop where
  seq_mem : ∀ n, MemLp (f n) 2 μ
  limit_mem : MemLp g 2 μ
  pairing : ∀ v : α → ℝ, MemLp v 2 μ →
    Tendsto (fun n ↦ ∫ x, f n x * v x ∂μ) atTop (𝓝 (∫ x, g x * v x ∂μ))

/-- A constant sequence of `L²` functions converges weakly to that function. -/
theorem WeakL2Convergence.const {g : α → ℝ} (hg : MemLp g 2 μ) :
    WeakL2Convergence μ (fun _ ↦ g) g :=
  ⟨fun _ ↦ hg, hg, fun _ _ ↦ tendsto_const_nhds⟩

/-- Weak `L²` convergence is preserved along a strictly increasing subsequence. -/
theorem WeakL2Convergence.subsequence {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : WeakL2Convergence μ f g) {r : ℕ → ℕ} (hr : StrictMono r) :
    WeakL2Convergence μ (fun n ↦ f (r n)) g :=
  ⟨fun n ↦ h.seq_mem (r n), h.limit_mem, fun v hv ↦
    (h.pairing v hv).comp hr.tendsto_atTop⟩

/-- Weak-* convergence of real `L∞(μ)` functions tested against every `L¹(μ)` function. -/
structure WeakStarLInfConvergence (μ : Measure α) (f : ℕ → α → ℝ) (g : α → ℝ) : Prop where
  seq_mem : ∀ n, MemLp (f n) ⊤ μ
  limit_mem : MemLp g ⊤ μ
  pairing : ∀ v : α → ℝ, MemLp v 1 μ →
    Tendsto (fun n ↦ ∫ x, f n x * v x ∂μ) atTop (𝓝 (∫ x, g x * v x ∂μ))

/-- Weak-* convergence in `L∞` is preserved along a strictly increasing subsequence. -/
theorem WeakStarLInfConvergence.subsequence {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : WeakStarLInfConvergence μ f g) {r : ℕ → ℕ} (hr : StrictMono r) :
    WeakStarLInfConvergence μ (fun n ↦ f (r n)) g :=
  ⟨fun n ↦ h.seq_mem (r n), h.limit_mem, fun v hv ↦
    (h.pairing v hv).comp hr.tendsto_atTop⟩

/-- A uniformly essentially bounded, weak-* convergent sequence may be paired with tests
converging strongly in `L¹`. The limit is the pairing of the two limits. -/
theorem WeakStarLInfConvergence.pairing_of_l1Convergence {f v : ℕ → α → ℝ} {g w : α → ℝ}
    (h : WeakStarLInfConvergence μ f g) {R : ℝ}
    (hR : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ R) (hv : ∀ n, MemLp (v n) 1 μ) (hw : MemLp w 1 μ)
    (hvw : Tendsto (fun n ↦ ∫ x, ‖v n x - w x‖ ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, f n x * v n x ∂μ) atTop (𝓝 (∫ x, g x * w x ∂μ)) := by
  let e (n : ℕ) := ∫ x, f n x * (v n x - w x) ∂μ
  have heb (n : ℕ) : ‖e n‖ ≤ R * ∫ x, ‖v n x - w x‖ ∂μ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      ((memLp_one_iff_integrable.mp ((hv n).sub hw)).norm.const_mul R) ?_
    filter_upwards [hR n] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have he : Tendsto e atTop (𝓝 0) :=
    squeeze_zero_norm heb (by simpa only [mul_zero] using tendsto_const_nhds.mul hvw)
  have ha (n : ℕ) : (∫ x, f n x * v n x ∂μ) = e n + ∫ x, f n x * w x ∂μ := by
    have hn : Integrable (fun x ↦ f n x * v n x) μ :=
      memLp_one_iff_integrable.mp ((h.seq_mem n).fun_mul (hv n))
    have h0 : Integrable (fun x ↦ f n x * w x) μ :=
      memLp_one_iff_integrable.mp ((h.seq_mem n).fun_mul hw)
    simp_rw [e, mul_sub]
    rw [integral_sub hn h0, sub_add_cancel]
  simpa only [← ha, zero_add] using he.add (h.pairing w hw)

end MathlibExt.MeasureTheory
