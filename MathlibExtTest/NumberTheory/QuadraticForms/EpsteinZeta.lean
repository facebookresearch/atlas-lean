/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.EpsteinZeta

open Filter
open scoped Topology

-- The statement of the retired wanted theorem, verbatim, holds.
example (z : ℂ) (hz : 0 < z.im) :
    ∃ Z Λ : ℂ → ℂ,
      (∀ s : ℂ, 1 < s.re →
        HasSum (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} ↦
          Complex.cpow ((Complex.normSq ((p.val.1 : ℂ) + (p.val.2 : ℂ) * z) / z.im : ℝ) : ℂ)
            (-s)) (Z s)) ∧
      (∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ Z s) ∧
      Tendsto (fun s ↦ (s - 1) * Z s) (𝓝[≠] 1) (𝓝 (Real.pi : ℂ)) ∧
      Z 0 = -1 ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → AnalyticAt ℂ Λ s) ∧
      Tendsto (fun s ↦ s * Λ s) (𝓝[≠] 0) (𝓝 (-1)) ∧
      Tendsto (fun s ↦ (s - 1) * Λ s) (𝓝[≠] 1) (𝓝 1) ∧
      (∀ s : ℂ, s ≠ 1 → (∀ n : ℕ, s ≠ -(n : ℂ)) →
        Λ s = Complex.cpow (Real.pi : ℂ) (-s) * Complex.Gamma s * Z s) ∧
      (∀ s : ℂ, s ≠ 0 → s ≠ 1 → Λ s = Λ (1 - s)) :=
  MetaMathlibExt.epsteinZeta_binary_functionalEquation z hz

-- For `z = i` and `Re s > 1`, `Z_i(s) = ∑_{(m, n) ≠ 0} (m² + n²)^{-s}`.
example {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun p : {p : ℤ × ℤ // p ≠ (0, 0)} =>
      (((p.val.1 : ℝ) ^ 2 + (p.val.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ (-s))
      (MetaMathlibExt.epsteinZeta Complex.I (by simp) s) := by
  refine (MetaMathlibExt.hasSum_epsteinZeta (z := Complex.I) (by simp) hs).congr_fun fun p => ?_
  change _ = ((Complex.normSq ((p.val.1 : ℂ) + (p.val.2 : ℂ) * Complex.I) / Complex.I.im : ℝ) :
    ℂ) ^ (-s)
  congr 3
  simp [Complex.normSq_apply]
  ring
