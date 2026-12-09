/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.WeightedScatter

/-!
# Pooled proportion for two groups

The sole coordinate of the weighted mean of two observed proportions in `[0, 1]`, weighted by
positive natural-number group sizes, equals their pooled proportion.

Source: Penn State, STAT 200 §9.1.2.1, "Pooled Estimate of p",
https://online.stat.psu.edu/stat200/lesson/9/9.1/9.1.2/9.1.2.1.
-/

@[expose] public section

namespace Domains.Biology.Omics.PooledProportion

/-- For two groups with positive natural-number sizes `n₁`, `n₂` and observed proportions
`p₁`, `p₂` in `[0, 1]` of the same feature, the pooled proportion is
`(n₁ * p₁ + n₂ * p₂) / (n₁ + n₂)`. It is represented by the sole coordinate of
`MetaMathlibExt.weightedMean`, using `Fin 2` for the groups and `Fin 1` for the coordinate.

Source: Penn State, STAT 200 §9.1.2.1, "Pooled Estimate of p",
https://online.stat.psu.edu/stat200/lesson/9/9.1/9.1.2/9.1.2.1. -/
public theorem pooledProportion_eq (n₁ n₂ : ℕ) (p₁ p₂ : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hp₁ : p₁ ∈ Set.Icc 0 1) (hp₂ : p₂ ∈ Set.Icc 0 1) :
    WithLp.ofLp
        (MetaMathlibExt.weightedMean ![(n₁ : ℝ), (n₂ : ℝ)]
          (fun i => WithLp.toLp 2 (fun _ : Fin 1 => (![p₁, p₂] : Fin 2 → ℝ) i))) 0 =
      ((n₁ : ℝ) * p₁ + (n₂ : ℝ) * p₂) / ((n₁ : ℝ) + (n₂ : ℝ))
    := by
  obtain ⟨_, _⟩ := hp₁
  obtain ⟨_, _⟩ := hp₂
  have hpos : 0 < (n₁ : ℝ) + (n₂ : ℝ) :=
    add_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
  rw [eq_div_iff hpos.ne']
  simp only [MetaMathlibExt.weightedMean, Fin.sum_univ_two]
  change ((n₁ : ℝ) + (n₂ : ℝ))⁻¹ * ((n₁ : ℝ) * p₁ + (n₂ : ℝ) * p₂) *
      ((n₁ : ℝ) + (n₂ : ℝ)) = (n₁ : ℝ) * p₁ + (n₂ : ℝ) * p₂
  rw [mul_comm ((n₁ : ℝ) + (n₂ : ℝ))⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

end Domains.Biology.Omics.PooledProportion
