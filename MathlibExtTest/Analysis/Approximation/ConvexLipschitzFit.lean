/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Approximation.ConvexLipschitzFit
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Analysis.Approximation

open MathlibExt.Analysis.Approximation
open scoped NNReal

private noncomputable def reading (i : Fin 3) : ℝ :=
  if i = 0 then 0 else if i = 1 then 4 else 2

-- For the readings (0, 4, 2) at (0, 1, 2), convexity alone forces error 3/2.
-- Below Lipschitz constant 1 the adjacent pair forces the larger error (4-K)/2.
example (K : ℝ≥0) (R : ℝ) :
    (∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ LipschitzWith K f ∧
      ∀ i : Fin 3, reading i - R ≤ f i.val ∧ f i.val ≤ reading i + R) ↔
    3 ≤ 2 * R ∧ 4 ≤ 2 * R + K := by
  rw [exists_convex_lipschitz_fit_iff (fun i : Fin 3 => (i.val : ℝ))
    (fun i => reading i - R) (fun i => reading i + R) K]
  constructor
  · rintro ⟨cone, chord⟩
    have h := cone 1 0
    have g := chord 0 1 2 (by norm_num) (by norm_num)
    norm_num [reading] at h g
    constructor <;> linarith
  · rintro ⟨hc, hk⟩
    have hn := K.coe_nonneg
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [reading] <;> linarith
    · intro i j k hij hjk
      norm_cast at hij hjk
      have hi : i = 0 := by omega
      have hj : j = 1 := by omega
      have hl : k = 2 := by omega
      rw [hi, hj, hl]
      norm_num [reading]
      linarith

-- At coincident sites the pair test still compares distinct readings, even for K = 0.
example {I : Type*} (L U : I → ℝ) (t : ℝ) :
    (∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ LipschitzWith 0 f ∧
      ∀ i, L i ≤ f t ∧ f t ≤ U i) ↔ ∀ j i, L j ≤ U i := by
  rw [exists_convex_lipschitz_fit_iff (fun _ : I => t) L U 0]
  simp

end MathlibExtTest.Analysis.Approximation
