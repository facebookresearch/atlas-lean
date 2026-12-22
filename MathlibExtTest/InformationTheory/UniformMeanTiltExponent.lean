/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UniformMeanTiltExponent

open InformationTheory Real MeasureTheory ProbabilityTheory Set

-- With two samples the bound applies directly to their sum.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hu : ∀ i, pdf.IsUniform (X i) (Icc (0:ℝ) 1) P) :
    let g := 1/(exp 1-1)
    P.real {ω | 2*g ≤ X 0 ω + X 1 ω} ≤ exp (-2*(g-log (exp 1-1))) := by
  simpa [Finset.sum_range_succ] using (uniform_mean_tilt_exponent X hm hi hu).2.2.2 2 (by decide)

section Clauses

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (X : ℕ → Ω → ℝ)
  (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
  (hu : ∀ i, pdf.IsUniform (X i) (Icc (0:ℝ) 1) P)

include hm hi hu

-- The optimizer: equality at `t = 1`, strict inequality at `t = 0` and at the negative tilt `-1`.
example : 1 * (1/(exp 1-1)) - cgf (X 0) P 1 = 1/(exp 1-1) - log (exp 1-1) :=
  (((uniform_mean_tilt_exponent X hm hi hu).2.1 1).2).mpr rfl
example : 0 * (1/(exp 1-1)) - cgf (X 0) P 0 < 1/(exp 1-1) - log (exp 1-1) := by
  obtain ⟨le, eq⟩ := (uniform_mean_tilt_exponent X hm hi hu).2.1 0
  exact lt_of_le_of_ne le fun h ↦ zero_ne_one (eq.mp h)
example : (-1) * (1/(exp 1-1)) - cgf (X 0) P (-1) < 1/(exp 1-1) - log (exp 1-1) := by
  obtain ⟨le, eq⟩ := (uniform_mean_tilt_exponent X hm hi hu).2.1 (-1)
  exact lt_of_le_of_ne le fun h ↦ absurd (eq.mp h) (by norm_num)

-- The mean clause: the largest conjugate value at `1/2` is zero.
example : IsGreatest (Set.range fun t : ℝ ↦ t * (1/2) - cgf (X 0) P t) 0 :=
  (uniform_mean_tilt_exponent X hm hi hu).2.2.1

end Clauses
