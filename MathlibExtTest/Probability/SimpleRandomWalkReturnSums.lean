/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.SimpleRandomWalkReturnSums
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory ProbabilityTheory.SimpleRandomWalk
open SimpleRandomWalkMaximum (walkPosition)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

example {X : ℕ → Ω → ℤ} (hi : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) (Measure.uniformOfFinset {1, -1}) μ) :
    μ.real {ω | walkPosition X 4 ω = 0} = 3 / 8 := by
  have h := line_return_even hi hX 2
  norm_num [Nat.centralBinom, Nat.choose] at h ⊢
  exact h

-- Use a concrete planar product law, rather than assuming a process with the desired marginals.
noncomputable section

private abbrev Q := Measure.uniformOfFinset ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ))

private instance : IsProbabilityMeasure Q := ⟨by
  rw [Q, Measure.uniformOfFinset_apply]
  norm_num
  exact ENNReal.div_self (by norm_num) (by finiteness)⟩

example : (Measure.infinitePi fun _ : ℕ ↦ Q).real
    {w : ℕ → ℤ × ℤ | ∑ i ∈ Finset.range 4, w i = 0} = 9 / 64 := by
  have hx (i : ℕ) := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) i).hasLaw
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have h := plane_return_even (X := fun i (w : ℕ → ℤ × ℤ) ↦ w i) hi hx 2
  norm_num [Nat.centralBinom, Nat.choose] at h ⊢
  exact h

example {X : ℕ → Ω → ℤ × ℤ} (hi : iIndepFun X μ)
    (hX : ∀ i, HasLaw (X i) Q μ) :
    μ.real {ω | ∑ i ∈ Finset.range 3, X i ω = 0} = 0 := plane_return_odd hi hX 1
