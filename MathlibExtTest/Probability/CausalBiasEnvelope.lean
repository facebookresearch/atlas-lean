/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.CausalBiasEnvelope
import Mathlib.Tactic

/-! # Parity responds differently to causal and independent biases

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012, §6.1.1, p. 170, explains why parity can stay biased under an unpredictable-bit source. The attainable interval and numerical comparisons here use two bits. -/

open ProbabilityTheory.CausalBiasEnvelope
namespace CausalBiasEnvelopeTest

private noncomputable def parity (x : W 2) : ℝ := if x 0 = x 1 then 0 else 1
private noncomputable def feedback (h : List Bool) : ℝ := match h with
  | [] => 1/2
  | b :: _ => if b then 1/4 else 3/4

private lemma at_one (b : Bool) (x : W 1) :
    Fin.cons (α := fun _ ↦ Bool) b x (1 : Fin 2) = x 0 := rfl

-- Both branches push toward disagreement after observing the first bit.
example : (∀ h, feedback h ∈ Set.Icc (1/4) (3/4)) ∧ value feedback 2 parity = 3/4 ∧
    value (fun _ ↦ (1/4 : ℝ)) 2 parity = 3/8 := by
  constructor
  · intro h; cases h with
    | nil => norm_num [feedback,Set.mem_Icc]
    | cons b h => cases b <;> norm_num [feedback,Set.mem_Icc]
  · norm_num [value,child,part,feedback,parity,at_one]

-- Every intermediate bias is achievable, although a fixed endpoint policy gives only
-- one of finitely many values. The two iid orientations do not exhaust this interval.
example : {v | ∃ p : Policy, (∀ h, p h ∈ Set.Icc (1/4) (3/4)) ∧ value p 2 parity = v} =
    Set.Icc (1/4) (3/4) := by
  have H := interval (d := (1/4 : ℝ)) (by norm_num) (by norm_num) 2 parity
  norm_num [upper,part,blend,parity,at_one] at H
  simpa only [Set.mem_Icc] using H

-- The size-one optimum is attained by matching the more likely branch twice, not by
-- concentrating probability one on a chosen leaf.
example (p : Policy) (hp : ∀ h, p h ∈ Set.Icc (1/4) (3/4)) (x : W 2) : mass p 2 x ≤ 9/16 := by
  rw [mass,mass,mass,mul_one]; have h := hp []; have h' := hp [x 0]
  dsimp only [child]; split_ifs <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h'.2),
      mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr h'.1),
      mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h'.2),
      mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h'.1),h.1,h.2,h'.1,h'.2]

end CausalBiasEnvelopeTest
