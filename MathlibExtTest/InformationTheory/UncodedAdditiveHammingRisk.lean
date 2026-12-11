/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.UncodedAdditiveHammingRisk
import Mathlib.Tactic.NormNum

open InformationTheory
open scoped BigOperators

private abbrev W := Fin 2 → Bool

private noncomputable def risk (ν : PMF W) (f : W → W) : ℝ :=
  (∑ z : W, ∑ x : W, (ν z).toReal *
    ∑ i, if f (fun j => Bool.xor (x j) (z j)) i = x i then (0 : ℝ) else 1) /
      (2 : ℝ) ^ 2

-- Perfectly correlated noise that flips both coordinates with certainty.
-- The optimal decoder flips them both back and has zero total loss.
example : risk (PMF.pure (fun _ : Fin 2 => true)) (fun y i => !(y i)) = 0 := by
  classical
  let z₁ : W := fun _ => true
  let ν : PMF W := PMF.pure z₁
  have hp (i : Fin 2) :
      (∑ z : W, if z i = true then (ν z).toReal else 0) = 1 := by
    rw [Finset.sum_eq_single z₁]
    · simp [ν, z₁, PMF.pure_apply]
    · intro z _ hz
      simp [ν, PMF.pure_apply, hz]
    · simp
  have hb := (uncoded_additive_hamming_risk ν).2.1
  change risk ν (fun y i => !(y i)) = 0
  norm_num [risk, hp] at hb ⊢; assumption

-- With fair marginal flips, even a decoder that uses the entire received word
-- incurs one expected bit error out of two. Independence of the flips is not assumed.
example (ν : PMF W) (f : W → W)
    (hp : ∀ i : Fin 2, (∑ z : W, if z i = true then (ν z).toReal else 0) = 1 / 2) :
    risk ν f = 1 := by
  have h := (uncoded_additive_hamming_risk ν).1 f
  norm_num [risk, hp, nsmul_eq_mul] at h ⊢; assumption
