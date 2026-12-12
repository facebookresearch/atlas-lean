/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.ConvenienceEnzymeCost
import Mathlib.Tactic.NormNum

/-! # An oriented reversible rate and an inactive-coordinate check -/

open MetabolicNetwork.SpecificFlux Real

noncomputable section

-- With fixed external product and one variable substrate, this is a signed reversible
-- Michaelis–Menten rate: -(exp(y)-1)/(1+exp(y)). The two denominator terms are 1 and exp(y).
private def reversible : ConvenienceRate ℝ where
  scale := -1
  substrate := LinearMap.id
  product := 0
  equilibrium := 1
  extraTerms := 1
  term i := (⟨1, by norm_num⟩, if i.val = 0 then 0 else LinearMap.id)

private theorem reversible_apply (y : ℝ) :
    reversible.rateAtLog y = -(exp y - 1) / (1 + exp y) := by
  change -1 * (exp y - 1 * exp 0) /
    (∑ i : Fin 2, 1 * exp ((if i.val = 0 then (0 : ℝ →ₗ[ℝ] ℝ) else LinearMap.id) y)) = _
  rw [Fin.sum_univ_two]
  simp

-- The positive flux uses the opposite orientation to the stored negative scale. The compatible
-- domain really is nonempty: at substrate concentration 1/2 the signed rate is positive.
example : Compatible (fun _ : Unit => reversible.rateAtLog (log (1 / 2))) (fun _ => 1) ∧
    ConvexOn ℝ {y | Compatible (fun _ : Unit => reversible.rateAtLog y) (fun _ => 1)}
      (fun y => enzymeCost (fun _ : Unit => reversible.rateAtLog y) (fun _ => 1)) := by
  constructor
  · intro _ _
    rw [reversible_apply, exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  · exact convexOn_enzymeCost_convenience (fun _ : Unit => reversible) (fun _ => 1)

-- The fixed negative flux matches the negative scale. The zeroth series term of the constant
-- denominator monomial already separates every distinct pair of substrate log concentrations.
example : StrictConvexOn ℝ {y | Compatible (fun _ : Unit => reversible.rateAtLog y) (fun _ => -1)}
    (fun y => enzymeCost (fun _ : Unit => reversible.rateAtLog y) (fun _ => -1)) := by
  apply strictConvexOn_enzymeCost_convenience (fun _ : Unit => reversible) (fun _ => -1)
  · intro j _
    norm_num [reversible]
  · intro x _ y _ hxy
    refine ⟨(), by norm_num, 0, 0, by norm_num, ?_⟩
    simpa [reversible] using hxy
