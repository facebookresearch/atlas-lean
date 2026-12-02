/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.RealSampleEntropy
import Mathlib.Algebra.BigOperators.Fin
import MathlibExt.Probability.ProbabilityMassFunction.MapBind

namespace Cslib.Crypto.Framework

open scoped BigOperators

-- This also checks that there need not be a finite ambient codomain.
example (x : Fin 4) : realSampleEntropy (fun i : Fin 4 ↦ (i : ℕ)) x = 0 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ {x} (by simp [Fin.val_inj])]
  simp

example (x : Fin 4) : realSampleEntropy (fun _ : Fin 4 ↦ ()) x = 2 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ Finset.univ (by simp)]
  norm_num
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one] <;> norm_num

private def obs (i : Fin 3) : Bool := i == 0

-- The three fibers, at inputs 0, 1, and 2, are respectively {0}, {1, 2}, and {1, 2}.
private theorem sample_zero : realSampleEntropy obs 0 = 0 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ {0} (by decide)]
  simp

private theorem sample_one : realSampleEntropy obs 1 = 1 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ {1, 2} (by decide)]
  norm_num [Finset.card_insert_of_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Real.logb_self_eq_one]

private theorem sample_two : realSampleEntropy obs 2 = 1 := by
  rw [realSampleEntropy_eq_logb_card_of_mem_iff _ _ {1, 2} (by decide)]
  norm_num [Finset.card_insert_of_notMem (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Real.logb_self_eq_one]

private theorem sample_mean : (∑ x, realSampleEntropy obs x) / Fintype.card (Fin 3) = 2 / 3 := by
  rw [Fin.sum_univ_three, sample_zero, sample_one, sample_two]
  norm_num

-- Independently check the conditional probability in the doubleton fiber: the joint
-- mass at 1 is 1/3 and the mass of the observed output is 2/3.
example :
    let u := PMF.uniformFintype (Fin 3)
    ((u.map fun i ↦ (obs i, i)) (false, 1)).toReal / ((u.map obs) false).toReal = 1 / 2 := by
  dsimp only
  rw [PMF.toReal_map_apply_of_fintype, PMF.toReal_map_apply_of_fintype]
  have ho (i : Fin 3) : obs i = false ↔ i ≠ 0 := by decide +revert
  have hj (i : Fin 3) : (obs i, i) = (false, 1) ↔ i = 1 := by decide +revert
  norm_num [Fin.sum_univ_three, ho, hj, PMF.uniformFintype_apply, ENNReal.toReal_inv]

-- Public client: the joint law of (obs X, X) has two thirds of a bit of conditional entropy.
example :
    letI : Fintype (Set.range obs) := Fintype.ofFinite _
    InformationTheory.finiteConditionalEntropy
      ((PMF.uniformFintype (Fin 3)).map fun x ↦ (Set.rangeFactorization obs x, x)) = 2 / 3 := by
  rw [← mean_realSampleEntropy_eq_conditionalEntropy, sample_mean]

end Cslib.Crypto.Framework
