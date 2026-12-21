/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductNoiseSelector
import Mathlib.Tactic

open MathlibExt.Complexity Finset
open scoped BigOperators

/-- The affine identity, with its statement typed explicitly. -/
example (u v : Fin 2 → Bool) (w : Fin 2 → Bool → ℝ) (t : ℝ) :
    ∃ t' : ℝ, ∃ a : Fin 2 → ℝ, ∀ b : Fin 2 → Bool,
      t + (∑ i, w i (if b i then u i else v i)) = t' + ∑ i, a i * (if b i then 1 else -1) :=
  selector_affine_score u v w t

/-- The retain-or-redraw law of uniform bits is normalised. -/
example : ∑ x : Fin 2 → Bool, ∑ y : Fin 2 → Bool,
    noisyPairLaw (fun _ _ => (1 / 2 : ℝ)) (fun _ => 1 / 2) x y = 1 :=
  (noisyPairLaw_nonneg_and_sum _ (fun _ _ => by norm_num) (fun _ => by norm_num) _
    (fun _ => by constructor <;> norm_num)).2

/-- Retention versus sign correlation: with one fair binary coordinate and selectors of sign
correlation `0` (agreement probability `1/2`), the outputs agree with probability `3/4`. -/
example : ∑ x : Fin 1 → Bool, noisyPairLaw (fun _ _ => (1 / 2 : ℝ)) (fun _ => 1 / 2) x x =
    3 / 4 := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  simp [noisyPairLaw]
  norm_num

/-- Different retentions across coordinates (`0` then `1`), through the selector identity: the
first output coordinate is redrawn, the second is copied. -/
example : (∑ z : Fin 2 → (Bool × Bool) × Bool × Bool, ∏ i,
      ((if (z i).1.1 = (z i).1.2 then (![0, 1] : Fin 2 → ℝ) i else 1 - (![0, 1] : Fin 2 → ℝ) i)
        / 2) * ((1 / 2 : ℝ) * (1 / 2)) *
      (if (if (z i).1.1 then (z i).2.1 else (z i).2.2) = (![true, true] : Fin 2 → Bool) i
        then 1 else 0) *
      (if (if (z i).1.2 then (z i).2.1 else (z i).2.2) = (![false, true] : Fin 2 → Bool) i
        then 1 else 0)) = 1 / 8 := by
  rw [((product_noise_selector 2 (fun _ _ => (1 / 2 : ℝ)) (fun _ _ => by norm_num)
    (fun _ => by norm_num) ![0, 1] (fun i => by fin_cases i <;> simp)) _ _).2]
  simp [noisyPairLaw, Fin.prod_univ_two]
  norm_num

example : noisyPairLaw (fun _ _ => (1 / 2 : ℝ)) ![0, 1] ![true, true] ![false, false] = 0 := by
  simp [noisyPairLaw, Fin.prod_univ_two]
