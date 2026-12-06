/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Actuarial.ClaimRatios
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the observed claim ratios

* A class with `100` car-years and four claims of `2,000` each has frequency `0.04`, loss cost
  `80` and mean severity `2,000`.
* A claim-free class with `50` car-years has frequency and loss cost `0` and no mean severity;
  in particular its mean severity is not `0`.
* A recorded payment of zero is an observation: losses `0` and `600` give mean severity `300`,
  not `600`.
-/

namespace DomainsTest.Economics.Actuarial.ClaimRatios

open Domains.Economics.Actuarial ClaimRecord

/-- `100` car-years and four claims of `2,000` each. -/
noncomputable def classA : ClaimRecord where
  exposure := 100
  exposure_pos := by norm_num
  count := 4
  loss := fun _ => 2000
  loss_nonneg := fun _ => by norm_num

/-- `50` car-years and no claims. -/
noncomputable def classC : ClaimRecord where
  exposure := 50
  exposure_pos := by norm_num
  count := 0
  loss := Fin.elim0
  loss_nonneg := fun k => k.elim0

/-- `10` car-years and two claims, one closed with a payment of zero. -/
noncomputable def classZero : ClaimRecord where
  exposure := 10
  exposure_pos := by norm_num
  count := 2
  loss := ![0, 600]
  loss_nonneg := fun k => by fin_cases k <;> norm_num

example : classA.frequency = 0.04 := by
  norm_num [frequency, classA]

example : classA.lossCost = 80 := by
  show (∑ _k : Fin 4, (2000 : ℝ)) / 100 = 80
  norm_num

example : classA.severity = some 2000 := by
  rw [severity_of_pos _ (by norm_num [classA])]
  show some ((∑ _k : Fin 4, (2000 : ℝ)) / (4 : ℕ)) = some 2000
  norm_num

example : classC.frequency = 0 ∧ classC.lossCost = 0 := by
  show ((0 : ℕ) : ℝ) / 50 = 0 ∧ (∑ k : Fin 0, Fin.elim0 k : ℝ) / 50 = 0
  simp

example : classC.severity = none :=
  (severity_eq_none_iff _).2 rfl

-- Negative witness: the claim-free class has no mean severity, so in particular not `0`.
example : classC.severity ≠ some 0 := by
  rw [(severity_eq_none_iff _).2 rfl]
  simp

-- The zero payment is counted: the mean severity is `(0 + 600) / 2 = 300`.
example : classZero.severity = some 300 := by
  rw [severity_of_pos _ (by norm_num [classZero])]
  show some ((∑ k : Fin 2, (![0, 600] : Fin 2 → ℝ) k) / (2 : ℕ)) = some 300
  norm_num [Fin.sum_univ_two]

end DomainsTest.Economics.Actuarial.ClaimRatios
