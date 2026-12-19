/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.BinomialCountFisherInformation
import Mathlib.Tactic.NormNum

open Finset
open scoped BigOperators

example :
    let W := fun (t : ℝ) (k : ℕ) => t ^ k * (1 - t) ^ (5 - k)
    let C := fun (t : ℝ) (k : ℕ) => ((5 : ℕ).choose k : ℝ) * W t k
    let p : ℝ := 1 / 4
    C p 2 = 10 * W p 2 ∧
    deriv (fun t => Real.log (W t 2)) p = 4 ∧
    deriv (fun t => Real.log (C t 2)) p = 4 ∧
    (∑ S : Finset (Fin 5),
      W p S.card * (deriv (fun t => Real.log (W t S.card)) p) ^ 2) = 80 / 3 ∧
    (∑ k ∈ range 6,
      C p k * (deriv (fun t => Real.log (C t k)) p) ^ 2) = 80 / 3 := by
  intro W C p
  have h := InformationTheory.binomial_count_fisher_information 5 p
    (by norm_num [p]) (by norm_num [p])
  have sc := h.1 2 (by decide)
  have scval : ((2 : ℝ) - (5 : ℝ) * p) / (p * (1 - p)) = 4 := by norm_num [p]
  have info : (5 : ℝ) / (p * (1 - p)) = 80 / 3 := by norm_num [p]
  refine ⟨?_, sc.1.trans scval, sc.2.trans scval,
    h.2.1.trans info, h.2.2.trans info⟩
  change (((5 : ℕ).choose 2 : ℝ) * W p 2) = 10 * W p 2
  norm_num [Nat.choose]

-- The same value through the Fisher-information definition under counting measure.
example : MathlibExt.Probability.Statistics.FisherInformation.fisherInformation
    (MeasureTheory.Measure.count : MeasureTheory.Measure (Fin 6))
    (fun (t : ℝ) (k : Fin 6) => ((5 : ℕ).choose k : ℝ) * (t ^ (k : ℕ) * (1 - t) ^ (5 - (k : ℕ))))
    (1 / 4) = 80 / 3 := by
  rw [(InformationTheory.binomial_count_fisherInformation 5 (1 / 4) (by norm_num)
    (by norm_num)).2]
  norm_num
