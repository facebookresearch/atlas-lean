/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.MutantEscapeProbability

/-!
# Tests for the escape probability of a rare resistant mutant

Boundary cases of `escapeProb` and `escapeExponent`, the exponent of a constant stream, and the
value of the definition at certain takeover.
-/

namespace DomainsTest.Biology.Epidemiology.MutantEscapeProbability

open Domains.Biology.Epidemiology.MutantEscapeProbability

/-- With mutation probability `0`, no mutant escapes. -/
example (T : ℝ) (x p : ℝ → ℝ) : escapeProb T x p 0 = 0 := by
  simp [escapeProb]

/-- With no infections, the escape exponent is `0`, and so is every escape probability. -/
example (T μ : ℝ) (p : ℝ → ℝ) :
    escapeExponent T (fun _ => 0) p = 0 ∧ escapeProb T (fun _ => 0) p μ = 0 := by
  simp [escapeExponent, escapeProb]

/-- One infection per unit time over `[0, 1]`, each mutant taking over with probability `1 / 2`,
gives the escape exponent `log 2` and the escape probability `1 - 2 ^ (-μ)`. -/
example (μ : ℝ) :
    escapeExponent 1 (fun _ => 1) (fun _ => 1 / 2) = Real.log 2 ∧
      escapeProb 1 (fun _ => 1) (fun _ => 1 / 2) μ = 1 - (2 : ℝ) ^ (-μ) := by
  have hA : escapeExponent 1 (fun _ => 1) (fun _ => 1 / 2) = Real.log 2 := by
    norm_num [escapeExponent]
    rw [one_div, Real.log_inv, neg_neg]
  refine ⟨hA, ?_⟩
  rw [escapeProb_eq, hA, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring_nf

/-- At certain takeover, `p = 1`, the definition is not the product integral: with one infection
per unit time over `[0, 1]` and `μ = 1` it gives `0`, as `log 0 = 0`, where the escape probability
is `1`. -/
example : escapeProb 1 (fun _ => 1) (fun _ => 1) 1 = 0 := by
  simp [escapeProb]

end DomainsTest.Biology.Epidemiology.MutantEscapeProbability
