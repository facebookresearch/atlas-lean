/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.BalancedQuantizerLogLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.RealSqrt

open InformationTheory
open scoped BigOperators ENNReal

private noncomputable abbrev fairBlock := PMF.uniformFintype (Bool × Bool)

private theorem fair_first : fairBlock.map Prod.fst = PMF.uniformFintype Bool := by
  classical
  apply PMF.ext
  intro b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ b) (PMF.apply_ne_top _ b)).mp
  rw [PMF.toReal_map_fst_apply, Fintype.sum_bool]
  norm_num [fairBlock, PMF.uniformFintype_apply, Fintype.card_prod]

private theorem fairBlock_entropy : shannonEntropy fairBlock = 2 := by
  have h := (shannonEntropy_eq_logb_card_iff fairBlock).mpr rfl
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    norm_num
  simpa [Fintype.card_prod, h4] using h

-- Revealing the first of two fair bits leaves exactly one bit of block loss.
-- No competing binary encoder, paired with any probabilistic report, improves on it.
example :
    ∃ D : Bool → PMF (Bool × Bool),
      (∑ x, fairBlock x * surprisal (D x.1 x)) = 1 ∧
      ∀ (g : Bool × Bool → Bool) (R : Bool → PMF (Bool × Bool)),
        (1 : ℝ≥0∞) ≤ ∑ x, fairBlock x * surprisal (R (g x) x) := by
  obtain ⟨K, hk, _, hglobal⟩ := balanced_quantizer_log_loss (M := Bool) fairBlock
  have hbit : shannonEntropy (fairBlock.map Prod.fst) = 1 := by
    have h := (shannonEntropy_eq_logb_card_iff (fairBlock.map Prod.fst)).mpr fair_first
    simpa [Real.logb_self_eq_one one_lt_two] using h
  have hv : (∑ x, fairBlock x * surprisal (K Prod.fst x.1 x)) = 1 := by
    have h := (hk Prod.fst).1
    simpa [fairBlock_entropy, hbit, show (2:ℝ)-1=1 by norm_num] using h
  refine ⟨K Prod.fst, hv, ?_⟩
  intro g R
  simpa only [hv] using hglobal Prod.fst fair_first g R

-- A deterministic source can already have zero loss with a constant message.
-- Optimality does not require uniform output when balancing is impossible.
example :
    ∃ D : Bool → PMF Bool,
      (∑ x, (PMF.pure true) x * surprisal (D false x)) = 0 := by
  let p : PMF Bool := PMF.pure true
  let f : Bool → Bool := fun _ => false
  obtain ⟨K, hk, _, _⟩ := balanced_quantizer_log_loss (M := Bool) p
  refine ⟨K f, ?_⟩
  have h := (hk f).1
  simpa [p, f, PMF.pure_map, shannonEntropy_pure] using h
