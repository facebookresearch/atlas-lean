/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.OrderedAcceptanceCodebook

open InformationTheory Finset

-- For a noiseless binary observation and a second transmitted message, the prior message
-- must have been false; the true transmitted input must have been true.
example (p : PMF Bool) :
    (∑ c : Fin 2 → Bool, (∏ i, (p (c i)).toReal) *
      (if c 0 = false ∧ c 1 = true then (1:ℝ) else 0)) = (p true).toReal*(p false).toReal := by
  have h := (ordered_acceptance_codebook p PMF.pure (fun x y : Bool => decide (x=y)) 1).1
    (1 : Fin 2) true
  convert h using 1
  · apply sum_congr rfl;intro c _
    cases a : c 0 <;> cases b : c 1 <;> simp [a,b,PMF.pure_apply]
  · simp [PMF.pure_apply]
