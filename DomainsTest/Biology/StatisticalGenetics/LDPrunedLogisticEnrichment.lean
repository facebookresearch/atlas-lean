/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LDPrunedLogisticEnrichment
import Mathlib.Tactic.NormNum

/-! Boundary cases for GARFIELD's two LD filters, tied quantiles, and odds contrast. -/

open StatisticalGenetics.Garfield

private def panel (gap : ℕ) : Study Bool where
  panel := Finset.univ
  chr := fun _ => 1
  pos := fun v => if v then gap else 0
  tssDistance := fun _ => 30
  p := fun v => if v then 1 else 0
  r2 := fun _ _ => 1
  r2_comm := fun _ _ => rfl
  r2_self := fun _ => rfl

-- A variant at 750 kb distinguishes a 1 Mb total window from a 1 Mb radius.
example : ¬ (panel 750000).Linked 500000 0.01 false true ∧
    (panel 750000).Linked 1000000 0.01 false true := by
  norm_num [Study.Linked, panel, Nat.dist]

-- Exactly 500 kb counts for proxy annotation even though the lead itself is unannotated.
example : (panel 500000).overlaps {true} false := by
  right
  refine ⟨true, ?_, rfl⟩
  norm_num [Study.proxies, Study.Linked, panel, Nat.dist]

example : ¬ (panel 500001).overlaps {true} false := by
  norm_num [Study.overlaps, Study.proxies, Study.Linked, panel, Nat.dist]

-- Tied proxy counts never split; the next quantile is taken on the remaining observations.
example : (quantileBin 2 [0, 0, 0, 1, 2, 3] 0).val = 0 ∧
    (quantileBin 2 [0, 0, 0, 1, 2, 3] 2).val = 1 ∧
    (quantileBin 2 [0, 0, 0, 1, 2, 3] 3).val = 2 := by decide

-- At a zero annotation coefficient the adjusted odds are equal, at any baseline odds.
example (t : Fin 5) (c : Fin 15) (β : Column Unit → ℝ)
    (h : β (.inr (.inr (.inr ()))) = 0) :
    let μ := fun s : Finset Unit => Real.sigmoid (β ⬝ᵥ row t c s)
    (μ {()} / (1 - μ {()})) / (μ ∅ / (1 - μ ∅)) = 1 := by
  simpa only [h, Real.exp_zero] using conditional_odds_ratio t c () β
