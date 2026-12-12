/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StationarySymbolReturnIdentity
import Mathlib.Tactic.NormNum

open MeasureTheory Set Function
open scoped ENNReal

-- The two-cycle visits both letters from every start, so its mean return time is two,
-- for any invariant probability law. The hypothesis does not supply its return times.
open scoped Classical in
example (μ : Measure Bool) [IsProbabilityMeasure μ]
    (mp : MeasurePreserving Bool.not μ μ) :
    (∫⁻ w : Bool, ∑' n : ℕ, (if ∀ j < n, Bool.not^[j+1] w ≠ w then 1 else 0 : ℝ≥0∞) ∂μ) = 2 := by
  have h := InformationTheory.stationary_symbol_return_identity μ Bool.not mp id
    (fun a => measurableSet_singleton a)
  have visit (a : Bool) : μ {w : Bool | ∃ k : ℕ,id (Bool.not^[k] w)=a} = 1 := by
    have eq : {w : Bool | ∃ k : ℕ,id (Bool.not^[k] w)=a} = univ := by
      apply eq_univ_of_forall;intro w
      by_cases hw : w=a
      · exact ⟨0,hw⟩
      · exact ⟨1,by cases w <;> cases a <;> simp_all⟩
    rw [eq,measure_univ]
  have eq := h.2.2.1 visit
  simp only [Fintype.card_bool,Nat.cast_ofNat,id_eq] at eq
  rw [←eq];apply lintegral_congr;intro w;apply tsum_congr;intro n
  split_ifs <;> rfl
