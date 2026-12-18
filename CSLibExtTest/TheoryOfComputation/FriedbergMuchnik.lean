/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.FriedbergMuchnik

open Cslib.Decidability Cslib.FriedbergMuchnikWanted
open scoped Computability

-- The witnesses are distinct, recognizable, and undecidable on both sides.
example : ∃ P Q : ℕ → Prop,
    TM2Recognizable P ∧ TM2Recognizable Q ∧ ¬ ComputablePred P ∧ ¬ ComputablePred Q ∧ P ≠ Q := by
  obtain ⟨P, Q, hP, hQ, hPQ, hQP⟩ := friedberg_muchnik
  refine ⟨P, Q, tm2Recognizable_iff_rePred.mpr hP, tm2Recognizable_iff_rePred.mpr hQ, ?_, ?_, ?_⟩
  · exact fun h => hPQ (computablePred_iff_partrec_charFun.mp h).turingReducible
  · exact fun h => hQP (computablePred_iff_partrec_charFun.mp h).turingReducible
  · rintro rfl
    exact hPQ (turingReduciblePred_refl P)
