/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Modal.ThresholdMuP
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-! # Tests for the threshold μp-calculus -/

namespace CslibTests.Modal.ThresholdMuP

open Cslib.Modal.ThresholdMuP
open Cslib.Modal.ProbabilisticMuCalculus (Degree)
open scoped ENNReal

private noncomputable def half : Degree := ⟨1 / 2, by norm_num⟩

private noncomputable def fair : Model Bool Unit where
  toDTMC :=
    { initial := false
      transition := fun _ => PMF.ofFintype (fun _ => (1 / 2 : ℝ≥0∞)) (by
        simp only [Fintype.sum_bool]
        exact ENNReal.add_halves 1)
      label := fun s => if s then Set.univ else ∅ }
  finiteSupport := fun _ => Set.toFinite _

private theorem fair_successors (s : Bool) : fair.successors s = Finset.univ := by
  ext t
  simp [Model.kripke, fair, PMF.ofFintype_apply]

private def probAtom : Formula Unit .quantitative 0 := .next (.ofQualitative (.atom ()))

private theorem fair_probAtom (s : Bool) : denote fair probAtom Fin.elim0 s = half := by
  apply Subtype.ext
  change (fair.nextDegree s (fun t => indicator (fair.kripke.valuation t ())) : ℝ≥0∞) = 1 / 2
  rw [Model.nextDegree_apply, fair_successors]
  simp [Model.kripke, indicator, fair, PMF.ofFintype_apply]

-- At probability exactly one half, `≥` succeeds but `>` fails.
example : denote fair (.threshold probAtom (.nonstrict half)) Fin.elim0 false = ⊤ ∧
    denote fair (.threshold probAtom (.strict half)) Fin.elim0 false = ⊥ := by
  change indicator ((Bound.nonstrict half).Holds (denote fair probAtom Fin.elim0 false)) = ⊤ ∧
    indicator ((Bound.strict half).Holds (denote fair probAtom Fin.elim0 false)) = ⊥
  simp [fair_probAtom, Bound.Holds, indicator]

-- Existential and universal next test different successors of the same state.
example (s : Bool) :
    denote fair (.diamond (.ofQualitative (.atom ()))) (Fin.elim0 : Fin 0 → Bool → Degree) s = ⊤ ∧
    denote fair (.box (.ofQualitative (.atom ()))) (Fin.elim0 : Fin 0 → Bool → Degree) s = ⊥ := by
  have hfalse : false ∈ fair.successors s := by simp [fair_successors]
  constructor
  · apply le_antisymm le_top
    change ⊤ ≤ (fair.successors s).sup' (fair.successors_nonempty s)
      (fun t => indicator (fair.kripke.valuation t ()))
    simp [Model.kripke, fair, indicator]
  · apply le_antisymm _ bot_le
    change (fair.successors s).inf' (fair.successors_nonempty s)
      (fun t => indicator (fair.kripke.valuation t ())) ≤ ⊥
    simpa [Model.kripke, fair, indicator] using
      Finset.inf'_le (fun t => indicator (fair.kripke.valuation t ())) hfalse

-- The least and greatest fixed points of the body `X` have opposite values.
example : denote fair (.mu (.var (0 : Fin 1))) Fin.elim0 = ⊥ ∧
    denote fair (.nu (.var (0 : Fin 1))) Fin.elim0 = ⊤ := by
  constructor
  · apply le_antisymm _ bot_le
    exact OrderHom.lfp_le _ le_rfl
  · apply le_antisymm le_top
    exact OrderHom.le_gfp _ le_rfl

end CslibTests.Modal.ThresholdMuP
