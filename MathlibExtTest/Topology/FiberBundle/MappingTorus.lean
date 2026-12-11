/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiberBundle.MappingTorus

/-! # Representative, chart and monodromy tests for mapping tori -/

open Topology Topology.MappingTorus Bundle Set
open scoped unitInterval
noncomputable section
namespace MappingTorusTest

private abbrev flip := unitInterval.symmHomeomorph
private def quarter : I := ⟨1 / 4, by norm_num, by norm_num⟩
private def threeQuarters : I := ⟨3 / 4, by norm_num, by norm_num⟩

-- Two different fiber points at the same end of the time strip stay distinct. Crossing the
-- seam sends 1/4 to 3/4, rather than preserving the fiber coordinate.
example : strip flip (1, quarter) = strip flip (0, threeQuarters) ∧
    strip flip (0, quarter) ≠ strip flip (0, threeQuarters) := by
  have e : flip quarter = threeQuarters := Subtype.ext (by norm_num [quarter, threeQuarters, flip])
  refine ⟨(strip_one flip quarter).trans (congrArg (fun v ↦ strip flip (0, v)) e), ?_⟩
  intro he
  have ne : quarter ≠ threeQuarters := fun h ↦ by
    have hh := congrArg Subtype.val h; norm_num [quarter, threeQuarters] at hh
  rcases (strip_eq_iff flip ..).mp he with h | h | h
  exacts [ne h.2, zero_ne_one h.1, zero_ne_one h.2.1]

-- The cut at -1/2 represents time 3/4 by -1/4. The other chart reads 3/4 directly.
example : (chart flip 0 (wrap flip (3 / 4, quarter))).2 = quarter ∧
    (chart flip (-1 / 2) (wrap flip (3 / 4, quarter))).2 = threeQuarters := by
  constructor
  · exact congrArg Prod.snd (chart_wrap flip 0 (3 / 4) (by constructor <;> norm_num) quarter)
  · have eq := congrArg Prod.snd (chart_wrap_add_int flip (-1 / 2) (-1 / 4)
      (by constructor <;> norm_num) 1 quarter)
    norm_num at eq
    have e : flip quarter = threeQuarters :=
      Subtype.ext (by norm_num [quarter, threeQuarters, flip])
    simpa only [neg_div] using eq.trans e

-- An infinite-sheet example distinguishes forward and inverse powers: a path of
-- winding -3 starting on sheet 8 ends on sheet 5.
private def succLabel : ℤ ≃ₜ ℤ := (Equiv.addRight (1 : ℤ)).toHomeomorphOfDiscrete

example :
    let cov := IsFiberBundle.isCoveringMap (exists_chart succLabel)
    let z : proj succLabel ⁻¹' {((0 : ℝ) : UnitAddCircle)} := ⟨wrap succLabel (0, 8), proj_wrap ..⟩
    (cov.monodromy (.mk (AddCircle.zsmulLoop 1 0 (-3))) z).val = wrap succLabel (0, 5) := by
  dsimp only
  rw [monodromy_turns]
  congr 2

-- No inhabitation hypothesis for bundle charts, and no unintended point in the empty total space.
example : (∀ b, ∃ e : Trivialization (Fin 0) (proj (Homeomorph.refl (Fin 0))), b ∈ e.baseSet) ∧
    IsEmpty (MappingTorus (Homeomorph.refl (Fin 0))) := by
  refine ⟨exists_chart _, ⟨fun z ↦ ?_⟩⟩
  obtain ⟨⟨_, i⟩, _⟩ := (isQuotientMap_strip (Homeomorph.refl (Fin 0))).surjective z
  exact i.elim0

end MappingTorusTest
