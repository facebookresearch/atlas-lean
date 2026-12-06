/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.CuspKTransfer

/-! # Polynomial closure under the Russell tangent derivation -/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103.Selector
open Guillera1103.Russell29 PolyCert
open Guillera1103.Russell29K (Dop Sf Uf)
noncomputable section

theorem isListPoly_tangent {f : BiFun} (hf : IsListPoly f) : IsListPoly (Dop f) := by
  obtain ⟨l, rfl⟩ := hf
  exact ⟨Guillera1103.Russell29K.Dl l, Guillera1103.Russell29K.Dop_evalM l⟩

theorem isListPoly_sumCoord : IsListPoly Sf := by
  refine ⟨[(1,0,0),(1,2,0),(-1,0,2)],?_⟩; funext p q
  simp [evalM,Sf,sub_eq_add_neg,add_assoc]

theorem isListPoly_prodCoord : IsListPoly Uf := by
  refine ⟨[(1,2,0)],?_⟩; funext p q; simp [evalM,Uf]

end
end Ramanujan1103.Selector

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
