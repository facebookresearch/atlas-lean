/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.EntireHaymanAdmissibility
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace MetaMathlibExt

open Filter

-- Even a positive constant fails the capture condition.
example (c : ℂ) : ¬ IsEntireHaymanAdmissible (fun _ => c) := by
  rintro ⟨_, R₀, δ, _, _, hA, _, _, _⟩
  have h : ∀ᶠ r in atTop, (1 : ℝ) ≤ haymanAuxiliaryA (fun _ => c) r :=
    (tendsto_atTop.1 hA) 1
  obtain ⟨r, hr⟩ := h.exists
  norm_num [haymanAuxiliaryA] at hr

-- For the exponential in the source, both capture functions are the radius itself.
example : Tendsto (haymanAuxiliaryA Complex.exp) atTop atTop ∧
    Tendsto (haymanAuxiliaryB Complex.exp) atTop atTop := by
  have hA : haymanAuxiliaryA Complex.exp = id := by
    funext r
    unfold haymanAuxiliaryA
    rw [Complex.deriv_exp]
    field_simp [Complex.exp_ne_zero]
    simp
  have hB : haymanAuxiliaryB Complex.exp = id := by
    funext r
    simp [haymanAuxiliaryB, hA]
  rw [hA, hB]
  exact ⟨tendsto_id, tendsto_id⟩

end MetaMathlibExt
