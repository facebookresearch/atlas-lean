/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshSectionLinearPrediction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n m : ℕ} {Ω : Type*} [Fintype Ω] (p : Ω → ℝ)
    (Z : Ω → Finset (Fin n) → Finset (Fin m) → ℝ) (v : Finset (Fin n) → Finset (Fin m) → ℝ)
    (pv : ∀ S T,0<v S T) (mom : ∀ S T U V,(∑ o,p o*Z o S T*Z o U V)=
      if S=U ∧ T=V then v S T else 0) (S : Finset (Fin n)) (T : Finset (Fin m)) :
    let Y := fun o U => ∑ V,Z o U V
    let w := fun U => if U=S then v S T/(∑ V,v S V) else 0
    (∑ o,p o*(Z o S T-∑ U,w U*Y o U)^2)=v S T*(1-v S T/(∑ V,v S V)) := by
  intro Y w; obtain ⟨obs,all⟩ := walsh_section_linear_prediction p Z v pv mom
  have h := (all S T).1; simpa only [obs] using h
