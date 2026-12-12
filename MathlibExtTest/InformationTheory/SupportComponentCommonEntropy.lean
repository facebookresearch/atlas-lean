/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SupportComponentCommonEntropy
import Mathlib.Tactic.NormNum

open InformationTheory Finset
open scoped ENNReal

-- A pair of independent fair bits has four positive atoms of mass one quarter. No pair
-- of decoders can produce positive left entropy with disagreement strictly below 1/4.
example (m : ℕ) (f g : Bool → Fin m) :
    let p := PMF.uniformFintype (Bool × Bool)
    (∑ z : Bool × Bool, if f z.1 = g z.2 then 0 else p z) < (1/4:ℝ≥0∞) →
      shannonEntropy ((p.map Prod.fst).map f) = 0 := by
  classical
  intro p err
  have uniform (z : Bool × Bool) : p z=(1/4:ℝ≥0∞) := by
    norm_num [p,PMF.uniformFintype_apply]
  have pos (z : Bool × Bool) : p z ≠ 0 := by rw [uniform];norm_num
  have h := support_component_common_entropy p (fun y => ⟨false,pos (false,y)⟩) (1/4)
    (by norm_num) (fun z _ => (uniform z).ge)
  have le := h.2.2.1.2 ⟨m,f,g,err,rfl⟩
  rw [h.2.2.2 pos] at le
  exact le_antisymm le (shannonEntropy_nonneg _)
