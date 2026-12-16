/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.PrimitiveQuotientEndpoint

open Set Filter MeasureTheory
open scoped Topology

-- A negative limiting numerator obstructs absolute integrability just as a positive one does.
example (f : ℝ → ℝ) (hf : Tendsto f atTop (𝓝 (-2 : ℝ))) :
    ¬IntegrableOn (fun x ↦ f x / x) (Ici 5) := by
  intro hi
  exact (by norm_num : (-2 : ℝ) ≠ 0) (Real.limit_eq_zero_of_integrableOn_div_id hf hi)

-- A finite limit at the threshold zero is permitted, including on a ray containing zero.
example (c : ℝ) (h : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) atTop (𝓝 c)) : c = 0 := by
  apply Real.limit_eq_zero_of_integrableOn_div_id (a := -1) h
  simp

-- The counterexample refutes even a criterion stated in terms of Lean's actual derivative.
example : ∃ f : ℝ → ℝ, f 1 = 0 ∧ IntegrableOn (deriv f) (Ici 1) ∧
    ¬IntegrableOn (fun x ↦ f x / x) (Ici 1) := by
  obtain ⟨f, d, _, h1, hd, _, _, hi, hq⟩ := Real.exists_integrable_derivative_not_integrable_div_id
  exact ⟨f, h1, hi.congr_fun (fun x hx ↦ (hd x hx).deriv.symm) measurableSet_Ici, hq⟩
