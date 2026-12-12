/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AsymmetricWindowLagTomography
import Mathlib.Tactic

open Finset InformationTheory

-- Reversing a lag kernel is invisible on every square window. If the lag-one
-- correlations differ, at least one extended window distinguishes it.
example (c : ℤ → ℝ) (asym : c 1≠c (-1)) :
    let d := fun j : ℤ => c (-j)
    let K := fun (v : ℤ → ℝ) (m n : ℕ) => ∑ i ∈ range m,∑ j ∈ range n,v ((j:ℤ)-i)
    (∀ n,K c n n=K d n n) ∧ ¬∀ n,K c n (n+1)-K c n n=K d n (n+1)-K d n n := by
  intro d K
  have h := asymmetric_window_lag_tomography c d
  have sq : ∀ n,K c n n=K d n n := h.2.2.1.mpr ⟨by simp [d],fun j => by simp [d,add_comm]⟩
  refine ⟨sq,?_⟩; intro ext
  have e := h.2.2.2.mp (fun n => ⟨sq n,ext n⟩)
  exact asym (congrFun e 1)
