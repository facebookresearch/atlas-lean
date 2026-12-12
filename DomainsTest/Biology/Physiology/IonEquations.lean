/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.IonEquations

/-!
# Tests of the ion equations of a pump–leak model

A solution has an end time after the initial time and positive initial concentrations.
-/

namespace DomainsTest.Biology.Physiology.IonEquations

open WantedExt.Biology.IonEquationsWanted

example (Na_o K_o Cl_o C_m F R T P gNa gK gCl gKCC2 z : ℝ)
    (w A_m X_i : ℝ → ℝ) (t₀ : ℝ)
    (hw : ContDiff ℝ 1 w) (hw_pos : ∀ t, 0 < w t)
    (hA_m : Continuous A_m) (hA_m_pos : ∀ t, 0 < A_m t)
    (hX_i : Continuous X_i)
    (hNa_o : 0 < Na_o) (hK_o : 0 < K_o) (hCl_o : 0 < Cl_o)
    (hC_m : 0 < C_m) (hF : 0 < F) (hR : 0 < R) (hT : 0 < T) (hP : 0 < P)
    (hgNa : 0 < gNa) (hgK : 0 < gK) (hgCl : 0 < gCl) (hgKCC2 : 0 < gKCC2)
    (Na K Cl : ℝ → ℝ) (τ : WithTop ℝ)
    (h : (ion_equations Na_o K_o Cl_o C_m F R T P gNa gK gCl gKCC2 z w A_m X_i t₀
      hw hw_pos hA_m hA_m_pos hX_i hNa_o hK_o hCl_o hC_m hF hR hT hP
      hgNa hgK hgCl hgKCC2).1 Na K Cl τ) :
    (t₀ : WithTop ℝ) < τ ∧ 0 < Na t₀ ∧ 0 < K t₀ ∧ 0 < Cl t₀ :=
  let h' := ((ion_equations Na_o K_o Cl_o C_m F R T P gNa gK gCl gKCC2 z w A_m X_i t₀
      hw hw_pos hA_m hA_m_pos hX_i hNa_o hK_o hCl_o hC_m hF hR hT hP
      hgNa hgK hgCl hgKCC2).2 Na K Cl τ).mp h
  ⟨h'.1, h'.2.1⟩

end DomainsTest.Biology.Physiology.IonEquations
