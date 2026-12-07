/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyEqInterfaceProfile

/-!
# Tests for uniqueness of the interface profile

The interface profile satisfies all five hypotheses of the uniqueness theorem.
The theorem determines a qualifying profile at both $z = \sqrt 2$ and $z = -\sqrt 2$,
and shows that any two qualifying profiles coincide.

## Source

H. Garcke, K. F. Lam, R. Nürnberg, E. Sitka, *A multiphase Cahn–Hilliard–Darcy model for tumour
growth with necrosis*, Math. Models Methods Appl. Sci. 28 (2018) 525–577, arXiv:1701.06656.
Equation, theorem and section numbers follow arXiv:1701.06656v1.
-/

namespace DomainsTest.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyEqInterfaceProfile

open Filter Topology
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcy
open Domains.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyEqInterfaceProfile

example : interfaceProfile = interfaceProfile := by
  exact eq_interfaceProfile interfaceProfile
    (fun z => (hasDerivAt_interfaceProfile z).differentiableAt)
    hasDerivAt_deriv_interfaceProfile tendsto_interfaceProfile_atBot
    tendsto_interfaceProfile_atTop interfaceProfile_zero

example (φ : ℝ → ℝ) (hφ : Differentiable ℝ φ)
    (hφ' : ∀ z, HasDerivAt (deriv φ) (φ z ^ 3 - φ z) z)
    (hbot : Tendsto φ atBot (𝓝 (-1))) (htop : Tendsto φ atTop (𝓝 1)) (h0 : φ 0 = 0) :
    φ √2 = Real.tanh 1 ∧ φ (-√2) = -Real.tanh 1 := by
  rw [eq_interfaceProfile φ hφ hφ' hbot htop h0]
  have hs : √2 ≠ (0 : ℝ) := Real.sqrt_ne_zero'.mpr (by norm_num)
  simp [interfaceProfile, hs, Real.tanh_neg]

example (φ ψ : ℝ → ℝ) (hφ : Differentiable ℝ φ) (hψ : Differentiable ℝ ψ)
    (hφ' : ∀ z, HasDerivAt (deriv φ) (φ z ^ 3 - φ z) z)
    (hψ' : ∀ z, HasDerivAt (deriv ψ) (ψ z ^ 3 - ψ z) z)
    (hφbot : Tendsto φ atBot (𝓝 (-1))) (hψbot : Tendsto ψ atBot (𝓝 (-1)))
    (hφtop : Tendsto φ atTop (𝓝 1)) (hψtop : Tendsto ψ atTop (𝓝 1))
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) : φ = ψ := by
  exact (eq_interfaceProfile φ hφ hφ' hφbot hφtop hφ0).trans
    (eq_interfaceProfile ψ hψ hψ' hψbot hψtop hψ0).symm

end DomainsTest.Biology.CancerGenomics.MultiphaseCahnHilliardDarcyEqInterfaceProfile
