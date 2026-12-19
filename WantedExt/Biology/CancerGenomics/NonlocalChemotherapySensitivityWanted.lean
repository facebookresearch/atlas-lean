/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.NonlocalChemotherapySensitivity

/-!
# Sensitivity of the nonlocal chemotherapy state

The target identifies the directional response by the actual linearized system (35).
It does not add a proof of existence, uniqueness or convergence.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.NonlocalChemotherapySensitivityWanted

open MeasureTheory Set
open Domains.Biology.CancerGenomics.NonlocalChemotherapy

/-- The actual weak sensitivity of the nonlocal transport and drug diffusion equations at an
admissible infusion. For any essentially bounded direction the zero-initial system (35) has a
unique weak solution in `C([0,T];L¹(ℝᴺ)) × C([0,T];H¹(ℝᴺ))`. If the direction has a positive
feasible step, it is the limit of the right difference quotients of the actual perturbed system
in these norms. Neither the base infusion nor the direction needs to be optimal. Infeasible
directions at the boundary still define linearized equations but are not claimed to give
admissible difference quotients.

Source: Bouhamidi–El Harraki–Melouani, arXiv:2503.09208v1, Lemmas 4.1–4.2, (35) and (43). The
coefficient assumptions keep the existing model's derivative-integrability bounds `(A10′)`;
the adjoint-specific `(A11)–(A12)` and the cost do not enter the statement. -/
public theorem_wanted sensitivityState_exists_unique_and_identifies_quotients {N : ℕ}
    (M : Model N) (hT : 0 < M.T) (hA : M.Assumptions) (hS : M.SensitivityAssumptions)
    {I : ℝ → ℝ} (hI : I ∈ M.admissibleControls) {p d : ℝ → Space N → ℝ}
    (hstate : M.IsState I p d) (h : ℝ → ℝ) (hh : IsEssBoundedOn M.T h) :
    ∃ ξ η : ℝ → Space N → ℝ, M.IsSensitivityState I p d h ξ η ∧
      (∀ ξ' η', M.IsSensitivityState I p d h ξ' η' → ∀ t ∈ Icc 0 M.T,
        ξ t =ᵐ[volume] ξ' t ∧ η t =ᵐ[volume] η' t) ∧
      (M.FeasibleRightDirection I h → M.SensitivityQuotients I p d h ξ η)

end WantedExt.Biology.CancerGenomics.NonlocalChemotherapySensitivityWanted
