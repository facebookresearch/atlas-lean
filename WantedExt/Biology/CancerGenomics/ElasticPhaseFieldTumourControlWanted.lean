/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl

/-!
# Sparse optimal drug schedules in an elastic phase-field tumour model

Garcke, Lam and Signori's results on the optimal control problem of
`Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl`: the state system is well posed
for every admissible control (Theorem 1), an optimal control exists (Theorem 2), every optimal
control has a unique adjoint state and satisfies the first-order optimality system
(Theorems 3 and 6), its drug schedules vanish exactly where their sensitivities stay below the
`L¹` weights (Theorem 7), and large enough `L¹` weights make the zero schedule optimal
(Corollary 5.1).

## References

* H. Garcke, K. F. Lam and A. Signori, "Sparse optimal control of a phase field tumour model with
  mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580,
  <https://doi.org/10.1137/20M1372093>. Results are numbered as in the preprint
  arXiv:2010.03767v1: Theorems 1, 2, 3, 6 and 7 and Corollary 5.1, with the admissible sets (2.2)
  and (5.1).
-/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ElasticPhaseFieldTumourControlWanted

/-- **Well-posedness of the elastic phase-field tumour system.** Let `P` satisfy the hypotheses
(A1)–(A8) together with the domain hypotheses and the control bounds (`P.Assumptions`), and let
`w` be an admissible control (`P.Admissible w`). Then the state system has a weak solution `X`
(`P.IsWeakSolution w X`), and any two weak solutions `X`, `X'` for `w` have `φ`, `μ`, `σ` and every
displacement component `u i` equal almost everywhere on `Q = (0, T) × Ω`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorem 1.
-/
theorem_wanted existsUnique_weakSolution {d : ℕ} (P : ControlProblem d) (hP : P.Assumptions)
    {w : Control d} (hw : P.Admissible w) :
    (∃ X, P.IsWeakSolution w X) ∧
      ∀ X X', P.IsWeakSolution w X → P.IsWeakSolution w X' →
        Function.uncurry X.φ =ᵐ[cylMeasure P.T P.Ω] Function.uncurry X'.φ ∧
        Function.uncurry X.μ =ᵐ[cylMeasure P.T P.Ω] Function.uncurry X'.μ ∧
        Function.uncurry X.σ =ᵐ[cylMeasure P.T P.Ω] Function.uncurry X'.σ ∧
        ∀ i, Function.uncurry (X.u i) =ᵐ[cylMeasure P.T P.Ω] Function.uncurry (X'.u i)

/-- **Existence of an optimal therapy in the elastic phase-field tumour model.** Let `P` satisfy
the hypotheses (A1)–(A8) together with the domain hypotheses and the control bounds
(`P.Assumptions`). Then there are an admissible control `w` and a weak solution `X` for `w` that
minimize the cost over all admissible controls and their weak solutions (`P.IsOptimal w X`).

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorem 2,
with the admissible sets (2.2) and (5.1). -/
theorem_wanted exists_isOptimal {d : ℕ} (P : ControlProblem d) (hP : P.Assumptions) :
    ∃ w X, P.IsOptimal w X

/-- **Sparsity of optimal drug schedules in an elastic phase-field tumour model.** Let `P` satisfy
the hypotheses (A1)–(A8) together with the domain hypotheses and the control bounds
(`P.Assumptions`), and let the admissible control `w` with weak solution `X` be optimal
(`P.IsOptimal w X`). Then:

* the adjoint system for `w` and `X` has a weak solution (`P.IsAdjoint w X Y`), and any two weak
  solutions `Y`, `Y'` have `p`, `q`, `r` and every component `s i` equal almost everywhere on
  `Q = (0, T) × Ω`;
* for every weak solution `Y` of the adjoint system, `w`, `X` and `Y` satisfy the first-order
  optimality system (`P.FirstOrderConditions w X Y`);
* if `γ₂ > 0` and `γ₄ > 0`, then for almost every `t ∈ (0, T)`, `w₂(t) = 0` exactly when
  `∫_Ω k(φ(t, x)) p(t, x) dx ≤ γ₄`;
* if `γ₃ > 0` and `γ₅ > 0`, then for almost every `t ∈ (0, T)`, `w₃(t) = 0` exactly when
  `∫_Ω h(φ(t, x)) r(t, x) dx ≥ -γ₅`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Theorems 3,
6 and 7, (4.1)–(4.2), (4.15)–(4.16) and (5.3)–(5.4). -/
theorem_wanted isOptimal_adjoint_firstOrder_sparsity {d : ℕ} (P : ControlProblem d)
    (hP : P.Assumptions) {w : Control d} {X : State d} (hw : P.IsOptimal w X) :
    (∃ Y, P.IsAdjoint w X Y) ∧
    (∀ Y Y', P.IsAdjoint w X Y → P.IsAdjoint w X Y' →
      Function.uncurry Y.p =ᵐ[cylMeasure P.T P.Ω] Function.uncurry Y'.p ∧
      Function.uncurry Y.q =ᵐ[cylMeasure P.T P.Ω] Function.uncurry Y'.q ∧
      Function.uncurry Y.r =ᵐ[cylMeasure P.T P.Ω] Function.uncurry Y'.r ∧
      ∀ i, Function.uncurry (Y.s i) =ᵐ[cylMeasure P.T P.Ω] Function.uncurry (Y'.s i)) ∧
    ∀ Y, P.IsAdjoint w X Y →
      P.FirstOrderConditions w X Y ∧
      (0 < P.γ₂ → 0 < P.γ₄ → ∀ᵐ t ∂volume.restrict (Ioo 0 P.T),
        (w.w₂ t = 0 ↔ ∫ x in P.Ω, P.k (X.φ t x) * Y.p t x ≤ P.γ₄)) ∧
      (0 < P.γ₃ → 0 < P.γ₅ → ∀ᵐ t ∂volume.restrict (Ioo 0 P.T),
        (w.w₃ t = 0 ↔ -P.γ₅ ≤ ∫ x in P.Ω, P.h (X.φ t x) * Y.r t x))

/-- **Large `L¹` weights switch the cytotoxic drug off.** Let `P` satisfy the hypotheses (A1)–(A8)
together with the domain hypotheses and the control bounds (`P.Assumptions`), and let `γ₂ > 0`.
Then there is `γ⋆ > 0` such that for every `γ₄ > γ⋆`, every optimal control `w` (with weak solution
`X`) of the problem `P` with `γ₄` in place of its weight has `w₂ = 0` almost everywhere on
`(0, T)`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Corollary
5.1 and its proof. -/
theorem_wanted exists_gamma₄_isOptimal_w₂_eq_zero {d : ℕ} (P : ControlProblem d)
    (hP : P.Assumptions) (hγ₂ : 0 < P.γ₂) :
    ∃ γStar > 0, ∀ γ₄ > γStar, ∀ (w : Control d) (X : State d),
      ({ P with γ₄ := γ₄ } : ControlProblem d).IsOptimal w X →
        w.w₂ =ᵐ[volume.restrict (Ioo 0 P.T)] 0

/-- **Large `L¹` weights switch the nutrient-modulating drug off.** Let `P` satisfy the hypotheses
(A1)–(A8) together with the domain hypotheses and the control bounds (`P.Assumptions`), and let
`γ₃ > 0` and `β > 0`. Then there is `γ⋆ > 0` such that for every `γ₅ > γ⋆`, every optimal control
`w` (with weak solution `X`) of the problem `P` with `γ₅` in place of its weight has `w₃ = 0`
almost everywhere on `(0, T)`.

Source: H. Garcke, K. F. Lam, A. Signori, "Sparse optimal control of a phase field tumour model with
mechanical effects", *SIAM J. Control Optim.* 59 (2021), 1555–1580 (arXiv:2010.03767v1), Corollary
5.1 and its proof. -/
theorem_wanted exists_gamma₅_isOptimal_w₃_eq_zero {d : ℕ} (P : ControlProblem d)
    (hP : P.Assumptions) (hγ₃ : 0 < P.γ₃) (hβ : 0 < P.β) :
    ∃ γStar > 0, ∀ γ₅ > γStar, ∀ (w : Control d) (X : State d),
      ({ P with γ₅ := γ₅ } : ControlProblem d).IsOptimal w X →
        w.w₃ =ᵐ[volume.restrict (Ioo 0 P.T)] 0

end WantedExt.Biology.CancerGenomics.ElasticPhaseFieldTumourControlWanted
