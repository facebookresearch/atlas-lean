/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.LactateDamageControl

/-!
# Optimal chemotherapy and lactate-targeting controls for a brain tumour model

Cavalleri and Miranville's results on the lactate–damage tumour model of
`Domains.Biology.CancerGenomics.LactateDamageControl`: the state system is well posed, with an
energy estimate and Lipschitz dependence on the controls on bounded sets of controls
(Theorem 2.6); the damage stays strictly inside `(0, 1)` (Proposition 2.8); and the tracking cost
(1.4) has a minimizer over the admissible controls (Theorem 3.1).

The statements take controls whose lactate-targeting component `χ₂` is nonnegative (for the
optimal control problem, a nonnegative lower threshold `χ̲₂ ≥ 0`), and give the lactate bound
`σ ≤ M` with a constant `M` uniform over each bounded set of such controls.

## References

* G. Cavalleri, A. Miranville, "Optimal control on a brain tumor growth model with lactate
  metabolism, viscoelastic effects, and tissue damage", *Discrete Contin. Dyn. Syst. Ser. B* 32
  (2026), 219–245, <https://doi.org/10.3934/dcdsb.2025129>. Numbering follows the preprint
  arXiv:2503.17049v1: Definition 2.5, Theorem 2.6, Proposition 2.8 and Theorem 3.1.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.LactateDamageControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.LactateDamageControlWanted

/-- **Existence and uniqueness of weak solutions of the lactate–damage system** (Cavalleri and
Miranville, Theorem 2.6 (i)). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`), and let `χ = (χ₁, χ₂)` be a control in
`U = [L²(0, T; H¹(Ω)) ∩ L^∞(Q)] × L^∞(Q)` (`Model.IsControl`) with `χ₂ ≥ 0` almost everywhere in
`Q`. Then the state system has a weak solution `s` (`Model.IsWeakSolution`, the source's
Definition 2.5, which includes `0 ≤ σ ≤ M` for some constant `M` and `β(z) ∈ L²(Q)`), and any two
weak solutions for `χ` have the same tumour density `φ`, lactate `σ`, displacement `u` and damage
`z` almost everywhere in `Q`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Theorem 2.6 (i) and Definition 2.5. -/
public theorem_wanted existsUnique_weakSolution {d : ℕ} (P : Model d) (hP : P.Hypotheses)
    (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (hχ : P.IsControl χ)
    (hχ₂ : ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), 0 ≤ χ.2 y.1 y.2) :
    (∃ s : State d, P.IsWeakSolution χ s) ∧
      ∀ s s' : State d, P.IsWeakSolution χ s → P.IsWeakSolution χ s' →
        ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)),
          s.φ y.1 y.2 = s'.φ y.1 y.2 ∧ s.σ y.1 y.2 = s'.σ y.1 y.2 ∧
            s.u y.1 y.2 = s'.u y.1 y.2 ∧ s.z y.1 y.2 = s'.z y.1 y.2

/-- **Energy estimate and lactate bound for the lactate–damage system** (Cavalleri and
Miranville, Theorem 2.6 (i)–(ii)). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`), with a `C³` defining function `ρ` of the domain `Ω`. For every `R` there is
a constant `C` such that every weak solution `s`
(`Model.IsWeakSolution`) for a control `χ` with `Model.ControlBound R χ` (a bounded set of `U`)
and `χ₂ ≥ 0` almost everywhere in `Q` has the regularity
`φ ∈ H¹(0, T; H¹) ∩ L^∞(0, T; H²) ∩ L²(0, T; H³)`, `u ∈ W^{1,∞}(0, T; H²)`,
`z ∈ H¹(0, T; H¹) ∩ L^∞(0, T; H²)` with every norm of the estimate (2.27) at most `C`
(`Model.EnergyBound C s`), and its lactate satisfies `σ ≤ C` almost everywhere in `Q`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Theorem 2.6 (i)–(ii), estimate (2.27), and Definition 2.5. -/
public theorem_wanted weakSolution_energyBound {d : ℕ} (P : Model d) (hP : P.Hypotheses)
    (hρ3 : ContDiff ℝ 3 P.dom.ρ) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d),
      P.ControlBound R χ →
      (∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), 0 ≤ χ.2 y.1 y.2) →
      P.IsWeakSolution χ s →
        P.EnergyBound C s ∧ ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), s.σ y.1 y.2 ≤ C

/-- **Lipschitz dependence of the lactate–damage state on the controls** (Cavalleri and
Miranville, Theorem 2.6 (iii)). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`). For every `R` there is a constant `C` such that, for controls `χ, χ'` with
`Model.ControlBound R χ`, `Model.ControlBound R χ'`, and `χ₂ ≥ 0`, `χ₂' ≥ 0` almost everywhere in
`Q`, and weak solutions `s` for `χ` and `s'` for `χ'` (`Model.IsWeakSolution`), the differences
satisfy `‖φ - φ'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)} + ‖σ - σ'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)}
+ ‖u - u'‖_{H¹(0,T;H¹)} + ‖z - z'‖_{L^∞(0,T;L²) ∩ L²(0,T;H¹)} ≤ C ‖χ - χ'‖_{L²(Q)}`, each
component norm separately (`Model.DifferenceBound`).

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Theorem 2.6 (iii). -/
public theorem_wanted weakSolution_lipschitz_dependence {d : ℕ} (P : Model d)
    (hP : P.Hypotheses) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ (χ χ' : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s s' : State d),
      P.ControlBound R χ → P.ControlBound R χ' →
      (∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), 0 ≤ χ.2 y.1 y.2) →
      (∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), 0 ≤ χ'.2 y.1 y.2) →
      P.IsWeakSolution χ s → P.IsWeakSolution χ' s' → P.DifferenceBound C χ χ' s s'

/-- **Strict separation of the damage from 0 and 1** (Cavalleri and Miranville,
Proposition 2.8). Let the model `P` satisfy the hypotheses (H1)–(H9) (`Model.Hypotheses`). For
every `R` there are constants `0 < r₁ ≤ r₂ < 1` such that every weak solution `s`
(`Model.IsWeakSolution`) for a control `χ` with `Model.ControlBound R χ` has
`r₁ ≤ z ≤ r₂` almost everywhere in `Q`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Proposition 2.8. -/
public theorem_wanted weakSolution_damage_separation {d : ℕ} (P : Model d) (hP : P.Hypotheses) :
    ∀ R : ℝ, ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ ≤ r₂ ∧ r₂ < 1 ∧
      ∀ (χ : (ℝ → E d → ℝ) × (ℝ → E d → ℝ)) (s : State d),
        P.ControlBound R χ → P.IsWeakSolution χ s →
          ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), r₁ ≤ s.z y.1 y.2 ∧ s.z y.1 y.2 ≤ r₂

/-- **Existence of optimal chemotherapy and lactate-targeting controls** (Cavalleri and
Miranville, Theorem 3.1). Let the model `P` satisfy the hypotheses (H1)–(H9)
(`Model.Hypotheses`), the cost data `Cd` the hypotheses (H10)–(H12) (`CostData.Hypotheses`), and
the admissible-set data `Ad` the conditions `C_ad > 0`, thresholds in `L^∞(Q)` and `U_ad`
nonempty (`AdmissibleData.Hypotheses`), with the lower threshold `χ̲₂ ≥ 0` almost everywhere in
`Q`. Then there are an admissible control `χ ∈ U_ad` (`AdmissibleData.admissible`) and a weak
solution `s` for `χ` (`Model.IsWeakSolution`) such that `𝒥(s, χ) ≤ 𝒥(s', χ')` (`Model.cost`) for
every admissible control `χ'` and every weak solution `s'` for `χ'`.

Source: G. Cavalleri, A. Miranville, *DCDS-B* 32 (2026), 219–245, arXiv:2503.17049v1,
Theorem 3.1, with the problem (3.3) and the cost (1.4). -/
public theorem_wanted exists_optimal_control {d : ℕ} (P : Model d) (hP : P.Hypotheses)
    (Cd : CostData d) (hCd : Cd.Hypotheses P) (Ad : AdmissibleData d) (hAd : Ad.Hypotheses P)
    (hlo₂ : ∀ᵐ y ∂(volume.restrict (P.dom.cylinder P.T)), 0 ≤ Ad.lo₂ y.1 y.2) :
    ∃ χ ∈ Ad.admissible P, ∃ s : State d, P.IsWeakSolution χ s ∧
      ∀ χ' ∈ Ad.admissible P, ∀ s' : State d, P.IsWeakSolution χ' s' →
        P.cost Cd s χ ≤ P.cost Cd s' χ'

end WantedExt.Biology.CancerGenomics.LactateDamageControlWanted
