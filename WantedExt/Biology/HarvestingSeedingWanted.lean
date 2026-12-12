/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.HarvestingSeedingGrid

/-! # Analytic targets for singular harvesting and seeding

The local lower-contact condition and drift bound are recorded as wanted.
Verification uses the finite-jump obstacle needed for the drift argument, not
an inference from local gradient constraints for mixed jumps. The unrestricted
full viscosity and bare grid convergence assertions are not assumed here.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, §2 and Appendices A–B.
-/

@[expose] public section

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace WantedExt.Biology.HarvestingSeedingWanted

open Domains.Biology.Ecology.SingularHarvesting

/-- The value comparison uses the transfer prices at the starting stock, not
at the destination. Adding the transfer to the continuation's time-zero control,
as in the printed proof of Proposition A.3, can reprice its initial trade.

A proof can instead transfer, wait a short time with no control, and restart a
fixed continuation using future Brownian increments. On a bounded event where
the waiting stock is close to the destination, combine the reset with the
continuation's initial trade in one jump. The reset tends to zero, and its
pre-jump stock tends to the destination, so continuity controls the pricing
error. The restart and these estimates, including preservation of the defined
gross-payoff domain, are part of the wanted argument.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Proposition 2.4(a), Eq. (2.6). -/
theorem_wanted transfer_value_comparison {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω}
    (m : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ms)
    (W : Process d Ω) (hW : BrownianInformation P F W) (hm : Standing m P F W)
    (x y : Stock d) (hx : x ∈ orthant d) (hy : y ∈ orthant d) :
    value m P F W y + (transferReward m x y : EReal) ≤ value m P F W x

/-- Finiteness at zero implies finiteness on the orthant and global Lipschitz
continuity, using the two directions of the transfer comparison. This relies
on a restart that accounts for the continuation's initial trade rather than
merging it into the original transfer.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Proposition 2.4(b), Appendix A.3. -/
theorem_wanted finite_at_origin_lipschitz {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω}
    (m : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ms)
    (W : Process d Ω) (hW : BrownianInformation P F W) (hm : Standing m P F W)
    (h0 : value m P F W 0 < ⊤) :
    (∀ x ∈ orthant d, value m P F W x < ⊤) ∧
    ∃ K : ℝ≥0, LipschitzOnWith K (fun x => (value m P F W x).toReal) (orthant d)

/-- Under the stated upper drift bound the affine supersolution gives a
finite upper bound for the value. This candidate also satisfies the genuine
finite-jump obstacle, even when actions on different species mix.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Proposition 2.6, Appendix A.4. -/
theorem_wanted value_affine_upper_bound {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω}
    (m : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ms)
    (W : Process d Ω) (hW : BrownianInformation P F W) (hm : Standing m P F W)
    (C : ℝ) (hC : 0 < C) (hb : ∀ x ∈ orthant d, ∀ i, m.drift x i ≤ m.discount * x i + C) :
    ∃ M > 0, ∀ x ∈ orthant d, value m P F W x ≤ (affineBarrier m M x : EReal)

/-- The lower-contact half of the viscosity result follows from the ability to
wait and to make individual interventions. The waiting comparison uses an
admissible restart with future Brownian increments and the post-wait price,
not the literal time-zero splice in A.3. The upper-contact proof in A.7 also
uses the unsupported mixed-jump estimate, so it is not asserted here for the
unrestricted mixed-jump objective.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Proposition A.5 and Eq. (A.12). -/
theorem_wanted value_lower_contact {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω}
    (m : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ms)
    (W : Process d Ω) (hW : BrownianInformation P F W) (hm : Standing m P F W)
    (hv : ∀ x ∈ orthant d, value m P F W x < ⊤) :
    ∀ x ∈ openOrthant d, ∀ Φ : Stock d → ℝ, ContDiff ℝ 2 Φ →
      Φ x = (value m P F W x).toReal →
      IsLocalMinOn (fun y => (value m P F W y).toReal - Φ y) (openOrthant d) x →
        smoothQVI m Φ x ≤ 0

/-- A verification candidate is nonnegative, twice continuously differentiable
up to the state boundary, and satisfies both the local QVI and the finite-jump
obstacle. The latter is not implied by the printed assumptions for mixed jumps.

Derived here with a smooth ambient neighborhood to interpret the boundary derivatives.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Theorem 2.10 and Eq. (A.7).
-/
def IsVerificationBarrier {d : ℕ} (m : Model d) (Φ : Stock d → ℝ) : Prop :=
  (∃ U : Set (Stock d), IsOpen U ∧ orthant d ⊆ U ∧ ContDiffOn ℝ 2 Φ U) ∧
    (∀ x ∈ orthant d, 0 ≤ Φ x ∧ smoothQVI m Φ x ≤ 0) ∧ JumpDominates m Φ

/-- The verification upper bound with the actual jump obstacle in place of the
unsupported inequality for mixed jumps. The remaining stochastic step is the
localized Itô calculation and the passage to the infinite horizon; neither uses
the time-zero splice of the transfer comparison.

Derived here by repairing the jump estimate used in the proof of Theorem A.2(a).

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Theorem 2.10(a), Eqs. (A.5)–(A.7).
-/
theorem_wanted verification_upper_bound {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω}
    (m : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ms)
    (W : Process d Ω) (hW : BrownianInformation P F W) (hm : Standing m P F W)
    (Φ : Stock d → ℝ) (hΦ : IsVerificationBarrier m Φ) :
    ∀ x ∈ orthant d, value m P F W x ≤ (Φ x : EReal)

/-- The candidate equality conditions along the proposed optimal state:
closure of the strict waiting region, vanishing continuous intervention gaps,
matching increments for *both* jumps, and the discounted terminal condition.

Derived here following the proof of Theorem A.2(b), using `δ` and not the
undefined `r`, and pricing both harvest and seed jumps at the pre-jump stock.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Theorem 2.10(b), proof of A.2(b).
-/
def SaturatesBarrier {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (m : Model d) (P : Measure Ω)
    (Φ : Stock d → ℝ) (x : Stock d) (X : Process d Ω) (Y Z : Cumulative d Ω) : Prop :=
  let C := {y ∈ orthant d | noIntervention m y (gradient Φ y)}
  (∀ y ∈ C, discountedGenerator m y (Φ y) (gradient Φ y) (hessian Φ y) = 0) ∧
    (∀ᵐ ω ∂P,
      (∀ᵐ s ∂(volume.restrict (Ici (0 : ℝ))), X s.toNNReal ω ∈ closure C) ∧
      (∀ t ≥ (0 : ℝ),
        (∑ i, ∫ s in Icc 0 t,
          gradient Φ (X s.toNNReal ω) i - m.harvestPrice (X s.toNNReal ω) i
            ∂(continuousPart (Y ω i))) = 0 ∧
        (∑ i, ∫ s in Icc 0 t,
          m.seedCost (X s.toNNReal ω) i - gradient Φ (X s.toNNReal ω) i
            ∂(continuousPart (Z ω i))) = 0) ∧
      ∀ s ≥ (0 : ℝ), Φ (X s.toNNReal ω) - Φ (preStock x X s ω) =
        -jumpPayoff m (preStock x X s ω) (controlJump Y s ω) (controlJump Z s ω)) ∧
    Tendsto (fun N : ℕ => ∫⁻ ω, ENNReal.ofReal
      (Real.exp (-m.discount * stoppedHorizon X N ω) *
        Φ (X (stoppedHorizon X N ω).toNNReal ω)) ∂P) atTop (𝓝 0)

/-- A candidate satisfying the corrected barrier and equality conditions equals
 the value at the initial stock and the specified admissible control is optimal.
 It does not assert the existence of an optimal reflected control.

Derived here from the stopped verification proof with the genuine jump bound.

Source: Hening et al., <https://arxiv.org/abs/1810.05609v1>, Theorem 2.10(b), proof of A.2(b).
-/
theorem_wanted verification_attainment {d : ℕ} {Ω : Type*} {ms : MeasurableSpace Ω}
    (m : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 ms)
    (W : Process d Ω) (hW : BrownianInformation P F W) (hm : Standing m P F W)
    (Φ : Stock d → ℝ) (hΦ : IsVerificationBarrier m Φ)
    (x : Stock d) (hx : x ∈ orthant d) (X : Process d Ω) (Y Z : Cumulative d Ω)
    (hA : IsAdmissible m P F W x Y Z X) (hPay : HasPayoff P m x X Y Z)
    (hSat : SaturatesBarrier m P Φ x X Y Z) :
    value m P F W x = (Φ x : EReal) ∧ payoff P m x X Y Z = value m P F W x

end WantedExt.Biology.HarvestingSeedingWanted
