/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Finance.OrliczUtilityDual
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# Structural results for utility Orlicz spaces

The targets here concern the Luxemburg norm and its norm dual, rather than the utility
optimization theorem.
-/

@[expose] public section

open MeasureTheory OrliczUtility
open scoped ENNReal

namespace MeasureTheory.Orlicz

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The loss function of the given utility is a Young function.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1.1, electronic reprint p. 10)][biagini2008orlicz]. -/
theorem_wanted lossYoung_isOrliczYoungFunction (U : Utility) :
    IsOrliczYoungFunction (lossYoung U)

/-- The Orlicz subspace with the Luxemburg norm is a Banach lattice: the real gauge supplies
all norm axioms, its metric is complete, the ambient lattice operations stay in the subspace,
and the norm is monotone under domination of absolute values.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1, electronic reprint p. 9)][biagini2008orlicz]. -/
theorem_wanted luxemburg_banachLattice [IsProbabilityMeasure P] {ψ : ℝ → ℝ≥0∞}
    (hψ : IsOrliczYoungFunction ψ) :
    let E := space P ψ hψ
    letI : Norm E := ⟨fun f => (luxemburgGauge P ψ f.val).toReal⟩
    (∃ h : NormedSpace.Core ℝ E,
      @CompleteSpace E (NormedAddCommGroup.ofCore h).toUniformSpace) ∧
    (∀ f g : E, f.val ⊔ g.val ∈ E ∧ f.val ⊓ g.val ∈ E) ∧
    ∀ f g : E, |f.val| ≤ |g.val| → ‖f‖ ≤ ‖g‖

/-- If the utility's lower endpoint is finite, its Orlicz space is exactly the class of
essentially bounded random variables.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.1.1, finite endpoint, reprint pp. 10–11)][biagini2008orlicz]. -/
theorem_wanted lossSpace_eq_essentiallyBounded [IsProbabilityMeasure P] (U : Utility)
    (hU : IsOrliczYoungFunction (lossYoung U)) (finiteEndpoint : U.a ≠ ⊥) (f : Ω →ₘ[P] ℝ) :
    f ∈ LossSpace P U hU ↔ MemLp (fun ω => f ω) ∞ P

end MeasureTheory.Orlicz

namespace OrliczUtility

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Utility} {hU : IsOrliczYoungFunction (lossYoung U)}

/-- Each bounded linear functional decomposes uniquely into its order-continuous and
lattice-disjoint parts.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.2, regular/singular bands, reprint pp. 12–13)][biagini2008orlicz]. -/
theorem_wanted existsUnique_regular_singular_split (z : lossDual P U hU) :
    ∃! q : lossDual P U hU × lossDual P U hU, IsDualSplit z q.1 q.2

/-- A nonnegative regular functional integrates against a finite positive measure absolutely
continuous with respect to `P`, hence has a Radon–Nikodym density for its action on the space.

Source: [Biagini and Frittelli, *A unified framework for utility maximization problems:
an Orlicz space approach* (§2.2, regular density, electronic reprint p. 13)][biagini2008orlicz]. -/
theorem_wanted exists_regularPart_measure (r : lossDual P U hU) (hr : IsRegular r)
    (hpos : ∀ f : LossSpace P U hU, 0 ≤ f → 0 ≤ r.val f) :
    ∃ Q : Measure Ω, RepresentsRegularPart Q r

end OrliczUtility
