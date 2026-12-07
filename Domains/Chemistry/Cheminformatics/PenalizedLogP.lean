/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Penalized octanol–water partition coefficient

The dimensionless objective to maximize is the estimated base-ten `logP` minus the synthetic
accessibility score minus the number of perceived rings with more than six atoms. In the molecular
benchmark the accessibility score lies in `[1, 10]`, with higher scores indicating harder synthesis.
The caller supplies one size per ring from a fixed ring-perception convention. Equal sizes can
belong to distinct rings. Comparing molecules also requires using the same descriptor models.

The formula below accepts arbitrary real descriptor values and arbitrary multisets of natural
sizes; it does not perceive rings or assert that a molecule realizes the inputs. With accessibility
fixed and the large-ring count zero, the score tends to `+∞` as real `logP` tends to `+∞`.
This limit does not assert that any set of molecules attains arbitrarily high scores.

## Reference

- A. Nigam, R. Pollice and A. Aspuru-Guzik, *Parallel tempered genetic algorithm guided by deep
  neural networks for inverse molecular design*, Digital Discovery 1 (2022), 390–404,
  [Eq. (1) and the following paragraph](https://doi.org/10.1039/d2dd00003b).
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.PenalizedLogP

/-- For any multiset of natural sizes, count entries strictly greater than six, with multiplicity.
For a molecule the entries must be sizes of distinct rings under one chosen perception convention;
no graph or accessibility score is needed for the count itself. -/
def ringPenalty (ringSizes : Multiset ℕ) : ℕ :=
  (ringSizes.filter (6 < ·)).card

/-- The unweighted objective on any real `logP` and `saScore` and any natural `largeRingCount`.
In the molecular benchmark `logP` estimates the base-ten log partition coefficient, `saScore` is in
`[1, 10]`, and `largeRingCount` counts rings larger than six under a fixed convention. -/
noncomputable def penalizedLogP (logP saScore : ℝ) (largeRingCount : ℕ) : ℝ :=
  logP - saScore - (largeRingCount : ℝ)

/-- Evaluate the objective on arbitrary real descriptors and a multiset of natural ring sizes.
For chemical use, `saScore` is in `[1, 10]` and `ringSizes` lists one size per perceived ring in
the chosen convention. The formula does not enforce either assumption. -/
noncomputable def penalizedLogPFromRings (logP saScore : ℝ) (ringSizes : Multiset ℕ) : ℝ :=
  penalizedLogP logP saScore (ringPenalty ringSizes)

/-- The empty multiset has penalty zero. This includes an acyclic molecule whenever the perception
convention returns only cycles, and needs no hypothesis on the real descriptors. -/
@[simp] theorem ringPenalty_zero : ringPenalty 0 = 0 := by
  simp [ringPenalty]

/-- For every multiset of natural sizes, the penalty vanishes exactly when every entry is at most
six. Applied to a molecule this tests the rings returned by its convention, not all graph cycles. -/
theorem ringPenalty_eq_zero_iff (ringSizes : Multiset ℕ) :
    ringPenalty ringSizes = 0 ↔ ∀ n ∈ ringSizes, n ≤ 6 := by
  simp only [ringPenalty, Multiset.card_eq_zero, Multiset.filter_eq_nil, not_lt]

/-- For any two multisets of sizes the penalty of their multiset sum is the sum of the penalties.
This combines lists of perceived rings with multiplicity; it makes no assertion about joining
molecular graphs or about either real descriptor. -/
@[simp] theorem ringPenalty_add (r₁ r₂ : Multiset ℕ) :
    ringPenalty (r₁ + r₂) = ringPenalty r₁ + ringPenalty r₂ := by
  simp [ringPenalty, Multiset.filter_add]

/-- If the perceived sizes are exactly seven and seven, the two rings contribute two units,
regardless of the real descriptors. Equal size does not identify the two occurrences. -/
theorem ringPenalty_two_sevens : ringPenalty {7, 7} = 2 := by decide

/-- If the only perceived ring has eight atoms, its contribution is one, regardless of the real
descriptors: the penalty counts this ring once, not its two atoms in excess of six. -/
theorem ringPenalty_one_eight : ringPenalty {8} = 1 := by decide

/-- If every supplied size is at most six, arbitrary real descriptors give `logP - saScore`.
For a molecular score the list is perceived in one convention and `saScore` lies in `[1, 10]`. -/
theorem penalizedLogPFromRings_of_forall_le_six (logP saScore : ℝ) (ringSizes : Multiset ℕ)
    (h : ∀ n ∈ ringSizes, n ≤ 6) :
    penalizedLogPFromRings logP saScore ringSizes = logP - saScore := by
  simp [penalizedLogPFromRings, (ringPenalty_eq_zero_iff ringSizes).mpr h, penalizedLogP]

/-- At any fixed real accessibility score and natural ring count, the objective strictly increases
with real `logP`. Neither a molecular realization nor the chemical `[1, 10]` range is needed. -/
theorem penalizedLogP_strictMono_logP (saScore : ℝ) (r : ℕ) :
    StrictMono (fun logP ↦ penalizedLogP logP saScore r) :=
  fun _ _ h ↦ sub_lt_sub_right (sub_lt_sub_right h saScore) r

/-- For fixed real `logP` and natural ring count, increasing the real accessibility score strictly
decreases the objective, both inside the chemical range `[1, 10]` and outside it. -/
theorem penalizedLogP_strictAnti_saScore (logP : ℝ) (r : ℕ) :
    StrictAnti (fun saScore ↦ penalizedLogP logP saScore r) :=
  fun _ _ h ↦ sub_lt_sub_right (sub_lt_sub_left h logP) r

/-- For any fixed real descriptors, increasing the natural count strictly decreases the objective.
Molecular counts use a fixed ring convention; the inequality needs no such model. -/
theorem penalizedLogP_strictAnti_largeRingCount (logP saScore : ℝ) :
    StrictAnti (penalizedLogP logP saScore) :=
  fun _ _ h ↦ sub_lt_sub_left (Nat.cast_lt.mpr h) _

/-- For real `logP`, a natural ring count `r`, and `saScore` in the chemical range `[1, 10]`,
the upper bound is `logP - 1 - r`, hence at most `logP - 1`. The unrestricted formula need not
satisfy the first bound when `saScore < 1`. -/
theorem penalizedLogP_upper_bounds (logP saScore : ℝ) (r : ℕ) (h : saScore ∈ Set.Icc 1 10) :
    penalizedLogP logP saScore r ≤ logP - 1 - r ∧ logP - 1 - r ≤ logP - 1 :=
  ⟨sub_le_sub_right (sub_le_sub_left h.1 _) _, sub_le_self _ (Nat.cast_nonneg r)⟩

/-- For real `logP`, a natural ring count `r`, and `saScore` in the chemical range `[1, 10]`,
the score is at least `logP - 10 - r`. This need not hold for the real extension above `10`. -/
theorem penalizedLogP_lower_bound (logP saScore : ℝ) (r : ℕ) (h : saScore ∈ Set.Icc 1 10) :
    logP - 10 - r ≤ penalizedLogP logP saScore r :=
  sub_le_sub_right (sub_le_sub_left h.2 _) _

/-- With any fixed real accessibility score and no large rings, the objective tends to positive
infinity as real `logP` does. This concerns free descriptor values, not the existence of molecules
with arbitrarily high scores. -/
theorem tendsto_penalizedLogP_zero_atTop (saScore : ℝ) :
    Filter.Tendsto (fun logP ↦ penalizedLogP logP saScore 0) Filter.atTop Filter.atTop := by
  refine le_iInf fun b ↦ Filter.le_principal_iff.mpr ?_
  exact (Filter.eventually_ge_atTop (b + saScore)).mono fun p hp ↦ by
    simpa [penalizedLogP] using (le_sub_iff_add_le.mpr hp : b ≤ p - saScore)

/-- For any two pairs of real descriptors and natural ring counts, the second objective is at
least the first exactly when its gain in `logP` covers both penalty changes. Chemically meaningful
comparisons use the same descriptor models and ring convention and accessibility scores in
`[1, 10]`; the algebraic equivalence does not require these assumptions. -/
theorem penalizedLogP_le_iff (logP₁ logP₂ sa₁ sa₂ : ℝ) (r₁ r₂ : ℕ) :
    penalizedLogP logP₁ sa₁ r₁ ≤ penalizedLogP logP₂ sa₂ r₂ ↔
      (sa₂ - sa₁) + ((r₂ : ℝ) - r₁) ≤ logP₂ - logP₁ := by
  simp only [penalizedLogP, sub_sub, ← add_sub_add_comm, sub_le_sub_iff]
  rw [add_comm logP₁, add_comm logP₂]

end Domains.Chemistry.Cheminformatics.PenalizedLogP
