/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Domains.Biology.Biochemistry.HendersonHasselbalch

/-!
# Neutral fraction of a monoprotic acid or base

For one ideal acid–base equilibrium, the neutral species is protonated for a weak acid and
deprotonated for a weak base. Measuring pH from pKa toward the neutral species makes its fraction
the same increasing function in both cases. These results concern the equilibrium fraction only.

## Main result

* `uncharged_fraction`: both cases give the same neutral-fraction formula at the signed pH
  offset, with strict monotonicity, midpoint comparisons, and exact lower bounds.

## References

* J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2, the
  Henderson–Hasselbalch equation and the midpoint of an acid–base equilibrium.
* E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli, *Lippincott Illustrated
  Reviews: Biochemistry*, 9th ed. (2025), Chapter 1, Section III.D, the neutral form for each case.
-/

namespace Domains.Biology.Biochemistry.MonoproticIonization

/-- Which member of a single protonation pair is uncharged. -/
public inductive Kind where
  /-- A weak acid has an uncharged protonated form. -/
  | acid
  /-- A weak base has an uncharged deprotonated form. -/
  | base

/-- Signed distance from pKa on the pH axis, increasing toward the neutral form. -/
@[expose] public def neutralOffset (kind : Kind) (pH pKa : ℝ) : ℝ :=
  match kind with
  | .acid => pKa - pH
  | .base => pH - pKa

/-- Concentration of the neutral form, given the protonated and deprotonated concentrations. -/
@[expose] public def neutralConcentration (kind : Kind) (protonated deprotonated : ℝ) : ℝ :=
  match kind with
  | .acid => protonated
  | .base => deprotonated

/-- The neutral fraction at signed offset `d` is `1 / (1 + 10 ^ (-d))`. -/
@[expose] public noncomputable def neutralFraction (d : ℝ) : ℝ :=
  1 / (1 + (10 : ℝ) ^ (-d))

/-- The neutral fraction at signed offset `d` equals `10 ^ d / (1 + 10 ^ d)`. -/
public theorem neutralFraction_eq_ratio (d : ℝ) :
    neutralFraction d = (10 : ℝ) ^ d / (1 + (10 : ℝ) ^ d) := by
  have h₀ : 0 < (10 : ℝ) ^ d := Real.rpow_pos_of_pos (by norm_num) _
  have h₁ : 0 < 1 + (10 : ℝ) ^ d := by positivity
  have h₂ : 0 < 1 + ((10 : ℝ) ^ d)⁻¹ := by positivity
  rw [neutralFraction, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
  field_simp [h₀.ne', h₁.ne', h₂.ne']
  ring

/-- The neutral fraction increases strictly as the signed offset increases. -/
public theorem neutralFraction_strictMono : StrictMono neutralFraction := by
  intro x y hxy
  have hpow : (10 : ℝ) ^ (-y) < (10 : ℝ) ^ (-x) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hxy)
  have hsum : 1 + (10 : ℝ) ^ (-y) < 1 + (10 : ℝ) ^ (-x) := by
    linarith only [hpow]
  exact one_div_lt_one_div_of_lt (by positivity) hsum

/-- Comparing neutral fractions is equivalent to comparing the signed offsets. -/
public theorem neutralFraction_lt_iff (x y : ℝ) :
    neutralFraction x < neutralFraction y ↔ x < y := by
  constructor
  · intro h
    by_contra! hxy
    exact (not_lt_of_ge (neutralFraction_strictMono.monotone hxy)) h
  · intro hxy
    exact neutralFraction_strictMono hxy

/-- The neutral fraction at signed offset `0` is `1 / 2`. -/
public theorem neutralFraction_zero : neutralFraction 0 = 1 / 2 := by
  norm_num [neutralFraction]

/-- At signed offset `d`, the neutral fraction is greater than, equal to, or less than
`1 / 2` exactly when `d` is greater than, equal to, or less than `0`, respectively. -/
public theorem neutralFraction_compare_half (d : ℝ) :
    ((1 : ℝ) / 2 < neutralFraction d ↔ 0 < d) ∧
      (neutralFraction d = 1 / 2 ↔ d = 0) ∧
      (neutralFraction d < 1 / 2 ↔ d < 0) := by
  rw [← neutralFraction_zero]
  refine ⟨neutralFraction_lt_iff 0 d, ?_, neutralFraction_lt_iff d 0⟩
  constructor
  · intro heq
    exact neutralFraction_strictMono.injective heq
  · exact congrArg neutralFraction

/-- For real `d` and `k`, the neutral fraction at signed offset `d` is at least
`10 ^ k / (1 + 10 ^ k)` exactly when `k ≤ d`. In particular, it is at least `10 / 11`
exactly when `1 ≤ d`, and at least `100 / 101` exactly when `2 ≤ d`. -/
public theorem neutralFraction_thresholds (d k : ℝ) :
    ((10 : ℝ) ^ k / (1 + (10 : ℝ) ^ k) ≤ neutralFraction d ↔ k ≤ d) ∧
      ((10 : ℝ) / 11 ≤ neutralFraction d ↔ 1 ≤ d) ∧
      ((100 : ℝ) / 101 ≤ neutralFraction d ↔ 2 ≤ d) := by
  have hle (x : ℝ) : neutralFraction x ≤ neutralFraction d ↔ x ≤ d := by
    rw [← not_lt, ← not_lt, neutralFraction_lt_iff]
  have h₁ : neutralFraction 1 = (10 : ℝ) / 11 := by
    rw [neutralFraction_eq_ratio, Real.rpow_one]
    norm_num
  have h₂ : neutralFraction 2 = (100 : ℝ) / 101 := by
    rw [neutralFraction_eq_ratio, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [← neutralFraction_eq_ratio, ← h₁, ← h₂]
  exact ⟨hle k, hle 1, hle 2⟩

private theorem neutralConcentration_div_eq (kind : Kind) {Ka h HA A C pH pKa : ℝ}
    (hKa : 0 < Ka) (hh : 0 < h) (hpH : pH = -Real.logb 10 h)
    (hpKa : pKa = -Real.logb 10 Ka) (heq : h * A = Ka * HA) (hC : HA + A = C)
    (hC₀ : 0 < C) :
    neutralConcentration kind HA A / C = neutralFraction (neutralOffset kind pH pKa) := by
  obtain ⟨_, ha, hp, _, _, _, _, _⟩ :=
    HendersonHasselbalch.henderson_hasselbalch hKa hh hpH hpKa heq hC hC₀
  cases kind with
  | acid =>
    change HA / C = 1 / (1 + (10 : ℝ) ^ (-(pKa - pH)))
    have hpart : HA / C = 1 - A / C := by
      field_simp [hC₀.ne']
      linarith
    rw [show -(pKa - pH) = pH - pKa by ring, hpart]
    exact hp
  | base =>
    change A / C = 1 / (1 + (10 : ℝ) ^ (-(pH - pKa)))
    rw [show -(pH - pKa) = pKa - pH by ring]
    exact ha

/-- With ideal activities, let `Ka > 0` be the acid dissociation constant and `h > 0` the
hydrogen-ion concentration, with `pH = -log₁₀ h` and `pKa = -log₁₀ Ka`. The protonated and
deprotonated concentrations `HA` and `A` satisfy `h * A = Ka * HA` and `HA + A = C > 0`.

Write `u` for the neutral concentration divided by `C` and `d` for the signed offset toward
the neutral side (`pKa - pH` for a weak acid, `pH - pKa` for a weak base). In either case:

1. `u = 10 ^ d / (1 + 10 ^ d) = 1 / (1 + 10 ^ (-d))`.
2. This fraction is strictly increasing in `d`. Its comparisons with `1 / 2` are exactly
   the corresponding comparisons of `d` with zero.
3. For every real `k`, the fraction is at least `10 ^ k / (1 + 10 ^ k)` exactly when
   `d ≥ k`. In particular the thresholds `10 / 11` and `100 / 101` occur at `1` and `2`.

The two protonation cases follow from the Henderson–Hasselbalch equation; this is a claim
about the equilibrium fraction, not an absorption model. -/
public theorem uncharged_fraction (kind : Kind) {Ka h HA A C pH pKa : ℝ}
    (hKa : 0 < Ka) (hh : 0 < h) (hpH : pH = -Real.logb 10 h)
    (hpKa : pKa = -Real.logb 10 Ka) (heq : h * A = Ka * HA) (hC : HA + A = C)
    (hC₀ : 0 < C) :
    let d := neutralOffset kind pH pKa
    let u := neutralConcentration kind HA A / C
    (u = (10 : ℝ) ^ d / (1 + (10 : ℝ) ^ d) ∧ u = 1 / (1 + (10 : ℝ) ^ (-d))) ∧
      (StrictMono neutralFraction ∧
        ((1 : ℝ) / 2 < u ↔ 0 < d) ∧ (u = 1 / 2 ↔ d = 0) ∧ (u < 1 / 2 ↔ d < 0)) ∧
      ((∀ k : ℝ, (10 : ℝ) ^ k / (1 + (10 : ℝ) ^ k) ≤ u ↔ k ≤ d) ∧
        ((10 : ℝ) / 11 ≤ u ↔ 1 ≤ d) ∧ ((100 : ℝ) / 101 ≤ u ↔ 2 ≤ d)) := by
  dsimp only
  rw [neutralConcentration_div_eq kind hKa hh hpH hpKa heq hC hC₀]
  let d := neutralOffset kind pH pKa
  exact ⟨⟨neutralFraction_eq_ratio d, rfl⟩,
    ⟨neutralFraction_strictMono, neutralFraction_compare_half d⟩,
    ⟨fun k ↦ (neutralFraction_thresholds d k).1, (neutralFraction_thresholds d 0).2⟩⟩

end Domains.Biology.Biochemistry.MonoproticIonization
