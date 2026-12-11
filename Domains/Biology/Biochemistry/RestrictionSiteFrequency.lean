/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.UniformOn

import Mathlib.Tactic.NormNum

/-!
# Frequency of a restriction site in a random sequence

This module defines the frequency of a fixed restriction recognition sequence at an
eligible starting position and proves its `0.25 ^ n = 1 / 4 ^ n` formula.

## Main results

* `WantedExt.Biology.RestrictionSiteFrequencyWanted.siteFrequency`: the probability of a
  fixed length-`n` recognition sequence under independent uniform bases.
* `WantedExt.Biology.RestrictionSiteFrequencyWanted.restriction_site_frequency`: for positive
  `n`, the frequency is `(0.25 : ℝ) ^ n = 1 / (4 : ℝ) ^ n` with reciprocal `(4 : ℝ) ^ n`,
  hence `256` for AluI (`n = 4`), `4096` for EcoRI (`n = 6`) and `65536` for NotI (`n = 8`).

Sources: Biology LibreTexts, "6.4: Restriction Mapping", Lab Notes Part 2,
restriction-site frequency section and table, last modified 6 March 2021,
https://bio.libretexts.org/Bookshelves/Biochemistry/Supplemental_Modules_%28Biochemistry%29/6._Lab_Notes_Part_2/6.4:_Restriction_Mapping;
E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli,
Lippincott Illustrated Reviews: Biochemistry, 9th ed., Wolters Kluwer (2025),
Chapter 34, "Biotechnology and Human Disease", Section II.A, "Specificity".
-/

@[expose] public section

namespace WantedExt.Biology.RestrictionSiteFrequencyWanted

open ProbabilityTheory

/-- Probability of a fixed recognition sequence at an eligible starting position.
Bases are encoded by `Fin 4` (A, C, G, T); the uniform law on all length-`n` words
encodes independent bases, each with probability `1 / 4`. -/
noncomputable def siteFrequency (n : ℕ) (recognition : Fin n → Fin 4) : ℝ :=
  (uniformOn (Set.univ : Set (Fin n → Fin 4))).real {recognition}

/-- With independent, uniformly distributed DNA bases, a fixed recognition sequence of
positive length `n` has frequency `0.25 ^ n = 1 / 4 ^ n` per eligible starting position.
Its reciprocal frequency is `4 ^ n` bases: `256` for AluI (`n = 4`), `4096` for
EcoRI (`n = 6`), and `65536` for NotI (`n = 8`).

Sources: Biology LibreTexts, "6.4: Restriction Mapping", Lab Notes Part 2,
restriction-site frequency section and table, last modified 6 March 2021,
https://bio.libretexts.org/Bookshelves/Biochemistry/Supplemental_Modules_%28Biochemistry%29/6._Lab_Notes_Part_2/6.4:_Restriction_Mapping;
E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli,
Lippincott Illustrated Reviews: Biochemistry, 9th ed., Wolters Kluwer (2025),
Chapter 34, "Biotechnology and Human Disease", Section II.A, "Specificity". -/
public theorem restriction_site_frequency (n : ℕ) (recognition : Fin n → Fin 4)
    (hn : 0 < n) :
    let p := siteFrequency n recognition
    p = (0.25 : ℝ) ^ n ∧
    p = 1 / (4 : ℝ) ^ n ∧
    p⁻¹ = (4 : ℝ) ^ n ∧
    (n = 4 → p⁻¹ = 256) ∧
    (n = 6 → p⁻¹ = 4096) ∧
    (n = 8 → p⁻¹ = 65536)
    := by
  have _ : 0 < n := hn
  have hcard : Fintype.card (Fin n → Fin 4) = 4 ^ n := by
    rw [Fintype.card_pi_const, Fintype.card_fin]
  have hμ : (uniformOn (Set.univ : Set (Fin n → Fin 4))) {recognition}
      = 1 / (Fintype.card (Fin n → Fin 4) : ENNReal) := by
    rw [uniformOn_univ, MeasureTheory.Measure.count_singleton]
  have hp : siteFrequency n recognition = 1 / (4 : ℝ) ^ n := by
    unfold siteFrequency
    rw [MeasureTheory.measureReal_def, hμ, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_natCast, hcard, Nat.cast_pow, Nat.cast_ofNat]
  have h025 : (0.25 : ℝ) = 1 / 4 := by norm_num
  have hp025 : siteFrequency n recognition = (0.25 : ℝ) ^ n := by
    rw [hp, h025, div_pow, one_pow]
  have hpinv : (siteFrequency n recognition)⁻¹ = (4 : ℝ) ^ n := by
    rw [hp, one_div, inv_inv]
  refine ⟨hp025, hp, hpinv, ?_, ?_, ?_⟩
  · intro hn4
    rw [hpinv, hn4]
    norm_num
  · intro hn6
    rw [hpinv, hn6]
    norm_num
  · intro hn8
    rw [hpinv, hn8]
    norm_num

end WantedExt.Biology.RestrictionSiteFrequencyWanted
