/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biochemistry.HendersonHasselbalch

/-! # Uncharged fraction of a weak-acid or weak-base drug -/

@[expose] public section

namespace WantedExt.Biology.UnchargedFractionWanted

/-- For a drug with one ionizable group at equilibrium with ideal activities, use the
protonated and deprotonated concentrations `HA` and `A` of the Henderson–Hasselbalch pair.
If `isWeakAcid = true`, the protonated form is uncharged, `u = HA / C`, and
`d = pKa - pH`. If `isWeakAcid = false`, the protonated form is charged and the
deprotonated form is uncharged, `u = A / C`, and `d = pH - pKa`.
The distance `d` ranges over all real numbers. For either kind, the uncharged fraction
is `10 ^ d / (1 + 10 ^ d) = 1 / (1 + 10 ^ (-d))`, strictly increasing in `d`.
It is above, at, or below one half exactly when `d` is positive, zero, or negative.
For every real `k`, it is at least `10 ^ k / (1 + 10 ^ k)` exactly when `d ≥ k`;
in particular, it is at least `10 / 11` exactly when `d ≥ 1`, and at least
`100 / 101` exactly when `d ≥ 2`. Powers with real exponents are `Real.rpow`.

Sources: E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli,
Lippincott Illustrated Reviews: Biochemistry, 9th ed., Wolters Kluwer (2025),
Chapter 1, Section III.D, "pH and drug absorption"; J. McMurry, Organic Chemistry,
OpenStax (2023), Section 26.2, "Amino Acids and the Henderson–Hasselbalch Equation:
Isoelectric Points",
https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points. -/
public theorem_wanted uncharged_fraction (isWeakAcid : Bool)
    (Ka h HA A C pH pKa u d : ℝ) (hKa : 0 < Ka) (hh : 0 < h)
    (hpH : pH = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka)
    (heq : h * A = Ka * HA) (hC : HA + A = C) (hC₀ : 0 < C)
    (hu : u = if isWeakAcid then HA / C else A / C)
    (hd : d = if isWeakAcid then pKa - pH else pH - pKa) :
    u = (10 : ℝ) ^ d / (1 + (10 : ℝ) ^ d) ∧
      u = 1 / (1 + (10 : ℝ) ^ (-d)) ∧
      StrictMono (fun x : ℝ ↦ (10 : ℝ) ^ x / (1 + (10 : ℝ) ^ x)) ∧
      (1 / 2 < u ↔ 0 < d) ∧
      (u = 1 / 2 ↔ d = 0) ∧
      (u < 1 / 2 ↔ d < 0) ∧
      (∀ k : ℝ, (10 : ℝ) ^ k / (1 + (10 : ℝ) ^ k) ≤ u ↔ k ≤ d) ∧
      (10 / 11 ≤ u ↔ 1 ≤ d) ∧
      (100 / 101 ≤ u ↔ 2 ≤ d)

end WantedExt.Biology.UnchargedFractionWanted
