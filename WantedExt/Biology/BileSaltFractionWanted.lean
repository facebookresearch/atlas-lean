/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biochemistry.HendersonHasselbalch

@[expose] public section

namespace WantedExt.Biology.BileSaltFractionWanted

/-- Bile-salt fraction near a bile acid's carboxyl-group pKa. With one ionizable
carboxyl group, ideal activities, and equilibrium `h * A = Ka * HA`, let `HA` be
protonated bile acid, `A` deprotonated bile salt, and `C = HA + A > 0` the total
concentration. All parameters are real, `Ka > 0`, `h > 0`, `pH = -Real.logb 10 h`,
and `pKa = -Real.logb 10 Ka`, as in
`Domains.Biology.Biochemistry.HendersonHasselbalch.henderson_hasselbalch`.
Then `s = A / C = 1 / (1 + 10 ^ (pKa - pH))`, and half deprotonation, equivalently
`HA = A`, occurs exactly at `pH = pKa`. For every real `k ≥ 0`, within `k` pH units
of pKa the fraction lies between `1 / (1 + 10 ^ k)` and `10 ^ k / (1 + 10 ^ k)`,
with equality exactly at the corresponding endpoints. Within one unit,
`1 / 11 ≤ s ≤ 10 / 11` and each form is at least `1 / 11` of the total.
Powers of ten use `Real.rpow`.

Sources: E. E. Abali, S. D. Cline, D. S. Franklin, and S. M. Viselli,
*Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer (2025),
Chapter 18, Section V.A, "Structure"; J. McMurry, *Organic Chemistry*,
OpenStax (2023), Section 26.2, "Amino Acids and the Henderson–Hasselbalch Equation:
Isoelectric Points",
https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points. -/
public theorem_wanted bile_salt_fraction_near_pka {Ka h HA A C pH pKa : ℝ}
    (hKa : 0 < Ka) (hh : 0 < h)
    (hpH : pH = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka)
    (heq : h * A = Ka * HA) (hC : HA + A = C) (hC₀ : 0 < C) :
    let s := A / C
    s = 1 / (1 + (10 : ℝ) ^ (pKa - pH)) ∧
      (s = 1 / 2 ↔ pH = pKa) ∧
      (HA = A ↔ pH = pKa) ∧
      (∀ (k : ℝ) (hk : 0 ≤ k) (hwindow : |pH - pKa| ≤ k),
        1 / (1 + (10 : ℝ) ^ k) ≤ s ∧
          s ≤ (10 : ℝ) ^ k / (1 + (10 : ℝ) ^ k) ∧
          (s = 1 / (1 + (10 : ℝ) ^ k) ↔ pH = pKa - k) ∧
          (s = (10 : ℝ) ^ k / (1 + (10 : ℝ) ^ k) ↔ pH = pKa + k)) ∧
      (|pH - pKa| ≤ 1 →
        1 / 11 ≤ s ∧ s ≤ 10 / 11 ∧ 1 / 11 ≤ HA / C)

end WantedExt.Biology.BileSaltFractionWanted
