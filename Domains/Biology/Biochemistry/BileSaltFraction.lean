/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biochemistry.HendersonHasselbalch

/-!
# The bile-salt fraction near pKa

Consider one ionizable carboxyl group at equilibrium with ideal activities. The deprotonated
form is the bile salt and the protonated form is the bile acid. The sharp bounds below are
consequences of the Henderson–Hasselbalch equation, not estimates of a physiological pH.

## Reference

* J. McMurry, *Organic Chemistry*, OpenStax (2023), §26.2, “Amino Acids and the
  Henderson–Hasselbalch Equation: Isoelectric Points” (acid/base ratio and equal amounts).
-/

namespace Domains.Biology.Biochemistry.BileSaltFraction

/-- **Bile-salt fraction near pKa.** For one ideal carboxyl acid–base pair with positive
hydrogen-ion concentration `h` and dissociation constant `Ka`, let `pH` and `pKa` be their
negative base-ten logarithms, using molar concentrations. The bile-acid and bile-salt
concentrations `HA` and `A` have positive total `C` and satisfy `h * A = Ka * HA`.
The salt fraction `A / C` is half exactly at `pH = pKa`. Within any nonnegative distance `k`
of `pKa`, it lies in the closed interval from `1 / (1 + 10 ^ k)` to `10 ^ k / (1 + 10 ^ k)`,
with equality exactly at `pKa - k` and `pKa + k`, respectively. Within one pH unit both
fractions lie between `1 / 11` and `10 / 11`. -/
public theorem bileSaltFraction_bounds {Ka h HA A C pH pKa : ℝ} (hKa : 0 < Ka) (hh : 0 < h)
    (hpH : pH = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka) (heq : h * A = Ka * HA)
    (hC : HA + A = C) (hC₀ : 0 < C) :
    (A / C = 1 / 2 ↔ pH = pKa) ∧
      (∀ k : ℝ, |pH - pKa| ≤ k →
        A / C ∈ Set.Icc (1 / (1 + 10 ^ k)) (10 ^ k / (1 + 10 ^ k)) ∧
        (A / C = 1 / (1 + 10 ^ k) ↔ pH = pKa - k) ∧
        (A / C = 10 ^ k / (1 + 10 ^ k) ↔ pH = pKa + k)) ∧
      (|pH - pKa| ≤ 1 → A / C ∈ Set.Icc (1 / 11) (10 / 11) ∧
        HA / C ∈ Set.Icc (1 / 11) (10 / 11)) := by
  obtain ⟨_, hfrac, _, hmono, _, _, hhalf, _⟩ :=
    HendersonHasselbalch.henderson_hasselbalch hKa hh hpH hpKa heq hC hC₀
  let f (p : ℝ) := 1 / (1 + (10 : ℝ) ^ (pKa - p))
  refine ⟨hhalf, (and_iff_left_of_imp ?_).2 ?_⟩
  · intro window hk
    have hs := (window 1 hk).1
    norm_num at hs
    have hsum : HA / C + A / C = 1 := by rw [← add_div, hC, div_self hC₀.ne']
    exact ⟨hs, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  · intro k hk
    have lo : f (pKa - k) = 1 / (1 + 10 ^ k) := by simp [f]
    have hi : f (pKa + k) = 10 ^ k / (1 + 10 ^ k) := by
      simp only [f, sub_add_cancel_left, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
      have ht : (0 : ℝ) < 10 ^ k := by positivity
      field_simp
      ring
    obtain ⟨hl, hu⟩ := abs_le.mp hk
    have mono : StrictMono f := hmono
    change A / C = f pH at hfrac
    rw [hfrac, ← lo, ← hi]
    exact ⟨⟨mono.monotone (by linarith), mono.monotone (by linarith)⟩,
      mono.injective.eq_iff, mono.injective.eq_iff⟩

/-- **Bile-salt fraction of a bile acid near its pKa.** With one ionizable carboxyl group, ideal
activities, and equilibrium `h * A = Ka * HA`, let `HA` be protonated bile acid, `A` deprotonated
bile salt, and `C = HA + A > 0` the total concentration. All parameters are real, `Ka > 0`,
`h > 0`, `pH = -Real.logb 10 h`, and `pKa = -Real.logb 10 Ka`, as in
`HendersonHasselbalch.henderson_hasselbalch`. Then `s = A / C = 1 / (1 + 10 ^ (pKa - pH))`, and
half deprotonation, equivalently `HA = A`, occurs exactly at `pH = pKa`. For every real `k ≥ 0`,
within `k` pH units of pKa the fraction lies between `1 / (1 + 10 ^ k)` and
`10 ^ k / (1 + 10 ^ k)`, with equality exactly at the corresponding endpoints. Within one unit,
`1 / 11 ≤ s ≤ 10 / 11` and each form is at least `1 / 11` of the total. Powers of ten use
`Real.rpow`. This bundles `HendersonHasselbalch.henderson_hasselbalch` and
`bileSaltFraction_bounds`.

Source: E. E. Abali, S. D. Cline, D. S. Franklin, and S. M. Viselli,
*Lippincott Illustrated Reviews: Biochemistry*, 9th ed., Wolters Kluwer (2025), Chapter 18,
Section V.A, "Structure", which gives a pKa of about 6 for the carboxyl group of a bile acid and
says that in the duodenum (pH about 6) it is protonated in half of the molecules (the bile acids)
and deprotonated in the rest (the bile salts). The fraction formula, the window bounds and the
values `1 / 11` and `10 / 11` are derived here.

Source: J. McMurry, *Organic Chemistry*, OpenStax (2023), Section 26.2,
"Amino Acids and the Henderson–Hasselbalch Equation: Isoelectric Points",
https://openstax.org/books/organic-chemistry/pages/26-2-amino-acids-and-the-henderson-hasselbalch-equation-isoelectric-points,
which gives the Henderson–Hasselbalch relation and equal amounts of the two forms at
`pH = pKa`; it does not state the window bounds or the values `1 / 11` and `10 / 11`. -/
public theorem bile_salt_fraction_near_pka {Ka h HA A C pH pKa : ℝ}
    (hKa : 0 < Ka) (hh : 0 < h)
    (hpH : pH = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka)
    (heq : h * A = Ka * HA) (hC : HA + A = C) (hC₀ : 0 < C) :
    let s := A / C
    s = 1 / (1 + (10 : ℝ) ^ (pKa - pH)) ∧
      (s = 1 / 2 ↔ pH = pKa) ∧
      (HA = A ↔ pH = pKa) ∧
      (∀ (k : ℝ) (_hk : 0 ≤ k) (_hwindow : |pH - pKa| ≤ k),
        1 / (1 + (10 : ℝ) ^ k) ≤ s ∧
          s ≤ (10 : ℝ) ^ k / (1 + (10 : ℝ) ^ k) ∧
          (s = 1 / (1 + (10 : ℝ) ^ k) ↔ pH = pKa - k) ∧
          (s = (10 : ℝ) ^ k / (1 + (10 : ℝ) ^ k) ↔ pH = pKa + k)) ∧
      (|pH - pKa| ≤ 1 →
        1 / 11 ≤ s ∧ s ≤ 10 / 11 ∧ 1 / 11 ≤ HA / C) := by
  obtain ⟨_, hfrac, _, _, _, _, _, hHA⟩ :=
    HendersonHasselbalch.henderson_hasselbalch hKa hh hpH hpKa heq hC hC₀
  obtain ⟨hhalf, hwin, hone⟩ := bileSaltFraction_bounds hKa hh hpH hpKa heq hC hC₀
  refine ⟨hfrac, hhalf, hHA, fun k _ hw => ?_, fun h1 => ?_⟩
  · obtain ⟨⟨hlo, hhi⟩, heqlo, heqhi⟩ := hwin k hw
    exact ⟨hlo, hhi, heqlo, heqhi⟩
  · obtain ⟨⟨hs1, hs2⟩, ⟨hha, _⟩⟩ := hone h1
    exact ⟨hs1, hs2, hha⟩

end Domains.Biology.Biochemistry.BileSaltFraction
