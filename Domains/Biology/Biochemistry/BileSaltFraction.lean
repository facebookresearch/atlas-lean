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

open scoped NNReal

namespace Domains.Biology.Biochemistry.HendersonHasselbalch

/-- **Bile-salt fraction near pKa.** For one ideal carboxyl acid–base pair with positive
hydrogen-ion concentration `h` and dissociation constant `Ka`, let `pH` and `pKa` be their
negative base-ten logarithms. The bile-acid and bile-salt concentrations `HA` and `A` have
positive total `C` and satisfy `h * A = Ka * HA`. The salt fraction `A / C` is half exactly at
`pH = pKa`. Within any nonnegative distance `k` of `pKa`, it lies in the closed interval from
`1 / (1 + 10 ^ k)` to `10 ^ k / (1 + 10 ^ k)`, with equality exactly at `pKa - k` and `pKa + k`,
respectively. Within one pH unit both fractions lie between `1 / 11` and `10 / 11`. -/
public theorem bileSaltFraction_bounds {Ka h HA A C pH pKa : ℝ} (hKa : 0 < Ka) (hh : 0 < h)
    (hpH : pH = -Real.logb 10 h) (hpKa : pKa = -Real.logb 10 Ka) (heq : h * A = Ka * HA)
    (hC : HA + A = C) (hC₀ : 0 < C) :
    (A / C = 1 / 2 ↔ pH = pKa) ∧
      (∀ k : ℝ≥0, |pH - pKa| ≤ (k : ℝ) →
        A / C ∈ Set.Icc (1 / (1 + (10 : ℝ) ^ (k : ℝ))) (10 ^ (k : ℝ) / (1 + 10 ^ (k : ℝ))) ∧
        (A / C = 1 / (1 + (10 : ℝ) ^ (k : ℝ)) ↔ pH = pKa - k) ∧
        (A / C = 10 ^ (k : ℝ) / (1 + 10 ^ (k : ℝ)) ↔ pH = pKa + k)) ∧
      (|pH - pKa| ≤ 1 → A / C ∈ Set.Icc (1 / 11) (10 / 11) ∧
        HA / C ∈ Set.Icc (1 / 11) (10 / 11)) := by
  obtain ⟨_, hfrac, _, hmono, _, _, hhalf, _⟩ := henderson_hasselbalch hKa hh hpH hpKa heq hC hC₀
  let f (p : ℝ) := 1 / (1 + (10 : ℝ) ^ (pKa - p))
  refine ⟨hhalf, (and_iff_left_of_imp ?_).2 ?_⟩
  · intro window hk
    have hs := (window 1 hk).1
    norm_num at hs
    have hsum : HA / C + A / C = 1 := by rw [← add_div, hC, div_self hC₀.ne']
    exact ⟨hs, ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩
  · intro k hk
    have lo : f (pKa - k) = 1 / (1 + (10 : ℝ) ^ (k : ℝ)) := by
      simp [f]
    have hi : f (pKa + k) = 10 ^ (k : ℝ) / (1 + 10 ^ (k : ℝ)) := by
      simp only [f, sub_add_cancel_left, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 10)]
      have ht : (0 : ℝ) < 10 ^ (k : ℝ) := by positivity
      field_simp
      ring
    obtain ⟨hl, hu⟩ := abs_le.mp hk
    have mono : StrictMono f := hmono
    change A / C = f pH at hfrac
    rw [hfrac, ← lo, ← hi]
    exact ⟨⟨mono.monotone (by linarith), mono.monotone (by linarith)⟩,
      mono.injective.eq_iff, mono.injective.eq_iff⟩

end Domains.Biology.Biochemistry.HendersonHasselbalch
