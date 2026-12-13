/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ButlerVolmerTafel

/-!
# Butler–Volmer Tafel regression checks

The exchange current is `3`, the transfer coefficients are `1/2` and `1/4`, the electron
count is `2`, and the temperature factor is `4`. Thus the anodic and cathodic rates are
`4` and `2`, and the correction decays at rate `6`.

## Main results

- `DomainsTest.Chemistry.ButlerVolmerTafel.signs_and_branches` checks both current signs
  and both logarithmic branches at nonzero overpotentials.
- `DomainsTest.Chemistry.ButlerVolmerTafel.asymptotes` checks both limits.
- `DomainsTest.Chemistry.ButlerVolmerTafel.lines_and_intercepts` checks unequal slopes,
  their signs, the origins, the exchange-current intercepts, and equilibrium.
- `DomainsTest.Chemistry.ButlerVolmerTafel.deviation_and_decay` checks the exact correction
  and its normalized limit.

## References

M. Z. Bazant, *10.626 Electrochemical Energy Systems*, MIT OpenCourseWare, Spring 2014,
Lecture 13, §3B (Tafel response, slope and intercept, Fig. 1: asymptotic straight lines and
exchange-current intercept); E. R. Cohen et al., *Quantities, Units and Symbols in Physical
Chemistry* (IUPAC Green Book), 3rd ed. (2007), §2.13, p. 72 (experimental Tafel slope at fixed
concentrations, temperature and pressure; note 25 uses complementary transfer coefficients),
[doi:10.1039/9781847557889](https://doi.org/10.1039/9781847557889).
-/

public section

namespace DomainsTest.Chemistry.ButlerVolmerTafel

open Filter Topology
open Domains.Chemistry.Kinetics.ButlerVolmer

private theorem signs_and_branches :
    0 < netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 1 ∧
    netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 (-1) < 0 ∧
    Real.log (|netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 1| / 3) =
      Real.log (netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 1 / 3) ∧
    Real.log (|netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 (-1)| / 3) =
      Real.log (-netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 (-1) / 3) := by
  have h := WantedExt.Chemistry.butler_volmer_tafel_asymptotes
    (j₀ := 3) (αₐ := 1 / 2) (α_c := 1 / 4) (n := 2) (f := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨(h.1 1).1.mpr (by norm_num), (h.1 (-1)).2.mpr (by norm_num),
    (h.2.2.2.1 1).1 (by norm_num), (h.2.2.2.1 (-1)).2 (by norm_num)⟩

private theorem asymptotes :
    Tendsto (fun η => η - Real.log (netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 η / 3) / 4)
      atTop (𝓝 0) ∧
    Tendsto (fun η => η + Real.log (-netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 η / 3) / 2)
      atBot (𝓝 0) := by
  have h := WantedExt.Chemistry.butler_volmer_tafel_asymptotes
    (j₀ := 3) (αₐ := 1 / 2) (α_c := 1 / 4) (n := 2) (f := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact ⟨h.2.1, h.2.2.1⟩

private theorem lines_and_intercepts :
    HasDerivAt (fun ℓ : ℝ => ℓ / 4) (1 / 4) 2 ∧
    HasDerivAt (fun ℓ : ℝ => -ℓ / 2) (-(1 / 2)) 2 ∧
    (0 : ℝ) < 1 / 4 ∧ -(1 / 2 : ℝ) < 0 ∧
    (0 : ℝ) / 4 = 0 ∧ -(0 : ℝ) / 2 = 0 ∧
    (∀ J : ℝ, 0 < J →
      (Real.log (J / 3) / 4 = 0 ↔ J = 3) ∧
      (-Real.log (J / 3) / 2 = 0 ↔ J = 3)) ∧
    Real.log ((6 : ℝ) / 3) / 4 ≠ 0 ∧ -Real.log ((6 : ℝ) / 3) / 2 ≠ 0 ∧
    netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 0 = 0 := by
  have h := WantedExt.Chemistry.butler_volmer_tafel_asymptotes
    (j₀ := 3) (αₐ := 1 / 2) (α_c := 1 / 4) (n := 2) (f := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hd := h.2.2.2.2.1 2
  have hs := h.2.2.2.2.2.1
  have ht := h.2.2.2.2.2.2.1
  have ho := h.2.2.2.2.2.2.2.1
  have hp := h.2.2.2.2.2.2.2.2.1
  have hi := h.2.2.2.2.2.2.2.2.2.1
  have hz := h.2.2.2.2.2.2.2.2.2.2.1
  have hd' : HasDerivAt (fun ℓ : ℝ => ℓ / 4) (1 / 4) 2 ∧
      HasDerivAt (fun ℓ : ℝ => -ℓ / 2) (-(1 / 2)) 2 := by
    convert hd using 1 <;> norm_num
  have hi' : ∀ J : ℝ, 0 < J →
      (Real.log (J / 3) / 4 = 0 ↔ J = 3) ∧
      (-Real.log (J / 3) / 2 = 0 ↔ J = 3) := by
    convert hi using 1; norm_num
  refine ⟨hd'.1, hd'.2, ?_, ?_, ?_, ?_, hi', ?_, ?_, ?_⟩
  · convert hs using 1; norm_num
  · convert ht using 1; norm_num
  · convert ho using 1; norm_num
  · convert hp using 1; norm_num
  · intro he
    have hJ := (hi' 6 (by norm_num)).1.mp he
    norm_num at hJ
  · intro he
    have hJ := (hi' 6 (by norm_num)).2.mp he
    norm_num at hJ
  · exact hz

private theorem deviation_and_decay :
    (∀ η : ℝ, 0 < η →
      |η - Real.log (|netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 η| / 3) / 4| =
        |Real.log (1 - Real.exp (-(6 * η)))| / 4) ∧
    Tendsto (fun η =>
      |η - Real.log (|netCurrentDensity 3 (1 / 2) (1 / 4) 2 4 η| / 3) / 4| /
        Real.exp (-(6 * η))) atTop (𝓝 (1 / 4)) := by
  have h := WantedExt.Chemistry.butler_volmer_tafel_asymptotes
    (j₀ := 3) (αₐ := 1 / 2) (α_c := 1 / 4) (n := 2) (f := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he := h.2.2.2.2.2.2.2.2.2.2.2
  norm_num at he ⊢
  exact he

end DomainsTest.Chemistry.ButlerVolmerTafel
