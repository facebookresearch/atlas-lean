/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.RestrictionSiteFrequency
import Mathlib.Tactic.NormNum

/-!
# Tests for restriction-site frequency in a random sequence

Each conjunct of `WantedExt.Biology.RestrictionSiteFrequencyWanted.restriction_site_frequency`
on the constant recognition sequence: the `0.25 ^ n` form for AluI (`n = 4`), the `1 / 4 ^ n`
form for EcoRI (`n = 6`) computed to `1 / 4096`, the reciprocal `4 ^ n` form for NotI
(`n = 8`), and the computed reciprocals `256`, `4096` and `65536`.

Sources: Biology LibreTexts, "6.4: Restriction Mapping", Lab Notes Part 2,
restriction-site frequency section and table, last modified 6 March 2021,
https://bio.libretexts.org/Bookshelves/Biochemistry/Supplemental_Modules_%28Biochemistry%29/6._Lab_Notes_Part_2/6.4:_Restriction_Mapping;
E. E. Abali, S. D. Cline, D. S. Franklin and S. M. Viselli,
Lippincott Illustrated Reviews: Biochemistry, 9th ed., Wolters Kluwer (2025),
Chapter 34, "Biotechnology and Human Disease", Section II.A, "Specificity".
-/

namespace DomainsTest.Biology.RestrictionSiteFrequency

open WantedExt.Biology.RestrictionSiteFrequencyWanted

private theorem aluI_freq_quarter :
    siteFrequency 4 (fun _ => 0) = (0.25 : ℝ) ^ 4 := by
  obtain ⟨h1, -, -, -, -, -⟩ :=
    restriction_site_frequency 4 (fun _ => 0) (by norm_num)
  exact h1

private theorem ecoRI_freq_inv : siteFrequency 6 (fun _ => 0) = 1 / 4096 := by
  obtain ⟨-, h2, -, -, -, -⟩ :=
    restriction_site_frequency 6 (fun _ => 0) (by norm_num)
  rw [h2]
  norm_num

private theorem notI_recip_pow :
    (siteFrequency 8 (fun _ => 0))⁻¹ = (4 : ℝ) ^ 8 := by
  obtain ⟨-, -, h3, -, -, -⟩ :=
    restriction_site_frequency 8 (fun _ => 0) (by norm_num)
  exact h3

private theorem aluI_recip : (siteFrequency 4 (fun _ => 0))⁻¹ = 256 := by
  obtain ⟨-, -, -, h4, -, -⟩ :=
    restriction_site_frequency 4 (fun _ => 0) (by norm_num)
  exact h4 rfl

private theorem ecoRI_recip : (siteFrequency 6 (fun _ => 0))⁻¹ = 4096 := by
  obtain ⟨-, -, -, -, h5, -⟩ :=
    restriction_site_frequency 6 (fun _ => 0) (by norm_num)
  exact h5 rfl

private theorem notI_recip : (siteFrequency 8 (fun _ => 0))⁻¹ = 65536 := by
  obtain ⟨-, -, -, -, -, h6⟩ :=
    restriction_site_frequency 8 (fun _ => 0) (by norm_num)
  exact h6 rfl

end DomainsTest.Biology.RestrictionSiteFrequency
