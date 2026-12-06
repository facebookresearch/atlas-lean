/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.SelectionScan.SAFE

@[expose] public section

namespace WantedExt.Biology.SAFEWanted

open Cslib.Bioinformatics.PopulationGenetics.HudsonKaplan (carriers)
open Domains.Biology.PopulationGenetics.SelectionScan.SAFE
open Finset

/-- **HAF and SAFE scores** for a finite sample of phased haplotypes, with `true` coding the
derived allele and `false` the ancestral allele. Every column in the window is segregating:
its derived count is strictly between zero and the sample size. HAF sums derived counts over
the mutations carried by a row. Distinctness for `kappa` means distinct HAF values; `phi`
counts every sampled row, including repeated haplotypes. At every focal site the frequency
lies in `(0, 1)`, and SAFE is the signed difference `phi - kappa` divided by `sqrt (f * (1 - f))`.

Source: A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna,
"Identifying the favored mutation in a positive selective sweep", Nature Methods 15 (2018),
Online Methods, equations (1)–(3), https://doi.org/10.1038/nmeth.4606. -/
theorem_wanted haf_and_safe_scores {n s : ℕ} (M : Fin n → Fin s → Bool)
    (hseg : ∀ j : Fin s, 0 < derivedCount M j ∧ derivedCount M j < n) (e : Fin s) :
    derivedCount M e = (carriers M e true).card ∧
    frequency M e = (derivedCount M e : ℝ) / n ∧
    (∀ r : Fin n, haf M r = ∑ j with M r j = true, derivedCount M j) ∧
    kappa M e = (((carriers M e true).image (haf M)).card : ℝ) /
      (univ.image (haf M)).card ∧
    phi M e = ((∑ r ∈ carriers M e true, haf M r : ℕ) : ℝ) /
      ((∑ r : Fin n, haf M r : ℕ) : ℝ) ∧
    (0 < frequency M e ∧ frequency M e < 1) ∧
    score? M e = some ((phi M e - kappa M e) /
      Real.sqrt (frequency M e * (1 - frequency M e)))

end WantedExt.Biology.SAFEWanted
