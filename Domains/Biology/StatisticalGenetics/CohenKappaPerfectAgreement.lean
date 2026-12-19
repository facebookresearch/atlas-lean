/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.CohenKappa

/-!
# Cohen's kappa: perfect agreement

Perfect agreement (`κ = 1`) is characterized directly from the definition when chance agreement is
less than one. The definitions of the probability table, its margins and Cohen's kappa, together
with the independent-raters property and the maximum kappa for fixed margins, are in
`Domains.Biology.StatisticalGenetics.CohenKappa`.

Reference: J. Cohen, "A coefficient of agreement for nominal scales", Educ. Psychol. Meas. 20
(1960) 37–46, doi:10.1177/001316446002000104. The equivalence is derived from the definition.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.CohenKappaWanted

-- Keep the named probability-table hypothesis from the original statement.
set_option linter.unusedVariables false in
/-- **Perfect agreement** (Cohen 1960; derived): let `P` be a joint probability table with chance
agreement `p_e < 1`. Then `κ = 1` if and only if the observed agreement is `p_o = 1`.

Source: Cohen (1960). -/
theorem kappa_eq_one_iff {k : ℕ} (P : Fin k → Fin k → ℝ) (hP : IsTable P)
    (he : chance P < 1) :
    kappa P = 1 ↔ observed P = 1 := by
  have hdenom : 1 - chance P ≠ 0 := (sub_pos.mpr he).ne'
  rw [kappa, div_eq_iff hdenom, one_mul, sub_left_inj]

end WantedExt.Biology.StatisticalGenetics.CohenKappaWanted
