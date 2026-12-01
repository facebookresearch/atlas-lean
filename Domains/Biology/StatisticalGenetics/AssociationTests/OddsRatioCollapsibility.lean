/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Collapsibility of the odds ratio without response–covariate association

Take binary treatment and covariate, stratum risks in $(0,1)$, and a common mixture weight
$q \in [0,1]$. If the risk at each treatment level is the same in both strata and the odds ratio
has the same value in both strata, the odds ratio of the two mixtures has that value. This is the
no-association case of the common-weight comparisons in §5.1, including the endpoint weights
$q = 0$ and $q = 1$.

## References

* Sander Greenland, James M. Robins and Judea Pearl, *Confounding and Collapsibility in Causal
  Inference*, Statistical Science **14** (1), 1999, pp. 29–46, §5.1, p. 39.
  https://doi.org/10.1214/ss/1009211805
-/

public section

namespace WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted

@[expose] section

/-- The odds `t / (1 - t)` of a probability `t`. It is meaningful for `t ≠ 1` (a probability in
`[0, 1)`); at `t = 1`, Lean's convention `x / 0 = 0` makes the value `0`. -/
noncomputable def odds (t : ℝ) : ℝ :=
  t / (1 - t)

end

end WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted

namespace Domains.Biology.StatisticalGenetics.OddsRatioCollapsibility

open WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted (odds)

/-- **No association, no change** (Greenland, Robins and Pearl 1999, p. 39). Let `q ∈ [0, 1]` be
`P(Z = 1)`, let every stratum risk `r x z` lie in `(0, 1)`, and let
`m x = q r(x, 1) + (1 - q) r(x, 0)` be the marginal risk. If `Z` is not associated with the
response given treatment, `r(x, 1) = r(x, 0)` for both `x`, and the stratum odds ratio is `ψ` in
each stratum, then the marginal odds ratio `odds (m 1) / odds (m 0)` equals `ψ`.

Source: Greenland, Robins and Pearl (1999), p. 39. -/
public theorem marginalOddsRatio_eq_of_no_assoc (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (r : Bool → Bool → ℝ) (hr0 : ∀ x z, 0 < r x z) (hr1 : ∀ x z, r x z < 1) (ψ : ℝ)
    (hψ : ∀ z, odds (r true z) = ψ * odds (r false z)) (hno : ∀ x, r x true = r x false) :
    odds (q * r true true + (1 - q) * r true false) /
      odds (q * r false true + (1 - q) * r false false) = ψ := by
  -- The bounds make `q` a mixture weight; the identity only uses that the weights sum to one.
  have _hq : 0 ≤ q ∧ q ≤ 1 := ⟨hq0, hq1⟩
  have hmix (x : Bool) : q * r x true + (1 - q) * r x false = r x false := by
    rw [hno x]
    ring
  have hden : 0 < odds (r false false) :=
    div_pos (hr0 false false) (sub_pos.mpr (hr1 false false))
  rw [hmix true, hmix false, hψ false]
  exact mul_div_cancel_right₀ ψ hden.ne'

/-- **Characterization of odds by cross-multiplication.** For `t ≠ 1`, the odds of `t` equal `o`
exactly when `t = o * (1 - t)`. -/
theorem odds_eq_iff {t o : ℝ} (ht : t ≠ 1) : odds t = o ↔ t = o * (1 - t) :=
  div_eq_iff (sub_ne_zero.mpr ht.symm)

end Domains.Biology.StatisticalGenetics.OddsRatioCollapsibility

/-! ## Deprecated names

`marginalOddsRatio_eq_of_no_assoc` moved to this module's namespace,
`Domains.Biology.StatisticalGenetics.OddsRatioCollapsibility`. -/

namespace WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted

@[deprecated (since := "2026-12-01")] alias marginalOddsRatio_eq_of_no_assoc :=
  Domains.Biology.StatisticalGenetics.OddsRatioCollapsibility.marginalOddsRatio_eq_of_no_assoc

end WantedExt.Biology.StatisticalGenetics.OddsRatioCollapsibilityWanted
