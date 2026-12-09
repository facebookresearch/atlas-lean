/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Identifiability of the plasma profile from two ISF sites -/

@[expose] public section

namespace WantedExt.Biology.PlasmaIdentifiabilityTwoSiteWanted

/-- Single-site passive exchange with plasma: rate `k > 0`, plasma profile `CP`,
site profile `C`. Both are zero before `t = 0`; `CP` may jump at onset (as after an
instantaneous bolus), while `C` is continuous with `C 0 = 0` and satisfies the
right-derivative equation `C' = k * (CP - C)` at every time. -/
def IsSingleSiteSolution (k : ℝ) (CP C : ℝ → ℝ) : Prop :=
  0 < k ∧ (∀ t : ℝ, t < 0 → CP t = 0 ∧ C t = 0) ∧ C 0 = 0 ∧ Continuous C ∧
    ∀ t : ℝ, HasDerivWithinAt C (k * (CP t - C t)) (Set.Ici t) t

/-- Two-site passive exchange with a shared plasma profile. -/
def IsTwoSiteSolution (k1 k2 : ℝ) (CP C1 C2 : ℝ → ℝ) : Prop :=
  IsSingleSiteSolution k1 CP C1 ∧ IsSingleSiteSolution k2 CP C2

/-- **Plasma identifiability for right-derivative site solutions.**
Let `CP` be the plasma drug concentration and `C1`, `C2` the concentrations
at two interstitial-fluid sites, each exchanging passively with plasma via
`C1' = k1 * (CP - C1)` and `C2' = k2 * (CP - C2)` with `k1, k2 > 0`, and
`C1 = C2 = CP = 0` before `t = 0`. Parameters are uniquely identifiable from an
output if distinct parameter values give distinct outputs.

With a single site, every nonzero site profile also arises, for some rate, from a different
plasma profile.
With both sites, `k1`, `k2` and `CP` are uniquely identifiable from the ordered
pair `(C1, C2)` among parameter values with `k1 ≠ k2` and `C1 ≠ C2`: two such
parameter sets giving the same pair coincide. The zero input gives zero outputs for
every pair of rates, and under `k1 ≠ k2` the profiles differ exactly when `CP ≠ 0`. The
zero-input conclusion and the equivalence `C1 ≠ C2 ↔ CP ≠ 0` for distinct rates are additional
wanted conclusions, not statements of Theorem 2.

The plasma profile carries no regularity hypothesis, so it may jump at onset as in
the source's bolus and sum-of-exponentials profiles; the site profiles are
continuous with zero initial values and satisfy the exchange equation as a right
derivative at every time. Erdal et al. state Theorem 2 for the profiles of their Eq. (2);
here any plasma profile is allowed, the exchange equation is read as a right derivative, and
the single-site part is stated for every nonzero output. For plasma profiles continuous on
`[0, ∞)` the corresponding conclusions are proved as
`Domains.Biology.Biophysics.InterstitialFluid.plasma_identifiable_from_two_isf_sites`.

Source: M. K. Erdal, T. E. Kippin, J. P. Hespanha, K. W. Plaxco, "Methods of
estimating plasma pharmacokinetics from minimally invasive, high temporal resolution
measurements of interstitial fluid drug concentrations", Clin. Transl. Sci. 18 (2025),
e70248, Definition 2, Theorem 2, Proposition S2 and Eq. (2),
https://doi.org/10.1111/cts.70248. -/
public theorem_wanted plasma_identifiability_two_site :
  (∀ k : ℝ, ∀ CP C : ℝ → ℝ,
    IsSingleSiteSolution k CP C → C ≠ 0 →
      ∃ k' : ℝ, ∃ CP' : ℝ → ℝ, IsSingleSiteSolution k' CP' C ∧ CP' ≠ CP) ∧
  (∀ k1 k2 k1' k2' : ℝ, ∀ CP CP' C1 C2 : ℝ → ℝ,
    IsTwoSiteSolution k1 k2 CP C1 C2 →
      IsTwoSiteSolution k1' k2' CP' C1 C2 →
        k1 ≠ k2 → k1' ≠ k2' → C1 ≠ C2 →
          k1 = k1' ∧ k2 = k2' ∧ CP = CP') ∧
  (∀ k1 k2 : ℝ, ∀ CP C1 C2 : ℝ → ℝ,
    IsTwoSiteSolution k1 k2 CP C1 C2 → CP = 0 → C1 = 0 ∧ C2 = 0) ∧
  ∀ k1 k2 : ℝ, ∀ CP C1 C2 : ℝ → ℝ,
    IsTwoSiteSolution k1 k2 CP C1 C2 → k1 ≠ k2 → (C1 ≠ C2 ↔ CP ≠ 0)

end WantedExt.Biology.PlasmaIdentifiabilityTwoSiteWanted
