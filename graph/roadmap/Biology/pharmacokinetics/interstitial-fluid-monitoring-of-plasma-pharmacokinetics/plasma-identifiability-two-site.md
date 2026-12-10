# Plasma identifiability for right-derivative site solutions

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

## Sources

- M. K. Erdal, T. E. Kippin, J. P. Hespanha, K. W. Plaxco, "Methods of estimating plasma pharmacokinetics from minimally invasive, high temporal resolution measurements of interstitial fluid drug concentrations", Clin. Transl. Sci. 18 (2025), e70248, Definition 2, Theorem 2, Proposition S2 and Eq. (2), https://doi.org/10.1111/cts.70248.
