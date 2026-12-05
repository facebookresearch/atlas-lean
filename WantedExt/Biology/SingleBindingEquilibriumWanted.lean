/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.Basic

/-!
# Closed-form complex concentration of a single binding equilibrium

Quasi-steady state of `A + B ⇌ C`: at equilibrium the complex concentration is the unique
root of a quadratic in `[0, min A_T B_T]`, given in closed form, with hyperbolic-saturation
and titration limits in the `B_T ≪ A_T` and `K ≪ A_T, B_T` regimes.
-/

@[expose] public section

namespace WantedExt.Biology.SingleBindingEquilibriumWanted

open Filter Topology

/-- The closed-form equilibrium complex concentration for totals `A_T`, `B_T` and dissociation
constant `K`: `(A_T + B_T + K - √((A_T + B_T + K)^2 - 4 * A_T * B_T)) / 2`. -/
noncomputable def complexConc (A_T B_T K : ℝ) : ℝ :=
  (A_T + B_T + K - Real.sqrt ((A_T + B_T + K)^2 - 4 * A_T * B_T)) / 2

/-- **Quasi-steady state of a single binding equilibrium** (Halter–Murray–Allgöwer 2019,
Section 3.2, Proposition 1): two species `A` and `B` form a complex `C = A:B` by the reversible
reaction `A + B ⇌ C` with association and dissociation rates `kPos, kNeg > 0` and dissociation
constant `K = kNeg / kPos`. Mass conservation fixes the totals `A_T = A + C` and `B_T = B + C`;
in cell-free transcription-translation models this covers RNA-polymerase/sigma-factor
holoenzyme formation, holoenzyme/constitutive-promoter binding, and ribosome/mRNA binding, all
assumed fast compared with elongation. At equilibrium `A * B = K * C`, and with the free
concentrations `A = A_T - C`, `B = B_T - C`, the complex concentration is the unique root of
`C^2 - (A_T + B_T + K) * C + A_T * B_T = 0` in `[0, min A_T B_T]`, namely
`complexConc A_T B_T K`. The nonnegativity hypotheses `0 ≤ A_T` and `0 ≤ B_T` are the source's
standing assumption that totals are concentrations. The two limiting regimes are formalized as
`Filter.Tendsto` claims: hyperbolic saturation `C ≈ B_T * A_T / (A_T + K)` for `B_T ≪ A_T` as
the relative error tending to zero (the ratio of `complexConc A_T b K` to `b * A_T / (A_T + K)`
tends to `1` as `b` tends to `0` from above), under the side condition `0 < A_T` since the
source's `B_T ≪ A_T` presupposes positive `A_T` and at `A_T = 0` both sides vanish identically;
and titration `C ≈ min A_T B_T` for `K ≪ A_T, B_T` as `complexConc A_T B_T k` tending to
`min A_T B_T` as `k` tends to `0` from above. The remark that the single-pair formula does
not apply when several species compete for one partner is recorded here as context, not as a
formal claim.

Source: W. Halter, R. M. Murray and F. Allgöwer, "Analysis of primitive genetic interactions
for the design of a genetic signal differentiator", Synthetic Biology (2019), Section 3.2,
Equations (8)-(13) and Proposition 1, https://doi.org/10.1093/synbio/ysz015, PMCID PMC7445770. -/
public theorem_wanted existsUnique_complex
    (kPos kNeg K A_T B_T : ℝ)
    (hkPos : 0 < kPos) (hkNeg : 0 < kNeg)
    (hK : K = kNeg / kPos)
    (hA : 0 ≤ A_T) (hB : 0 ≤ B_T) :
    (A_T - complexConc A_T B_T K) * (B_T - complexConc A_T B_T K)
      = K * complexConc A_T B_T K ∧
    (complexConc A_T B_T K)^2 - (A_T + B_T + K) * complexConc A_T B_T K
      + A_T * B_T = 0 ∧
    0 ≤ complexConc A_T B_T K ∧
    complexConc A_T B_T K ≤ min A_T B_T ∧
    (∀ C, 0 ≤ C → C ≤ min A_T B_T →
      C^2 - (A_T + B_T + K) * C + A_T * B_T = 0 → C = complexConc A_T B_T K) ∧
    (0 < A_T → Tendsto (fun b => complexConc A_T b K / (b * (A_T / (A_T + K))))
      (𝓝[>] 0) (𝓝 1)) ∧
    Tendsto (fun k => complexConc A_T B_T k) (𝓝[>] 0) (𝓝 (min A_T B_T))

end WantedExt.Biology.SingleBindingEquilibriumWanted
