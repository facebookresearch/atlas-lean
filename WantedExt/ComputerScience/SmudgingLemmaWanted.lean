/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Cslib.Probability.PMF
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Integer smudging lemma

Adding uniform integer noise from `[-Bsm, Bsm]` to a bounded value `|e| ≤ B` masks `e`
within statistical distance at most `B / Bsm`, flooding the decryption noise in FHE
circuit-privacy proofs.

Sources: G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan and D. Wichs,
"Multiparty Computation with Low Communication, Computation and Interaction via Threshold
FHE", EUROCRYPT 2012, LNCS 7237, Lemma 2.1 (DOI 10.1007/978-3-642-29011-4_29);
L. Ducas and D. Stehlé, "Sanitization of FHE Ciphertexts", EUROCRYPT 2016, LNCS 9665,
Section 2 (DOI 10.1007/978-3-662-49890-3_12).
-/

@[expose] public section

namespace Cslib.Crypto.Smudging

open MathlibExt.Probability.TotalVariationDistance

/-- **Uniform integer smudging noise.** `smudgingNoise Bsm` is the uniform distribution on the
integer interval `I = {-Bsm, …, Bsm}`, as a `PMF ℤ` via
`Cslib.Probability.PMF.uniformOfFinset`. The interval has cardinality `2 * Bsm + 1`
(`Int.card_Icc`). -/
noncomputable def smudgingNoise (Bsm : ℕ) : PMF ℤ :=
  Cslib.Probability.PMF.uniformOfFinset (Finset.Icc (-(Bsm : ℤ)) (Bsm : ℤ))
    (Finset.nonempty_Icc.mpr (neg_le_self_iff.mpr (Nat.cast_nonneg _)))

/-- **Integer smudging lemma.** Let `B` and `Bsm` be naturals (the source's integers `B ≥ 0`
and `Bsm ≥ 1`) with `0 < Bsm`, and write `U` for `smudgingNoise Bsm`. Then:
(1) for every fixed integer `e` with `|e| ≤ B`, the shifted law `e + U` and `U` satisfy
`Δ(e + U, U) ≤ B / Bsm`;
(2) for every dimension `m ≥ 1` and vector `e : Fin m → ℤ` with `|e i| ≤ B` for all `i`
(`‖e‖∞ ≤ B`), the coordinatewise-shifted product law and `U^m` satisfy
`Δ(e + U^m, U^m) ≤ m * B / Bsm`.
Here `Δ` is `totalVariationDist` of the induced measures (the event supremum, which on
discrete types is half the `ℓ₁` distance); the shifted product is stated as the product of
the shifted marginals, the law of `e + u` for `u ← U^m`.

Sources: G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan and D. Wichs,
"Multiparty Computation with Low Communication, Computation and Interaction via Threshold
FHE", EUROCRYPT 2012, LNCS 7237, Lemma 2.1 (DOI 10.1007/978-3-642-29011-4_29);
L. Ducas and D. Stehlé, "Sanitization of FHE Ciphertexts", EUROCRYPT 2016, LNCS 9665,
Section 2 (DOI 10.1007/978-3-662-49890-3_12). -/
theorem_wanted smudgingLemma {B Bsm : ℕ} (hBsm : 0 < Bsm) :
    (∀ e : ℤ, |e| ≤ (B : ℤ) →
      totalVariationDist (smudgingNoise Bsm).toMeasure
        ((smudgingNoise Bsm).map (e + ·)).toMeasure ≤ (B : ℝ) / (Bsm : ℝ)) ∧
    (∀ m : ℕ, 0 < m → ∀ e : Fin m → ℤ, (∀ i, |e i| ≤ (B : ℤ)) →
      totalVariationDist (MeasureTheory.Measure.pi fun _ : Fin m => (smudgingNoise Bsm).toMeasure)
        (MeasureTheory.Measure.pi fun i : Fin m =>
          ((smudgingNoise Bsm).map (e i + ·)).toMeasure) ≤
        (m : ℝ) * (B : ℝ) / (Bsm : ℝ))

end Cslib.Crypto.Smudging

end
