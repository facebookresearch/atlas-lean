/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Signatures.MLDSA.Decompositions

namespace Cslib.Crypto.Signatures.MLDSA

open Polynomial

/-- **Joint rounding with an admissible Decompose radix.** Fix an odd prime `q` and a positive even
`α = 2 * γ₂` dividing `q - 1` with `2 * α < q` throughout. Use the
canonical representative `r.val` in `[0, q)`. Power2Round reconstructs it with radix `2 ^ d`
and a low part in `(-2 ^ d / 2, 2 ^ d / 2]`, choosing the positive endpoint on a tie.
The doubled bound below is the interval `(-2 ^ (d - 1), 2 ^ (d - 1)]` for positive `d`
and also describes the existing width-zero operation.

For a positive even divisor `α = 2 * γ₂` of `q - 1` with `2 * α < q`, preliminary
Decompose parts reconstruct `r.val` with low part in `(-γ₂, γ₂]`. If their multiple is
`q - 1`, the output is `(0, lo - 1)`; otherwise it is `(hi, lo)`. HighBits and LowBits
are the output's first and second projections. HighBits lies in `[0, (q - 1) / α)`;
after correction LowBits lies in `[-γ₂, γ₂]`, and reconstruction holds modulo `q`.

Both operations act coefficientwise on polynomials and vectors. Here `R_q` is the
standardized ring `ZMod q[X] / (X ^ 256 + 1)`, represented by `AdjoinRoot`; coefficients
are read from canonical remainders, and vectors have arbitrary natural length `k`.
Projecting each output pair gives coefficientwise HighBits and LowBits.

Sources: Léo Ducas et al., *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*,
IACR Transactions on Cryptographic Hardware and Embedded Systems, 2018(1), §2.4,
https://doi.org/10.13154/tches.v2018.i1.238-268; National Institute of Standards and Technology,
*Module-Lattice-Based Digital Signature Standard*, FIPS 204 (2024), §7.4, Algorithms 35–38,
https://doi.org/10.6028/NIST.FIPS.204. -/
public theorem_wanted power2Round_decompose_spec {q α : ℕ} [NeZero q] [NeZero α]
    (hq : q.Prime) (hodd : Odd q) (γ₂ : ℕ) (hα : α = 2 * γ₂)
    (hdvd : α ∣ q - 1) (hsize : 2 * α < q) :
    (∀ (d : ℕ) (r : ZMod q) (hi lo : ℤ),
      power2Round d r = (hi, lo) ↔
        (r.val : ℤ) = hi * (2 ^ d : ℤ) + lo ∧
          lo * 2 ∈ Set.Ioc (-(2 ^ d : ℤ)) (2 ^ d)) ∧
    (∀ r : ZMod q, ∃ hi lo : ℤ,
      (r.val : ℤ) = hi * α + lo ∧ lo ∈ Set.Ioc (-(γ₂ : ℤ)) γ₂ ∧
        decompose α r =
          if (r.val : ℤ) - lo = (q : ℤ) - 1 then (0, lo - 1) else (hi, lo)) ∧
    (2 ≤ (q - 1) / α) ∧
    (∀ r : ZMod q,
      (0 ≤ (decompose α r).1 ∧ (decompose α r).1 < ((q : ℤ) - 1) / α) ∧
        (decompose α r).2 ∈ Set.Icc (-(γ₂ : ℤ)) γ₂ ∧
        (((decompose α r).1 * α + (decompose α r).2 : ℤ) : ZMod q) = r) ∧
    (∀ (d : ℕ) (p : (ZMod q)[X]) (j : Fin 256),
      power2RoundCoeffs d (AdjoinRoot.mk _ p) j =
        power2Round d ((p %ₘ (X ^ 256 + 1)).coeff j)) ∧
    (∀ (p : (ZMod q)[X]) (j : Fin 256),
      decomposeCoeffs α (AdjoinRoot.mk _ p) j =
        decompose α ((p %ₘ (X ^ 256 + 1)).coeff j)) ∧
    (∀ (k d : ℕ) (v : Fin k → (ZMod q)[X]) (i : Fin k) (j : Fin 256),
      power2RoundVector d (fun t ↦ AdjoinRoot.mk _ (v t)) i j =
        power2Round d (((v i) %ₘ (X ^ 256 + 1)).coeff j)) ∧
    (∀ (k : ℕ) (v : Fin k → (ZMod q)[X]) (i : Fin k) (j : Fin 256),
      decomposeVector α (fun t ↦ AdjoinRoot.mk _ (v t)) i j =
        decompose α (((v i) %ₘ (X ^ 256 + 1)).coeff j))

end Cslib.Crypto.Signatures.MLDSA
