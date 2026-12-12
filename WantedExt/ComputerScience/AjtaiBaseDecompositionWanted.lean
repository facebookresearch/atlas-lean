/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.AjtaiRelaxedBinding
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Matrix.Basic

@[expose] public section

open Polynomial
open scoped BigOperators

namespace Cslib.Crypto.Protocols.LatticeFolding

noncomputable def ajtaiDigitReduction (q j : ℕ) :
    AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]) →+* AjtaiRing q j :=
  AdjoinRoot.map (Int.castRingHom (ZMod q)) (X ^ (2 ^ j) + 1)
    (X ^ (2 ^ j) + 1) (by
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
      exact dvd_rfl)

def IsAjtaiBalancedDecomposition {q j m k : ℕ} (b : ℕ)
    (w : Fin m → AjtaiRing q j)
    (d : Fin k → Fin m → AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X])) : Prop :=
  (∀ i a, AdjoinRoot.coeffSupNorm (ajtaiMonic j) (d i a) ≤ ((b : ℝ) - 1) / 2) ∧
    (fun a => ajtaiLift (w a)) = ∑ i, (b : ℤ) ^ i.val • d i

noncomputable def ajtaiMultilinearExtension {q j m ℓ : ℕ}
    (ι : Fin m ↪ (Fin ℓ → Bool)) (w : Fin m → AjtaiRing q j) :
    MvPolynomial (Fin ℓ) (AjtaiRing q j) :=
  ∑ a, MvPolynomial.C (w a) *
    ∏ t, if ι a t then MvPolynomial.X t else 1 - MvPolynomial.X t

noncomputable def ajtaiRecombineWithCost {q j n : ℕ} (b : ℕ)
    (C : List (Fin n → AjtaiRing q j)) : (Fin n → AjtaiRing q j) × ℕ :=
  C.foldr (fun c acc => (c + (b : AjtaiRing q j) • acc.1, acc.2 + 1)) (0, 0)

/-- **Base-b decomposition commutes with Ajtai commitments.** For odd `b ≥ 3`, a witness
`w ∈ R_q^m` of centered coefficient norm strictly below `b^k / 2` has a unique length-`k`
balanced decomposition of its centered integral lift in `R = ℤ[X]/(X^(2^j) + 1)`.
Every integral digit has coefficient norm at most `(b - 1) / 2`. All divisions in these
inequalities are real divisions. Reduction gives reconstruction in `R_q` and the identity
`Aw = ∑ i, b^i • A(d_i mod q)`; the reduced digit vectors satisfy the same norm bound.

For any injective placement of the witness coordinates in a Boolean cube, zero-pad the
remaining entries. Its multilinear extension is
`∑ a, w_a ∏ t, (if ι(a)_t then X_t else 1 - X_t)`.
Evaluations at every point of `R_q^ℓ` recombine with the same powers of `b`.

For arbitrary claimed digit commitments `C_i`, Horner recombination starts at zero and
processes `C_{k-1}, …, C_0` by `acc := C_i + b • acc`. It returns their weighted sum and
counts exactly `k` scalar multiplications of commitment vectors, including multiplication
of the initial zero. Each such operation multiplies all `n` components by a ring scalar,
so it comprises `n` componentwise ring multiplications; additions and the final equality
comparison are uncharged. The check accepts exactly when the weighted sum of commitment
errors is zero. This is a consistency check, not a claim that each commitment is genuine.

Uniqueness is integral, before reduction; modular reconstruction alone need not be unique.
The elementary identities hold for every natural modulus `q`, including `q = 0` and `q = 1`;
strong sampling and relaxed binding impose no hypotheses here.

Source: Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-based Folding Scheme and its
Applications to Succinct Proof Systems*, ASIACRYPT 2025,
[IACR ePrint 2024/257](https://eprint.iacr.org/2024/257), §3.2.2 (equation (11) and Figure 2),
for splitting a witness into `k` digit vectors with `w = ∑ i, b^i w_i` and recombining their
commitments and multilinear-extension evaluations with the same powers of `b`; there `b^k = B`,
`‖w‖∞ < B < q/2` and the digits have coefficients of absolute value less than `b`. The balanced
form for odd `b`, uniqueness and the counted Horner check are not stated there. -/
theorem_wanted ajtaiBaseDecomposition {q j m n k : ℕ} (b : ℕ)
    (hb : Odd b) (hb₃ : 3 ≤ b) (w : Fin m → AjtaiRing q j)
    (hw : ajtaiVectorNorm w < (b : ℝ) ^ k / 2)
    (A : Matrix (Fin n) (Fin m) (AjtaiRing q j)) :
    (∃! d : Fin k → Fin m → AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]),
      IsAjtaiBalancedDecomposition b w d) ∧
    ∀ d : Fin k → Fin m → AdjoinRoot (X ^ (2 ^ j) + 1 : ℤ[X]),
      IsAjtaiBalancedDecomposition b w d →
      let v : Fin k → Fin m → AjtaiRing q j :=
        fun i a => ajtaiDigitReduction q j (d i a)
      w = ∑ i, (b : AjtaiRing q j) ^ i.val • v i ∧
      (∀ i, ajtaiVectorNorm (v i) ≤ ((b : ℝ) - 1) / 2) ∧
      A.mulVec w = ∑ i, (b : AjtaiRing q j) ^ i.val • A.mulVec (v i) ∧
      (∀ (ℓ : ℕ) (ι : Fin m ↪ (Fin ℓ → Bool)) (r : Fin ℓ → AjtaiRing q j),
        MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing q j)) r
            (ajtaiMultilinearExtension ι w) =
          ∑ i, (b : AjtaiRing q j) ^ i.val *
            MvPolynomial.eval₂Hom (RingHom.id (AjtaiRing q j)) r
              (ajtaiMultilinearExtension ι (v i))) ∧
      (∀ C : Fin k → Fin n → AjtaiRing q j,
        ajtaiRecombineWithCost b (List.ofFn C) =
            (∑ i, (b : AjtaiRing q j) ^ i.val • C i, k) ∧
          ((ajtaiRecombineWithCost b (List.ofFn C)).1 = A.mulVec w ↔
            ∑ i, (b : AjtaiRing q j) ^ i.val • (C i - A.mulVec (v i)) = 0))

end Cslib.Crypto.Protocols.LatticeFolding

end
