/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.ComputerScience.AjtaiRelaxedBinding
public import Mathlib.Algebra.Field.ZMod

/-!
# Short elements are invertible in partially splitting cyclotomic rings

For powers of two `d ≥ κ > 1` and a prime `q ≡ 2κ + 1 (mod 4κ)`, the polynomial `X^d + 1`
factors over `ZMod q` into `κ` irreducible polynomials of degree `d / κ`, every nonzero element
of `(ZMod q)[X]/(X^d + 1)` whose centered coefficients all have absolute value below
`q^(1/κ) / √κ` is a unit, and a finite set whose differences are all that short is a strong
sampling set.

## References

* Vadim Lyubashevsky, Gregor Seiler, "Short, Invertible Elements in Partially Splitting
  Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT (2018).
-/

public section

open Polynomial UniqueFactorizationMonoid

namespace Cslib.Crypto.Protocols.LatticeFolding

/-- **Short elements are invertible in partially splitting cyclotomic rings.** Let `d = 2^j` and
`κ = 2^k` be powers of two with `d ≥ κ > 1`, and let `q` be a prime with `q ≡ 2κ + 1 (mod 4κ)`.
For `y` in `(ZMod q)[X]/(X^d + 1)` (`AjtaiRing q j`), write `‖y‖∞` for
`AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift y)`: the largest absolute value of the
coefficients of the representative of `y` of degree less than `d`, each lifted by
`ZMod.valMinAbs` to the congruent integer of least absolute value, in `[-(q-1)/2, (q-1)/2]` as
`q` is odd. Then:

* `X^d + 1` factors over `ZMod q` into exactly `κ` irreducible polynomials of degree `d / κ`: its
  normalized factors, which are its monic irreducible factors counted with multiplicity, are `κ`
  in number and each has degree `d / κ`;
* every nonzero `y` in `(ZMod q)[X]/(X^d + 1)` with `‖y‖∞ < q^(1/κ) / √κ` is a unit;
* every finite set `C` in that ring with `‖a - b‖∞ < q^(1/κ) / √κ` for all `a, b ∈ C` is a strong
  sampling set (`IsStrongSamplingSet C`: `a - b` is a unit for all distinct `a, b ∈ C`).

Here `q^(1/κ)` is the real power, `√κ` the real square root, and `d / κ` natural-number division,
which is exact since `κ ∣ d`.

Source: Vadim Lyubashevsky, Gregor Seiler, "Short, Invertible Elements in Partially Splitting
Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs", EUROCRYPT (2018). The
source states the first two clauses; it applies the second to differences of challenges but does
not state the third. -/
public theorem_wanted partialSplitting_and_isUnit_of_short {j k : ℕ} (hkj : 2 ^ k ≤ 2 ^ j)
    (hk : 1 < 2 ^ k) {q : ℕ} [Fact q.Prime] (hq : q ≡ 2 * 2 ^ k + 1 [MOD 4 * 2 ^ k]) :
    ((normalizedFactors (X ^ (2 ^ j) + 1 : (ZMod q)[X])).card = 2 ^ k ∧
      ∀ g ∈ normalizedFactors (X ^ (2 ^ j) + 1 : (ZMod q)[X]), g.natDegree = 2 ^ j / 2 ^ k) ∧
    (∀ y : AjtaiRing q j, y ≠ 0 →
      AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift y) <
        (q : ℝ) ^ ((1 : ℝ) / 2 ^ k) / √(2 ^ k) → IsUnit y) ∧
    ∀ C : Finset (AjtaiRing q j),
      (∀ a ∈ C, ∀ b ∈ C, AdjoinRoot.coeffSupNorm (ajtaiMonic j) (ajtaiLift (a - b)) <
        (q : ℝ) ^ ((1 : ℝ) / 2 ^ k) / √(2 ^ k)) →
      IsStrongSamplingSet C

end Cslib.Crypto.Protocols.LatticeFolding
