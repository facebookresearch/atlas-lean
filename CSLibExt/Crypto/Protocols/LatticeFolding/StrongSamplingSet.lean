/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.AdjoinRoot.CoeffNorm

/-!
# Strong sampling sets

In the modular quotient `(ZMod q)[X]/(X^(2^j) + 1)`, a finite set is strong if every difference of
distinct members is a unit. This condition imposes no size or norm requirement. Section 2 of
*LatticeFold+* assumes a prime `q > 2`; the predicate here extends the definition to any natural
modulus.

For norm control, apply `AdjoinRoot.centeredLift` with `f = X^(2^j) + 1` over `ℤ`. The modular
quotient is the quotient by the coefficientwise reduction of `f`. For `q > 0`, the coefficient
lifts lie in `(-q/2, q/2]`; the positive tie at an even modulus is a Lean convention extending
the source's odd-prime case. At `q = 0`, coefficients are already integers. The operator norm of
this lift bounds the growth in `w₁ + r * w₂` by `AdjoinRoot.coeffSupNorm_add_mul_le`, with `r` the
lifted challenge and all fold arithmetic in `ℤ[X]/(f)`.

## References

* Dan Boneh and Binyi Chen, *LatticeFold: A Lattice-Based Folding Scheme and Its Applications to
  Succinct Proof Systems*, ASIACRYPT 2025, LNCS 16247 (2026), pp. 330–362.
* Dan Boneh and Binyi Chen, *LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for
  Succinct Proof Systems*, CRYPTO 2025, LNCS 16006, pp. 327–361, Section 2, “Norms” and
  “Strong sampling sets”.
-/

public section

open Polynomial

namespace Cslib.Crypto.Protocols.LatticeFolding

/-- **Strong sampling set.** A finite set `C` in `(ZMod q)[X]/(X^(2^j) + 1)` is strong if the
 difference `a - b` of every pair of distinct members is a unit in that quotient. The condition
 is vacuous on empty and singleton sets and does not require a norm bound. This extends the
 definition in Boneh and Chen, *LatticeFold+*, Section 2, “Strong sampling sets” from prime `q > 2`
 to any natural `q`; in particular `ZMod 0` is `ℤ` and `ZMod 1` is the zero ring. -/
def IsStrongSamplingSet {q j : ℕ}
    (C : Finset (AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]))) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≠ b → IsUnit (a - b)

/-- **Unit-difference criterion.** For any natural `q` and `j`, a finite set `C` in
 `(ZMod q)[X]/(X^(2^j) + 1)` is strong if and only if `a - b` is a unit for all distinct
 `a, b ∈ C`. -/
lemma isStrongSamplingSet_iff {q j : ℕ}
    {C : Finset (AdjoinRoot (X ^ (2 ^ j) + 1 : (ZMod q)[X]))} :
    IsStrongSamplingSet C ↔ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → IsUnit (a - b) :=
  Iff.rfl

end Cslib.Crypto.Protocols.LatticeFolding
