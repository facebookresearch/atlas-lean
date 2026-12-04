/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.FrobeniusTrace
public import MathlibExt.FieldTheory.CyclotomicCharacter
public import MathlibExt.RingTheory.Valuation.InertiaSubgroupIn
public import MathlibExt.RingTheory.Valuation.LiesOverPrime

import MathlibExt.RingTheory.Valuation.FrobeniusRootsOfUnity
import MathlibExt.RingTheory.Valuation.InertiaRootsOfUnity

/-!
# The cyclotomic character on inertia and Frobenius at a valuation subring not over `ℓ`

Let `k` be a field, `ℓ` a prime and `A` a valuation subring of the algebraic closure `k̄` that
does not lie over `ℓ` (`¬ A.LiesOverPrime ℓ`: `ℓ` is a unit of `A`). This file computes the
`ℓ`-adic cyclotomic character `χ_ℓ = Field.ellAdicCyclotomicCharacter k ℓ` of `G_k` on the
inertia subgroup and on the Frobenius elements of `A`:

* `Field.ellAdicCyclotomicCharacter_eq_one_of_mem_inertiaSubgroupIn`: `χ_ℓ(σ) = 1` for `σ` in the
  inertia subgroup of `A`;
* `Field.ellAdicCyclotomicCharacter_eq_of_isFrobeniusAt`: `χ_ℓ(σ) = q` for `σ` a Frobenius at `q`
  for `A`.

Both follow from the action on `ℓ`-power roots of unity, whose orders are units of `A`: inertia
fixes them
(`ValuationSubring.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn_of_not_mem_nonunits`)
and a Frobenius at `q` raises them to the `q`-th power
(`ValuationSubring.IsFrobeniusAt.apply_of_pow_eq_one`); `Field.eq_ellAdicCyclotomicCharacter`
then identifies the character. For `k = ℚ` and `A` lying over a prime `p ≠ ℓ`, they say that
`χ_ℓ` is unramified at `p` and that `χ_ℓ(Frob_p) = p`.

## References

* J. S. Milne, *Algebraic Number Theory*, version 3.08, 2020,
  https://www.jmilne.org/math/CourseNotes/ANT.pdf: Theorem 6.4 (c), p. 99 (a prime `p ∤ n` is
  unramified in `ℚ(ζ_n)`), and Example 8.18, p. 143 (for a prime `p ∤ n`, the Frobenius element
  at `p` in `Gal(ℚ(ζ_n)/ℚ)` maps `ζ_n` to `ζ_n ^ p`).
-/

public section

namespace Field

variable {k : Type*} [Field k]

/-- If `A` does not lie over `ℓ`, then `ℓ ≠ 0` in `k`. -/
private theorem natCast_ne_zero_of_not_liesOverPrime {ℓ : ℕ}
    {A : ValuationSubring (AlgebraicClosure k)} (hA : ¬ A.LiesOverPrime ℓ) : (ℓ : k) ≠ 0 := by
  intro h
  apply hA
  have h0 : ((ℓ : ℕ) : AlgebraicClosure k) = 0 := by
    rw [← map_natCast (algebraMap k (AlgebraicClosure k)), h, map_zero]
  change ((ℓ : ℕ) : AlgebraicClosure k) ∈ A.nonunits
  rw [h0, ValuationSubring.mem_nonunits_iff, map_zero]
  exact zero_lt_one

/-- If `A` does not lie over `ℓ`, then `ℓ ^ n` is a unit of `A`. -/
private theorem pow_notMem_nonunits {ℓ : ℕ} {A : ValuationSubring (AlgebraicClosure k)}
    (hA : ¬ A.LiesOverPrime ℓ) (n : ℕ) : ((ℓ ^ n : ℕ) : AlgebraicClosure k) ∉ A.nonunits := by
  have hv : A.valuation (ℓ : AlgebraicClosure k) = 1 := by
    refine le_antisymm ((A.valuation_le_one_iff _).mpr (natCast_mem A.toSubring ℓ)) ?_
    have hA' : ¬ ((ℓ : ℕ) : AlgebraicClosure k) ∈ A.nonunits := hA
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at hA'
    exact hA'
  rw [ValuationSubring.mem_nonunits_iff, not_lt, Nat.cast_pow, map_pow, hv, one_pow]

/-- On an `ℓ ^ n`-th root of unity, raising to the residue of `c` modulo `ℓ ^ n` is raising to
`c`. -/
private theorem pow_toZModPow_natCast_val {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ}
    {ζ : AlgebraicClosure k} (hζ : ζ ^ ℓ ^ n = 1) (c : ℕ) :
    ζ ^ (PadicInt.toZModPow n (c : ℤ_[ℓ])).val = ζ ^ c := by
  rw [map_natCast, ZMod.val_natCast, ← pow_eq_pow_mod c hζ]

/-- **The `ℓ`-adic cyclotomic character is trivial on inertia at a valuation subring not lying
over `ℓ`.** Let `k` be a field, `ℓ` a prime (`Fact ℓ.Prime`), `A` a valuation subring of the
algebraic closure `k̄ = AlgebraicClosure k` that does not lie over `ℓ` (`¬ A.LiesOverPrime ℓ`:
`ℓ` is a unit of `A`), and `σ ∈ G_k` an element of the inertia subgroup of `A`
(`σ ∈ A.inertiaSubgroupIn k`). Then `Field.ellAdicCyclotomicCharacter k ℓ σ = 1`.

Classical case over `ℚ`: J. S. Milne, *Algebraic Number Theory*, version 3.08, Theorem 6.4 (c),
p. 99: a prime `p ∤ n` is unramified in `ℚ(ζ_n)`, so inertia at `p` fixes the `ℓ`-power roots of
unity for `p ≠ ℓ`. -/
theorem ellAdicCyclotomicCharacter_eq_one_of_mem_inertiaSubgroupIn (ℓ : ℕ) [Fact ℓ.Prime]
    {A : ValuationSubring (AlgebraicClosure k)} (hA : ¬ A.LiesOverPrime ℓ)
    {σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k} (hσ : σ ∈ A.inertiaSubgroupIn k) :
    ellAdicCyclotomicCharacter k ℓ σ = 1 := by
  refine Units.ext ?_
  rw [Units.val_one, ← Nat.cast_one]
  refine (eq_ellAdicCyclotomicCharacter k ℓ (natCast_ne_zero_of_not_liesOverPrime hA) σ _
    fun n ζ hζ => ?_).symm
  rw [pow_toZModPow_natCast_val hζ, pow_one]
  exact ValuationSubring.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn_of_not_mem_nonunits
    hσ (pow_ne_zero n (Fact.out : ℓ.Prime).ne_zero) (pow_notMem_nonunits hA n) hζ

/-- **The `ℓ`-adic cyclotomic character of a Frobenius at `q` for a valuation subring not lying
over `ℓ` is `q`.** Let `k` be a field, `ℓ` a prime (`Fact ℓ.Prime`), `A` a valuation subring of
the algebraic closure `k̄ = AlgebraicClosure k` that does not lie over `ℓ`
(`¬ A.LiesOverPrime ℓ`: `ℓ` is a unit of `A`), `q : ℕ`, and `σ ∈ G_k` a Frobenius at `q` for `A`
(`A.IsFrobeniusAt σ q`: `σ` lies in the decomposition subgroup of `A` and acts on the residue
field of `A` by `x ↦ x ^ q`). Then `(Field.ellAdicCyclotomicCharacter k ℓ σ : ℤ_[ℓ]) = q`.

Classical case over `ℚ`: J. S. Milne, *Algebraic Number Theory*, version 3.08, Example 8.18,
p. 143: for a prime `p ∤ n`, the Frobenius element at `p` in `Gal(ℚ(ζ_n)/ℚ)` maps `ζ_n` to
`ζ_n ^ p`. -/
theorem ellAdicCyclotomicCharacter_eq_of_isFrobeniusAt (ℓ : ℕ) [Fact ℓ.Prime]
    {A : ValuationSubring (AlgebraicClosure k)} (hA : ¬ A.LiesOverPrime ℓ)
    {σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k} {q : ℕ} (hσ : A.IsFrobeniusAt σ q) :
    (ellAdicCyclotomicCharacter k ℓ σ : ℤ_[ℓ]) = q := by
  refine (eq_ellAdicCyclotomicCharacter k ℓ (natCast_ne_zero_of_not_liesOverPrime hA) σ _
    fun n ζ hζ => ?_).symm
  rw [pow_toZModPow_natCast_val hζ]
  exact hσ.apply_of_pow_eq_one (pow_notMem_nonunits hA n) hζ

end Field
