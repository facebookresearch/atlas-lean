/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field

/-!
# The Krull dimension of a plane curve over a field

For a field `F` and a nonzero `g ∈ F[x, y]` (as `MvPolynomial (Fin 2) F`), the ring
`F[x, y] / (g)` has Krull dimension at most `1`
(`MvPolynomial.ringKrullDim_quotient_span_singleton_le_one`): `F[x, y]` has dimension `2`, and
dividing by a nonzerodivisor lowers the dimension by at least one.
-/

@[expose] public section

namespace MvPolynomial

/-- **A plane curve over a field has dimension at most one.** For a field `F` and a nonzero
polynomial `g ∈ F[x, y]`, the Krull dimension of `F[x, y] / (g)` is at most `1`. In particular this
holds for every nonconstant `g`, so every prime of `F[x, y] / (g)` has height at most `1`.

This is the dimension of a hypersurface used for the Jacobian criterion for a plane curve over a
ring. On a fibre, take `g` to be the image of `f` in `κ(𝔭)[x, y]`; the bound applies when this
image is nonzero.

Source: The Stacks Project, Definition 10.136.5 (Tag 00SP), which uses dimension `n - c` of the
nonempty fibres in its definition of a relative global complete intersection
`R[x_1, …, x_n] / (f_1, …, f_c)`; here `n = 2` and `c = 1`, over a field. The result here proves
only the upper bound. -/
theorem ringKrullDim_quotient_span_singleton_le_one {F : Type*} [Field F]
    {g : MvPolynomial (Fin 2) F} (hg : g ≠ 0) :
    ringKrullDim (MvPolynomial (Fin 2) F ⧸ Ideal.span {g}) ≤ 1 := by
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hg)
  rw [ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    Nat.card_eq_fintype_card, Fintype.card_fin, zero_add] at h
  generalize ringKrullDim (MvPolynomial (Fin 2) F ⧸ Ideal.span {g}) = d at h ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd h (by decide)
    | coe n =>
      rw [← WithBot.coe_one, ← WithBot.coe_add, ← WithBot.coe_natCast, WithBot.coe_le_coe] at h
      have : n + 1 ≤ 2 := by exact_mod_cast h
      exact_mod_cast (by omega : n ≤ 1)

end MvPolynomial
