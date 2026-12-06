/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.Sl2LefschetzDecomposition
public import MathlibExt.LinearAlgebra.ExteriorPower.Lefschetz

import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The Lefschetz decomposition of an exterior algebra

Let `K` be a field of characteristic zero, `W` a `K`-vector space and
`e : Basis (κ ⊕ κ) K W` a basis indexed by `n = Fintype.card κ` pairs, with Lefschetz operators
`L = ω ∧ ·` and `Λ` (`ExteriorAlgebra.lefschetzOp`, `ExteriorAlgebra.dualLefschetzOp`). Grading
`⋀ W` by the exterior powers `⋀ᵏ W` (`ExteriorAlgebra.exteriorGrade`), the pair `L`, `Λ` is a
Lefschetz pair of length `2 n` (`ExteriorAlgebra.isLefschetzPair_lefschetzOp`), so the results of
`MathlibExt.Algebra.Lie.Sl2LefschetzDecomposition` apply. With `Pᵏ = ⋀ᵏ W ⊓ ker Λ` the
*primitive* `k`-vectors:

* **the Lefschetz decomposition**: `⋀ᵏ W = ⨁_{r ≥ 0} Lʳ (Pᵏ⁻²ʳ)`
  (`ExteriorAlgebra.iSup_map_pow_lefschetzOp`, `ExteriorAlgebra.iSupIndep_map_pow_lefschetzOp`);
* **hard Lefschetz**: for `k ≤ n`, `Lⁿ⁻ᵏ` maps `⋀ᵏ W` bijectively onto `⋀²ⁿ⁻ᵏ W`
  (`ExteriorAlgebra.bijOn_pow_lefschetzOp`);
* primitive vectors vanish in degrees `k > n`, and for `k ≤ n` a `k`-vector `α` is primitive if and
  only if `Lⁿ⁻ᵏ⁺¹ α = 0` (`ExteriorAlgebra.dualLefschetzOp_eq_zero_iff_pow_lefschetzOp_eq_zero`).

The last point is the exterior-algebra case of the primitive criterion for Lefschetz pairs over a
field of characteristic zero,
`Module.End.IsLefschetzPair.mem_lefschetzPrimitive_iff_pow_apply_eq_zero`, proved in
`MathlibExt.Algebra.Lie.Sl2LefschetzDecomposition`.

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Section 1.2,
  Proposition 1.2.30 (here for the exterior algebra of `W` with `Λ` defined by contractions).
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Module Finset

noncomputable section

namespace ExteriorAlgebra

section Grade

variable (R W : Type*) [CommRing R] [AddCommGroup W] [Module R W]

/-- The grading of the exterior algebra by exterior powers, indexed by `ℤ`: `⋀ᵏ W` in degree
`k ≥ 0` and `⊥` in negative degrees. -/
def exteriorGrade (k : ℤ) : Submodule R (ExteriorAlgebra R W) :=
  if 0 ≤ k then ⋀[R]^k.toNat W else ⊥

variable {R W}

@[simp]
theorem exteriorGrade_natCast (k : ℕ) : exteriorGrade R W k = ⋀[R]^k W := by
  simp [exteriorGrade]

theorem exteriorGrade_of_neg {k : ℤ} (hk : k < 0) : exteriorGrade R W k = ⊥ := by
  simp [exteriorGrade, not_le.mpr hk]

end Grade

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

variable {κ : Type*} [Fintype κ] (e : Basis (κ ⊕ κ) K W)

/-- **`L` and `Λ` form a Lefschetz pair** for the grading of the exterior algebra by exterior
powers. For a basis `e` of `W` indexed by `n = Fintype.card κ` pairs, the pair has length `2 n`
(the top degree), and its parameter is the number `n` of pairs. This does not require
characteristic zero. -/
theorem isLefschetzPair_lefschetzOp :
    End.IsLefschetzPair (lefschetzOp e) (dualLefschetzOp e) (exteriorGrade K W)
      (Fintype.card κ) where
  apply_mem_of_mem k x hx := by
    rcases lt_or_ge k 0 with hk | hk
    · rw [exteriorGrade_of_neg hk, Submodule.mem_bot] at hx
      simp [hx]
    · lift k to ℕ using hk
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring, exteriorGrade_natCast]
      exact lefschetzOp_mem_exteriorPower e (by simpa using hx)
  apply_mem_of_mem' k x hx := by
    rcases lt_or_ge k 2 with hk | hk
    · rcases lt_or_ge k 0 with hk0 | hk0
      · rw [exteriorGrade_of_neg hk0, Submodule.mem_bot] at hx
        simp [hx]
      · lift k to ℕ using hk0
        rw [dualLefschetzOp_apply_eq_zero_of_lt_two e (k := k) (by omega) (by simpa using hx)]
        exact Submodule.zero_mem _
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 2 := ⟨(k - 2).toNat, by omega⟩
      rw [show ((j : ℤ) + 2 - 2) = j by ring, exteriorGrade_natCast]
      rw [show (j : ℤ) + 2 = ((j + 2 : ℕ) : ℤ) by push_cast; ring, exteriorGrade_natCast] at hx
      exact dualLefschetzOp_mem_exteriorPower e hx
  sub_apply_eq k x hx := by
    rcases lt_or_ge k 0 with hk | hk
    · rw [exteriorGrade_of_neg hk, Submodule.mem_bot] at hx
      simp [hx]
    · lift k to ℕ using hk
      exact lefschetzOp_dualLefschetzOp_sub e (by simpa using hx)
  grade_eq_bot_of_lt k hk := exteriorGrade_of_neg hk
  grade_eq_bot_of_gt k hk := by
    lift k to ℕ using (by omega)
    rw [exteriorGrade_natCast]
    have : Subsingleton (⋀[K]^k W) :=
      exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := K) (g := e) e.span_eq k
        (by rw [Nat.card_eq_fintype_card, Fintype.card_sum]; omega)
    exact Submodule.subsingleton_iff_eq_bot.mp this

variable [CharZero K]

/-- **The Lefschetz decomposition of `⋀ᵏ W`.** Let `K` be a field of characteristic zero and `e` a
basis of `W` indexed by `n = Fintype.card κ` pairs, with Lefschetz operators `L = lefschetzOp e` and
`Λ = dualLefschetzOp e`. Then `⋀ᵏ W` is the sum over `r : ℕ` of the images under `Lʳ` of the
primitive `(k - 2 r)`-vectors, the degree `k - 2 r` computed in `ℤ`. -/
theorem iSup_map_pow_lefschetzOp (k : ℕ) :
    ⨆ r : ℕ, (End.lefschetzPrimitive (dualLefschetzOp e) (exteriorGrade K W)
      (k - 2 * r)).map (lefschetzOp e ^ r) = ⋀[K]^k W := by
  simpa using (isLefschetzPair_lefschetzOp e).iSup_map_pow_lefschetzPrimitive k

/-- **The Lefschetz decomposition of `⋀ᵏ W` is direct.** Let `K` be a field of characteristic zero
and `e` a basis of `W` indexed by `n = Fintype.card κ` pairs, with Lefschetz operators
`L = lefschetzOp e` and `Λ = dualLefschetzOp e`. Then the images under `Lʳ`, `r : ℕ`, of the
primitive `(k - 2 r)`-vectors are independent. -/
theorem iSupIndep_map_pow_lefschetzOp (k : ℕ) :
    iSupIndep fun r : ℕ => (End.lefschetzPrimitive (dualLefschetzOp e) (exteriorGrade K W)
      (k - 2 * r)).map (lefschetzOp e ^ r) :=
  (isLefschetzPair_lefschetzOp e).iSupIndep_map_pow_lefschetzPrimitive k

/-- **Hard Lefschetz for the exterior algebra.** Let `K` be a field of characteristic zero and `e` a
basis of `W` indexed by `n = Fintype.card κ` pairs, with Lefschetz operators `L = lefschetzOp e` and
`Λ = dualLefschetzOp e`. For `k ≤ n`, `Lⁿ⁻ᵏ` maps `⋀ᵏ W` bijectively onto `⋀²ⁿ⁻ᵏ W`. -/
theorem bijOn_pow_lefschetzOp {k : ℕ} (hk : k ≤ Fintype.card κ) :
    Set.BijOn (lefschetzOp e ^ (Fintype.card κ - k)) (⋀[K]^k W : Set (ExteriorAlgebra K W))
      (⋀[K]^(2 * Fintype.card κ - k) W) := by
  have := (isLefschetzPair_lefschetzOp e).bijOn_pow (k := k) (m := Fintype.card κ - k)
    (by omega)
  rwa [exteriorGrade_natCast, show (k : ℤ) + 2 * ((Fintype.card κ - k : ℕ) : ℤ) =
    ((2 * Fintype.card κ - k : ℕ) : ℤ) by omega, exteriorGrade_natCast] at this

/-- Let `K` be a field of characteristic zero and `e` a basis of `W` indexed by `n = Fintype.card κ`
pairs, with Lefschetz operators `L = lefschetzOp e` and `Λ = dualLefschetzOp e`. For `k > n`, a
`k`-vector `x` with `Λ x = 0` is zero. (On the whole algebra `Λ` has a nonzero kernel.) -/
theorem eq_zero_of_dualLefschetzOp_eq_zero_of_lt {k : ℕ} (hk : Fintype.card κ < k)
    {x : ExteriorAlgebra K W} (hx : x ∈ ⋀[K]^k W) (hΛ : dualLefschetzOp e x = 0) : x = 0 :=
  (isLefschetzPair_lefschetzOp e).eq_zero_of_mem_lefschetzPrimitive_of_lt (j := k)
    ⟨by simpa using hx, hΛ⟩ (by omega)

/-- **Primitive vectors.** Let `K` be a field of characteristic zero and `e` a basis of `W` indexed
by `n = Fintype.card κ` pairs, with Lefschetz operators `L = lefschetzOp e` and
`Λ = dualLefschetzOp e`. For `k ≤ n` and `α ∈ ⋀ᵏ W`, `Λ α = 0` if and only if `Lⁿ⁻ᵏ⁺¹ α = 0`. -/
theorem dualLefschetzOp_eq_zero_iff_pow_lefschetzOp_eq_zero {k : ℕ} (hk : k ≤ Fintype.card κ)
    {x : ExteriorAlgebra K W} (hx : x ∈ ⋀[K]^k W) :
    dualLefschetzOp e x = 0 ↔ (lefschetzOp e ^ (Fintype.card κ - k + 1)) x = 0 := by
  have := (isLefschetzPair_lefschetzOp e).mem_lefschetzPrimitive_iff_pow_apply_eq_zero
    (k := k) (by simpa using hx)
  rw [show ((Fintype.card κ : ℤ) - k + 1).toNat = Fintype.card κ - k + 1 by omega] at this
  rw [← this]
  exact ⟨fun h => ⟨by simpa using hx, h⟩, fun h => h.2⟩

end ExteriorAlgebra
