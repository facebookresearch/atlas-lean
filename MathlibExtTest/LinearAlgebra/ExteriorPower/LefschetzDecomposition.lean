/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.LefschetzDecomposition

/-!
# Tests for the Lefschetz decomposition of an exterior algebra

These examples restate hard Lefschetz, the Lefschetz decomposition and its directness, the
primitive criterion and the vanishing of primitive vectors above the middle degree, for a basis
indexed by `κ ⊕ κ` and for one indexed by `Fin n ⊕ Fin n`, and check consequences such as
`ωⁿ ≠ 0`.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.ExteriorPower.LefschetzDecomposition

open _root_.ExteriorAlgebra

variable {K W : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]

section General

variable {κ : Type*} [Fintype κ] (e : Module.Basis (κ ⊕ κ) K W)

-- `L` and `Λ` form a Lefschetz pair of length `2 n`, with `n = Fintype.card κ`.
example : Module.End.IsLefschetzPair (lefschetzOp e) (dualLefschetzOp e) (exteriorGrade K W)
    (Fintype.card κ) :=
  isLefschetzPair_lefschetzOp e

-- Hard Lefschetz in the middle degree: `L⁰` on `⋀ⁿ W` (the identity) is a bijection.
example : Set.BijOn (lefschetzOp e ^ (Fintype.card κ - Fintype.card κ))
    (⋀[K]^(Fintype.card κ) W : Set (ExteriorAlgebra K W))
    (⋀[K]^(2 * Fintype.card κ - Fintype.card κ) W) :=
  bijOn_pow_lefschetzOp e le_rfl

end General

variable {n : ℕ} (e : Module.Basis (Fin n ⊕ Fin n) K W)

-- Hard Lefschetz: `Lⁿ⁻ᵏ : ⋀ᵏ W → ⋀²ⁿ⁻ᵏ W` is bijective for `k ≤ n` (here `Fintype.card (Fin n)`
-- is `n` by `simp`).
example {k : ℕ} (hk : k ≤ n) :
    Set.BijOn (lefschetzOp e ^ (n - k)) (⋀[K]^k W : Set (ExteriorAlgebra K W))
      (⋀[K]^(2 * n - k) W) := by
  simpa using bijOn_pow_lefschetzOp e (k := k) (by simpa using hk)

-- In particular `ωⁿ ≠ 0` when `n` pairs are given (the top degree is reached from `1`).
example : (lefschetzOp e ^ n) 1 ≠ 0 := by
  intro h
  have h1 : (1 : ExteriorAlgebra K W) ∈ ⋀[K]^0 W := by
    rw [exteriorPower, pow_zero]
    exact Submodule.one_le.mp le_rfl
  have := (bijOn_pow_lefschetzOp e (Nat.zero_le _)).injOn h1 (Submodule.zero_mem _)
    (by rw [Nat.sub_zero, Fintype.card_fin, h, map_zero])
  exact one_ne_zero this

-- The decomposition of `⋀ᵏ W`, and its directness.
example (k : ℕ) :
    ⨆ r : ℕ, (Module.End.lefschetzPrimitive (dualLefschetzOp e) (exteriorGrade K W)
      (k - 2 * r)).map (lefschetzOp e ^ r) = ⋀[K]^k W :=
  iSup_map_pow_lefschetzOp e k

example (k : ℕ) :
    iSupIndep fun r : ℕ => (Module.End.lefschetzPrimitive (dualLefschetzOp e)
      (exteriorGrade K W) (k - 2 * r)).map (lefschetzOp e ^ r) :=
  iSupIndep_map_pow_lefschetzOp e k

-- Primitive vectors: `Λ α = 0 ↔ Lⁿ⁻ᵏ⁺¹ α = 0` in degree `k ≤ n`; vanishing above `n`.
example {k : ℕ} (hk : k ≤ n) {x : ExteriorAlgebra K W} (hx : x ∈ ⋀[K]^k W) :
    dualLefschetzOp e x = 0 ↔ (lefschetzOp e ^ (n - k + 1)) x = 0 := by
  simpa using dualLefschetzOp_eq_zero_iff_pow_lefschetzOp_eq_zero e (k := k) (by simpa using hk) hx

example {k : ℕ} (hk : n < k) {x : ExteriorAlgebra K W} (hx : x ∈ ⋀[K]^k W)
    (hΛ : dualLefschetzOp e x = 0) : x = 0 :=
  eq_zero_of_dualLefschetzOp_eq_zero_of_lt e (by simpa using hk) hx hΛ

-- The exterior powers above the dimension vanish.
example [FiniteDimensional K W] {k : ℕ} (hk : Module.finrank K W < k) : ⋀[K]^k W = ⊥ :=
  exteriorPower_eq_bot_of_finrank_lt hk

-- The grading by exterior powers makes sense over any commutative ring.
example {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (k : ℕ) :
    exteriorGrade R V k = ⋀[R]^k V :=
  exteriorGrade_natCast k

end MathlibExtTest.LinearAlgebra.ExteriorPower.LefschetzDecomposition
