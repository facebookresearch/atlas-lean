/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

import MathlibExt.LinearAlgebra.ExteriorPower.Contraction

/-!
# The Lefschetz operators on an exterior algebra

Let `R` be a commutative ring, `W` an `R`-module and `e : Basis (κ ⊕ κ) R W` a basis, for a
finite type `κ` with `n = Fintype.card κ` elements, indexed by the `n` pairs
`(aᵢ, bᵢ) = (e (inl i), e (inr i))`, with coordinate functionals `αᵢ, βᵢ` (the indexing of
symplectic bases, as in `IsSymplecticBasis`). On the exterior algebra `⋀ W` consider:

* the *fundamental form* `ω = ∑ᵢ aᵢ ∧ bᵢ` (`ExteriorAlgebra.fundamentalForm`), the Kähler form of
  a hermitian vector space of dimension `n` written in an adapted real basis;
* the *Lefschetz operator* `L x = ω ∧ x` (`ExteriorAlgebra.lefschetzOp`), of degree `+2`;
* the *dual Lefschetz operator* `Λ x = ∑ᵢ βᵢ ⌋ (αᵢ ⌋ x)` (`ExteriorAlgebra.dualLefschetzOp`), of
  degree `-2`, where `⌋` is contraction (Mathlib's `CliffordAlgebra.contractLeft`). Classically
  `Λ` is defined as the adjoint of `L` for the inner product making `e` orthonormal; that
  description is not used or proved here.

The main result is the commutation relation
`L (Λ x) - Λ (L x) = (k - n) • x` for `x ∈ ⋀ᵏ W`
(`ExteriorAlgebra.lefschetzOp_dualLefschetzOp_sub`). Since `L` raises and `Λ` lowers degrees by
`2`, `H = [L, Λ]` then also satisfies `[H, L] = 2 L` and `[H, Λ] = -2 Λ` on each `⋀ᵏ W`, so
`L`, `Λ`, `H` give an action of `sl₂` on the sum of the exterior powers, with `H` acting on
`⋀ᵏ W` as `k - n`.
The relation follows from the single-pair identity
`[aᵢ ∧ bᵢ ∧ ·, βⱼ ⌋ αⱼ ⌋ ·] = δᵢⱼ (aᵢ ∧ αᵢ ⌋ · + bᵢ ∧ βᵢ ⌋ · - 1)`, which is
`ExteriorAlgebra.ι_mul_ι_mul_contractLeft_contractLeft_sub` specialised to basis pairs, and from
the fact that
`∑ⱼ bⱼ ∧ (b*ⱼ ⌋ x) = k • x` on `⋀ᵏ W` for any finite basis `b`
(`ExteriorAlgebra.sum_ι_mul_contractLeft_coord`).

## References

* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer (2005), Section 1.2,
  Proposition 1.2.26 (here with `Λ` defined by contractions).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open CliffordAlgebra Finset

noncomputable section

namespace ExteriorAlgebra

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]

/-! ### Wedging and contracting with single vectors -/

/-- **The single-pair commutation relation.** For vectors `a, b` and functionals `α, β`, the
commutator of `x ↦ a ∧ b ∧ x` and `x ↦ β ⌋ (α ⌋ x)` is
`(β a α b - α a β b) x + α a · b ∧ (β ⌋ x) - β a · b ∧ (α ⌋ x) - α b · a ∧ (β ⌋ x) +
β b · a ∧ (α ⌋ x)`. -/
theorem ι_mul_ι_mul_contractLeft_contractLeft_sub (a b : W) (α β : Module.Dual R W)
    (x : ExteriorAlgebra R W) :
    ι R a * (ι R b * contractLeft β (contractLeft α x)) -
        contractLeft β (contractLeft α (ι R a * (ι R b * x))) =
      (β a * α b - α a * β b) • x + α a • (ι R b * contractLeft β x) -
        β a • (ι R b * contractLeft α x) - α b • (ι R a * contractLeft β x) +
        β b • (ι R a * contractLeft α x) := by
  simp only [contractLeft_ι_mul, map_sub, map_smul, mul_sub, mul_smul_comm, smul_sub]
  rw [CliffordAlgebra.contractLeft_comm β α x]
  simp only [mul_neg, smul_smul, sub_smul, mul_comm (α b) (β a)]
  abel

/-! ### The degree operator -/

variable {ι' : Type*} [Fintype ι'] (b : Module.Basis ι' R W)

/-- For a finite basis `b` of `W`, the operator `N = ∑ⱼ bⱼ ∧ (b*ⱼ ⌋ ·)` satisfies
`N (m ∧ y) = m ∧ y + m ∧ N y` for every vector `m`. -/
theorem sum_ι_mul_contractLeft_coord_ι_mul (m : W) (y : ExteriorAlgebra R W) :
    ∑ j, ι R (b j) * contractLeft (b.coord j) (ι R m * y) =
      ι R m * y + ι R m * ∑ j, ι R (b j) * contractLeft (b.coord j) y := by
  simp only [contractLeft_ι_mul, mul_sub, sum_sub_distrib, mul_sum]
  have h1 : ∑ j, ι R (b j) * (b.coord j m • y) = ι R m * y := by
    simp_rw [mul_smul_comm, ← smul_mul_assoc, ← map_smul, ← sum_mul, ← map_sum,
      Module.Basis.coord_apply, b.sum_repr]
  rw [h1]
  simp only [CliffordAlgebra.ι_mul_ι_mul_of_isOrtho _ (QuadraticMap.IsOrtho.all (b _) m),
    sum_neg_distrib, sub_neg_eq_add]

/-- **The degree operator.** For a finite basis `b` of `W` and `x` in the `k`-th exterior power,
`∑ⱼ bⱼ ∧ (b*ⱼ ⌋ x) = k • x`. -/
theorem sum_ι_mul_contractLeft_coord {k : ℕ} {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^k W) :
    ∑ j, ι R (b j) * contractLeft (b.coord j) x = (k : R) • x := by
  rw [← ιMulti_span_fixedDegree R k] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    induction k with
    | zero => simp [ιMulti_zero_apply]
    | succ k ih =>
      rw [ιMulti_succ_apply, sum_ι_mul_contractLeft_coord_ι_mul, ih _]
      push_cast
      rw [mul_smul_comm, add_smul, one_smul, add_comm]
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, mul_add, sum_add_distrib, hy, hz, smul_add]
  | smul r y _ hy => simp only [map_smul, mul_smul_comm, ← smul_sum, hy, smul_comm r]

/-! ### The Lefschetz operators -/

variable {κ : Type*} [Fintype κ] (e : Module.Basis (κ ⊕ κ) R W)

/-- The *fundamental form* `ω = ∑ᵢ e (inl i) ∧ e (inr i)` of a basis of `W` indexed by `κ ⊕ κ`,
that is, by `Fintype.card κ` pairs. -/
def fundamentalForm : ExteriorAlgebra R W :=
  ∑ i, ι R (e (.inl i)) * ι R (e (.inr i))

/-- The *Lefschetz operator* `L x = ω ∧ x`, for the fundamental form `ω` of `e`. -/
def lefschetzOp : Module.End R (ExteriorAlgebra R W) :=
  LinearMap.mulLeft R (fundamentalForm e)

/-- The *dual Lefschetz operator* `Λ x = ∑ᵢ βᵢ ⌋ (αᵢ ⌋ x)`, where `αᵢ`, `βᵢ` are the coordinate
functionals of `e` at `inl i`, `inr i`. -/
def dualLefschetzOp : Module.End R (ExteriorAlgebra R W) :=
  ∑ i, contractLeft (e.coord (.inr i)) ∘ₗ contractLeft (e.coord (.inl i))

theorem lefschetzOp_apply (x : ExteriorAlgebra R W) :
    lefschetzOp e x = ∑ i, ι R (e (.inl i)) * (ι R (e (.inr i)) * x) := by
  simp [lefschetzOp, fundamentalForm, sum_mul, mul_assoc]

theorem dualLefschetzOp_apply (x : ExteriorAlgebra R W) :
    dualLefschetzOp e x =
      ∑ i, contractLeft (e.coord (.inr i)) (contractLeft (e.coord (.inl i)) x) := by
  simp [dualLefschetzOp]

/-- The fundamental form has degree `2`. -/
theorem fundamentalForm_mem_exteriorPower : fundamentalForm e ∈ ⋀[R]^2 W :=
  Submodule.sum_mem _ fun i _ => by
    rw [exteriorPower, pow_two]
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)

/-- `L` raises degrees by `2`. -/
theorem lefschetzOp_mem_exteriorPower {k : ℕ} {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^k W) :
    lefschetzOp e x ∈ ⋀[R]^(k + 2) W := by
  rw [add_comm, exteriorPower, pow_add]
  exact Submodule.mul_mem_mul (fundamentalForm_mem_exteriorPower e) hx

/-- Contraction kills the degree-`0` part. -/
theorem contractLeft_eq_zero_of_mem_exteriorPower_zero (d : Module.Dual R W)
    {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^0 W) : contractLeft d x = 0 := by
  rw [exteriorPower, pow_zero, Submodule.one_eq_range] at hx
  obtain ⟨r, rfl⟩ := hx
  exact contractLeft_algebraMap _ d r

/-- `Λ` lowers degrees by `2`. -/
theorem dualLefschetzOp_mem_exteriorPower {k : ℕ} {x : ExteriorAlgebra R W}
    (hx : x ∈ ⋀[R]^(k + 2) W) : dualLefschetzOp e x ∈ ⋀[R]^k W := by
  rw [dualLefschetzOp_apply]
  exact Submodule.sum_mem _ fun i _ =>
    contractLeft_mem_exteriorPower R W _ k _ (contractLeft_mem_exteriorPower R W _ (k + 1) _ hx)

/-- `Λ` vanishes in degrees `0` and `1`. -/
theorem dualLefschetzOp_apply_eq_zero_of_lt_two {k : ℕ} (hk : k < 2) {x : ExteriorAlgebra R W}
    (hx : x ∈ ⋀[R]^k W) : dualLefschetzOp e x = 0 := by
  rw [dualLefschetzOp_apply]
  refine sum_eq_zero fun i _ => ?_
  interval_cases k
  · rw [contractLeft_eq_zero_of_mem_exteriorPower_zero _ hx, map_zero]
  · exact contractLeft_eq_zero_of_mem_exteriorPower_zero _
      (contractLeft_mem_exteriorPower R W _ 0 _ hx)

/-- **The commutation relation `[L, Λ] = H`.** For `x` in the `k`-th exterior power of `W`,
`L (Λ x) - Λ (L x) = (k - n) • x`, where `n = Fintype.card κ` is the number of pairs of the
basis `e`. -/
theorem lefschetzOp_dualLefschetzOp_sub {k : ℕ} {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^k W) :
    lefschetzOp e (dualLefschetzOp e x) - dualLefschetzOp e (lefschetzOp e x) =
      ((k - Fintype.card κ : ℤ) : R) • x := by
  classical
  have hpair (i j : κ) :
      ι R (e (.inl i)) * (ι R (e (.inr i)) *
          contractLeft (e.coord (.inr j)) (contractLeft (e.coord (.inl j)) x)) -
        contractLeft (e.coord (.inr j)) (contractLeft (e.coord (.inl j))
          (ι R (e (.inl i)) * (ι R (e (.inr i)) * x))) =
      if i = j then ι R (e (.inr i)) * contractLeft (e.coord (.inr i)) x +
          ι R (e (.inl i)) * contractLeft (e.coord (.inl i)) x - x else 0 := by
    rw [ι_mul_ι_mul_contractLeft_contractLeft_sub]
    by_cases h : i = j
    · subst h
      simp [Module.Basis.coord_apply]
      abel
    · simp [Module.Basis.coord_apply, h, Ne.symm h]
  have hdeg := sum_ι_mul_contractLeft_coord e hx
  rw [Fintype.sum_sum_type] at hdeg
  rw [lefschetzOp_apply, dualLefschetzOp_apply, dualLefschetzOp_apply, lefschetzOp_apply]
  simp only [map_sum, mul_sum]
  rw [Finset.sum_comm (f := fun j i => contractLeft (e.coord (.inr j))
    (contractLeft (e.coord (.inl j)) (ι R (e (.inl i)) * (ι R (e (.inr i)) * x)))),
    ← sum_sub_distrib]
  simp only [← sum_sub_distrib, hpair, sum_ite_eq, mem_univ, ite_true]
  rw [sum_sub_distrib, sum_add_distrib, add_comm, hdeg, sum_const, card_univ]
  push_cast
  simp only [sub_smul, Nat.cast_smul_eq_nsmul]

/-- The commutation relation `L (Λ x) - Λ (L x) = (k - n) • x` on `⋀ᵏ W` for a basis indexed by
`Fin n ⊕ Fin n`: `lefschetzOp_dualLefschetzOp_sub` with `Fintype.card (Fin n) = n`. -/
theorem lefschetzOp_dualLefschetzOp_sub_fin {n : ℕ} (e : Module.Basis (Fin n ⊕ Fin n) R W)
    {k : ℕ} {x : ExteriorAlgebra R W} (hx : x ∈ ⋀[R]^k W) :
    lefschetzOp e (dualLefschetzOp e x) - dualLefschetzOp e (lefschetzOp e x) =
      ((k - n : ℤ) : R) • x := by
  simpa using lefschetzOp_dualLefschetzOp_sub e hx

end ExteriorAlgebra
