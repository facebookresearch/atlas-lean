/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerOrderQuotient
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Linear coordinates on relative prime-power order quotients

The existing additive quotient is the quotient by the submodule obtained by restricting the
smaller ideal to the larger one. It therefore has the original residue ring's scalar action.
The marked cyclic group carries the action obtained by reducing those scalars. The marked
additive equivalence is linear for these actions, with its original map and inverse.
-/

@[expose] public noncomputable section

namespace CategoryTheory.higherInfinitesimals

local notation "A[" p "," n "]" => ZMod (p ^ n)
local notation "d[" n "," k "," l "]" => (n ⌈/⌉ (k + 1) - n ⌈/⌉ (l + 1))

/-- The denominator ideal as a submodule of the numerator ideal. -/
abbrev primePowerOrderSubmodule (p n k l : ℕ) :
    Submodule (A[p,n]) (primePowerOrderIdeal p n l) :=
  (primePowerOrderIdeal p n k).comap (primePowerOrderIdeal p n l).subtype

/-- The denominator submodule forgets to the subgroup of the original relative quotient. -/
@[simp]
theorem primePowerOrderSubmodule_toAddSubgroup (p n k l : ℕ) :
    (primePowerOrderSubmodule p n k l).toAddSubgroup = primePowerOrderSubgroup p n k l := rfl

/-- The native module quotient and the existing additive quotient have the same carrier. -/
theorem primePowerOrderModuleQuotient_eq (p n k l : ℕ) :
    ((primePowerOrderIdeal p n l) ⧸ primePowerOrderSubmodule p n k l) =
      PrimePowerOrderQuotient p n k l := rfl

/-- The original coefficient action on the existing relative additive quotient is the native
submodule quotient action. -/
instance primePowerOrderQuotientModule (p n k l : ℕ) :
    Module (A[p,n]) (PrimePowerOrderQuotient p n k l) :=
  Submodule.Quotient.module (primePowerOrderSubmodule p n k l)

/-- The quotient action is computed by scalar multiplication on an actual ideal representative. -/
theorem primePowerOrderQuotient_smul_mk (p n k l : ℕ) (a : A[p,n])
    (x : primePowerOrderIdeal p n l) :
    a • QuotientAddGroup.mk' (primePowerOrderSubgroup p n k l) x =
      QuotientAddGroup.mk' (primePowerOrderSubgroup p n k l) (a • x) := rfl

/-- The marked cyclic modulus divides the original coefficient modulus. -/
theorem primePowerOrderMarkedModulus_dvd (p n k l : ℕ) : p ^ d[n,k,l] ∣ p ^ n := by
  apply Nat.pow_dvd_pow
  refine (Nat.sub_le ..).trans ((ceilDiv_le_iff_le_mul (Nat.succ_pos k)).2 ?_)
  simpa using Nat.mul_le_mul_right n (Nat.succ_le_succ (Nat.zero_le k))

/-- The marked cyclic group is a module over the original ring via the native modulus cast. -/
abbrev primePowerOrderMarkedModule (p n k l : ℕ) :
    Module (A[p,n]) (A[p,d[n,k,l]]) :=
  Module.compHom (A[p,d[n,k,l]])
    (ZMod.castHom (primePowerOrderMarkedModulus_dvd p n k l) (A[p,d[n,k,l]]))

section Marked

attribute [local instance] primePowerOrderMarkedModule

/-- Scalar multiplication on the marked cyclic group first reduces the scalar. -/
theorem primePowerOrderMarked_smul (p n k l : ℕ) (a : A[p,n]) (x : A[p,d[n,k,l]]) :
    a • x = ZMod.castHom (primePowerOrderMarkedModulus_dvd p n k l) _ a * x := rfl

/-- The marked cyclic equivalence of the native quotient is linear over the original ring. -/
def primePowerOrderQuotientLinearEquiv {p n k l : ℕ} (hp : p.Prime) (h : k ≤ l) :
    A[p,d[n,k,l]] ≃ₗ[A[p,n]] PrimePowerOrderQuotient p n k l :=
  { primePowerOrderQuotientEquiv hp h with
    map_smul' := by
      intro r x
      exact ZMod.map_smul (primePowerOrderQuotientEquiv (n := n) hp h) r x }

/-- Forgetting linearity gives exactly the original marked additive equivalence. -/
@[simp]
theorem primePowerOrderQuotientLinearEquiv_toAddEquiv {p n k l : ℕ} (hp : p.Prime) (h : k ≤ l) :
    (primePowerOrderQuotientLinearEquiv (n := n) hp h).toAddEquiv =
      primePowerOrderQuotientEquiv (n := n) hp h := rfl

end Marked

end CategoryTheory.higherInfinitesimals
