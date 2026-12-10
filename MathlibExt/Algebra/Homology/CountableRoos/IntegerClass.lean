/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.Completion
public import MathlibExt.Algebra.Homology.CountableRoos.Transport
public import Lean.Elab.Tactic.Omega

/-!
# A nonzero integral countable Roos class

For the actual inverse tower of integers with transition multiplication
by three, the constant sequence one is not a countable difference.
Its cokernel class is nonzero and is annihilated by two. The obstruction
is proved by an impossible infinite strict descent of integer absolute
values, retaining the original operator and categorical cokernel.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open LinearMap.CountableRoos

namespace ModuleCat.CountableRoos.IntegerClass

def triple : ℤ →ₗ[ℤ] ℤ := (3 : ℤ) • LinearMap.id

@[simp]
theorem triple_apply (a : ℤ) : triple a = 3 * a := by simp [triple]

def ones : Sequences ℤ := fun _ => 1

/-- The constant one sequence cannot be the original countable difference
of an integer sequence. No comparison map or inverse-limit vanishing is assumed. -/
theorem ones_not_in_range : ones ∉ (difference triple).range := by
  rintro ⟨a, ha⟩
  have hstep (n : ℕ) : a n - 3 * a (n + 1) = 1 := by
    simpa only [difference_apply, triple_apply, ones] using congrFun ha n
  let z : ℕ → ℤ := fun n => 2 * a n + 1
  have hz (n : ℕ) : z n = 3 * z (n + 1) := by
    dsimp [z]
    have h := hstep n
    omega
  have hne (n : ℕ) : z n ≠ 0 := by
    dsimp [z]
    omega
  have habs (n : ℕ) : (z n).natAbs = 3 * (z (n + 1)).natAbs := by
    rw [hz, Int.natAbs_mul]
    rfl
  have hpos (n : ℕ) : 1 ≤ (z n).natAbs := by
    have h : (z n).natAbs ≠ 0 := by
      intro hzero
      exact hne n (Int.natAbs_eq_zero.mp hzero)
    omega
  have hbound (n : ℕ) : n + (z n).natAbs ≤ (z 0).natAbs := by
    induction n with
    | zero => omega
    | succ n ih =>
        have h₁ := habs n
        have h₂ := hpos (n + 1)
        omega
  have h := hbound ((z 0).natAbs + 1)
  omega

def integralClass : Cokernel triple := (difference triple).range.mkQ ones

theorem integralClass_ne_zero : integralClass ≠ 0 := by
  intro h
  exact ones_not_in_range (Submodule.Quotient.eq_zero_iff_mem.mp h)

/-- The nonzero class has the explicit integral annihilator two. -/
theorem two_smul_integralClass : (2 : ℤ) • integralClass = 0 := by
  have h : (2 : ℤ) • ones = difference triple (fun _ => -1) := by
    funext n
    simp [ones, difference_apply, triple_apply]
  change (2 : ℤ) • (difference triple).range.mkQ ones = 0
  rw [← map_smul, h]
  exact Submodule.Quotient.eq_zero_iff_mem.mpr ⟨fun _ => -1, rfl⟩

def doubling : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id

theorem doubling_triple : doubling.comp triple = triple.comp doubling := by
  ext x
  simp [doubling, triple, mul_assoc, mul_left_comm, mul_comm]

def doubleCokernelMap : Cokernel triple →ₗ[ℤ] Cokernel triple :=
  cokernelMap triple triple doubling doubling_triple

/-- The original noninvertible integral coefficient map induces the
actual Roos cokernel map and kills the retained nonzero class. -/
theorem doubleCokernelMap_integralClass : doubleCokernelMap integralClass = 0 := by
  rw [doubleCokernelMap, integralClass, cokernelMap_mkQ]
  have h : sequenceMap doubling ones = (2 : ℤ) • ones := by
    funext n
    simp [sequenceMap_apply, doubling]
  rw [h, map_smul]
  exact two_smul_integralClass

theorem concreteCokernel_not_isZero :
    ¬ IsZero (ModuleCat.of ℤ (Cokernel triple)) := by
  intro h
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (Cokernel triple) :=
    ModuleCat.ofHom (LinearMap.smulRight (LinearMap.id : ℤ →ₗ[ℤ] ℤ) integralClass)
  have hf := h.eq_of_tgt f 0
  have h₁ := congrArg (fun g => g (1 : ℤ)) hf
  exact integralClass_ne_zero (by simpa [f] using h₁)

/-- The nonzero object is the actual native categorical Roos cokernel. -/
theorem nativeCokernel_not_isZero :
    ¬ IsZero (cokernel (ModuleCat.ofHom (difference triple))) := by
  intro h
  let e := differenceCokernelIso triple
  let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ (Cokernel triple) :=
    ModuleCat.ofHom (LinearMap.smulRight (LinearMap.id : ℤ →ₗ[ℤ] ℤ) integralClass)
  have hf : f = 0 := by
    have hx := h.eq_of_tgt (f ≫ e.inv) 0
    have hy := congrArg (fun g => g ≫ e.hom) hx
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp] using hy
  have h₁ := congrArg (fun g => g (1 : ℤ)) hf
  exact integralClass_ne_zero (by simpa [f] using h₁)

end ModuleCat.CountableRoos.IntegerClass
