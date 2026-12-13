/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic

/-!
# Orders of finite-support coordinates
-/

public noncomputable section
namespace ModuleCat.TorOrders
variable {ι A : Type*} [AddCommGroup A]

private lemma tuple_order (x : ι →₀ A) :
    addOrderOf x = x.support.lcm (fun i => addOrderOf (x i)) := by
  classical
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr; ext i
    change x.support.lcm (fun j => addOrderOf (x j)) • x i = 0
    by_cases h : i ∈ x.support
    · exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (Finset.dvd_lcm h)
    · rw [Finsupp.notMem_support_iff.mp h, smul_zero]
  · apply Finset.lcm_dvd; intro i _
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (DFunLike.congr_fun (addOrderOf_nsmul_eq_zero x) i)

private lemma lcm_realized (s : Finset ι) (f : ι → A) :
    ∃ a : A, addOrderOf a = s.lcm (fun i => addOrderOf (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨v, hv⟩ := ih
    obtain ⟨z, _, hz⟩ := (AddCommute.all (f i) v).exists_addOrderOf_eq_lcm
    exact ⟨z, by rw [Finset.lcm_insert, ← hv]; exact hz⟩

/-- **An order detected in finite-support coordinates already occurs in the coefficient group.**
For every finitely supported tuple with entries in an abelian group $A$, there is an element
of $A$ with exactly the order of the tuple. Different prime powers may come from different
coordinates. For the zero tuple the witness can be zero, of order one.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.A, Exercise 6, printed p. 267, for the common-order criterion for integral Tor. The
finite-support order lemma used in the proof is derived here. -/
lemma order_of_tuple (x : ι →₀ A) : ∃ a : A, addOrderOf a = addOrderOf x := by
  rw [tuple_order]; exact lcm_realized _ _

variable {R F : Type*} [CommRing R] [AddCommGroup F] [Module R A] [Module R F] [Module.Free R F]
lemma order_tensor_free (x : TensorProduct R A F) : ∃ a : A, addOrderOf a = addOrderOf x := by
  classical
  let e := TensorProduct.equivFinsuppOfBasisRight (M := A) (Module.Free.chooseBasis R F)
  obtain ⟨a, ha⟩ := order_of_tuple (e x)
  exact ⟨a, ha.trans (e.toAddEquiv.addOrderOf_eq x)⟩

lemma order_free_tensor (x : TensorProduct R F A) : ∃ a : A, addOrderOf a = addOrderOf x := by
  let e := TensorProduct.comm R F A
  obtain ⟨a, ha⟩ := order_tensor_free (e x)
  exact ⟨a, ha.trans (e.toAddEquiv.addOrderOf_eq x)⟩

end ModuleCat.TorOrders
