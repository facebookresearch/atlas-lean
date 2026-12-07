/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.ZMod.Aut
import MathlibExt.GroupTheory.FiniteCyclicSemidirect

/-! A nonfaithful action of a cyclic group of order six on a cyclic group of order seven. -/

namespace FiniteCyclicSemidirectTest

private abbrev Kernel := Multiplicative (ZMod 7)
private abbrev Acting := Multiplicative (ZMod 6)

private def scaleTwo : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)

private def intoAut : (ZMod 7)ˣ ≃* MulAut Kernel :=
  (ZMod.AddAutEquivUnits 7).symm.toMultiplicative.trans (MulAutMultiplicative (ZMod 7)).symm

private def powers : ℤ →+ Additive (ZMod 7)ˣ where
  toFun z := Additive.ofMul (scaleTwo ^ z)
  map_zero' := by simp
  map_add' a b := by change Additive.ofMul (scaleTwo ^ (a + b)) = _; rw [zpow_add]; rfl

private theorem scaleTwo_cube : scaleTwo ^ 3 = 1 := by
  apply Units.ext
  change (2 : ZMod 7) ^ 3 = 1
  decide

private def liftInput : { f : ℤ →+ Additive (ZMod 7)ˣ // f (6 : ℤ) = 0 } :=
  ⟨powers, by
    change Additive.ofMul (scaleTwo ^ (6 : ℤ)) = 0
    rw [show (6 : ℤ) = (3 : ℕ) * 2 by decide, zpow_mul, zpow_natCast, scaleTwo_cube, one_zpow]
    rfl⟩

private def action : Acting →* MulAut Kernel :=
  intoAut.toMonoidHom.comp (ZMod.lift 6 liftInput).toMultiplicativeLeft

private theorem action_intCast (n : ℤ) :
    action (Multiplicative.ofAdd (n : ZMod 6)) = intoAut (scaleTwo ^ n) := by
  change intoAut ((ZMod.lift 6 liftInput (n : ZMod 6)).toMul) = _
  rw [ZMod.lift_coe]
  rfl

private instance : Finite Acting := inferInstanceAs (Finite (Fin 6))

private instance : IsCyclic Acting := by
  refine ⟨Multiplicative.ofAdd (1 : ZMod 6), fun q ↦ ?_⟩
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective q.toAdd
  refine ⟨n, Multiplicative.toAdd.injective ?_⟩
  simpa [zsmul_one] using hn

private def inversion : MulAut Acting where
  toFun q := q⁻¹
  invFun q := q⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' a b := by rw [mul_inv_rev, mul_comm]

private def reversed : Acting →* MulAut Kernel := action.comp inversion.toMonoidHom

private theorem action_generator : action (Multiplicative.ofAdd (1 : ZMod 6)) = intoAut scaleTwo := by
  simpa only [Int.cast_one, zpow_one] using action_intCast 1

private theorem ranges_equal : action.range = reversed.range := by
  ext x
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨inversion.symm q, congrArg action (inversion.apply_symm_apply q)⟩
  · rintro ⟨q, rfl⟩
    exact ⟨inversion q, rfl⟩

/-- The order-three image means reversing its generator uses residue two modulo three, which
is not coprime to six. Reversal on the source uses the lifted residue five. -/
example : Nonempty ((Kernel ⋊[action] Acting) ≃* (Kernel ⋊[reversed] Acting)) := by
  apply SemidirectProduct.nonempty_mulEquiv_of_conjugate_range
  refine ⟨MulEquiv.refl _, ?_⟩
  rw [show (MulAut.congr (MulEquiv.refl Kernel)).toMonoidHom = MonoidHom.id _ from
    MonoidHom.ext fun f ↦ by ext x; rfl, Subgroup.map_id]
  exact ranges_equal

example : action (Multiplicative.ofAdd (1 : ZMod 6)) ≠ 1 := by
  rw [action_generator, ← map_one intoAut]
  intro h
  have h' := congrArg (fun u : (ZMod 7)ˣ ↦ (u : ZMod 7)) (intoAut.injective h)
  exact (by decide : (2 : ZMod 7) ≠ 1) h'

example : action (Multiplicative.ofAdd (3 : ZMod 6)) = 1 := by
  calc
    action (Multiplicative.ofAdd (3 : ZMod 6)) = intoAut (scaleTwo ^ (3 : ℤ)) := action_intCast 3
    _ = 1 := by
      change intoAut (scaleTwo ^ ((3 : ℕ) : ℤ)) = 1
      rw [zpow_natCast, scaleTwo_cube, map_one]

end FiniteCyclicSemidirectTest
