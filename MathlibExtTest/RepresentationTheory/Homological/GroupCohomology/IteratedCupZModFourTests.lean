/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCorestrictionIteratedCup
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
meta import Mathlib.Tactic.NormNum

/-!
# Ordered iterated cups over a ring with zero divisors

The order-two group has a trivial ZMod 4 coefficient action. Its character with value two
represents a proved nonzero H¹ class. The weight-one iterated cup uses the canonical
coefficient transport, and an internal zero entry annihilates the weight-two/three iterates.
The adjacent-cup cancellation and coefficient naturality laws are used on these actual
classes. No nonzero H³ outcome is assumed.
-/

open CategoryTheory CategoryTheory.MonoidalCategory groupCohomology
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

namespace IteratedCupZModFourTests

private abbrev R := ZMod 4
private abbrev G := Multiplicative (ZMod 2)
private abbrev A : Rep R G := Rep.trivial R G R
private def s : G := Multiplicative.ofAdd (1 : ZMod 2)
private lemma s_ne_one : s ≠ 1 := by decide
private def raw (g : G) : R := if g = 1 then 0 else 2
private lemma raw_cocycle : ∀ g h : G, raw (g * h) = raw h + raw g := by decide

private def z : cocycles₁ A :=
  ⟨raw, (mem_cocycles₁_iff (A := A) raw).mpr (by
    intro g h
    change raw (g * h) = raw h + raw g
    exact raw_cocycle g h)⟩
private abbrev x : groupCohomology A 1 := H1π A z
private abbrev double : A ⟶ A := Rep.ofHom ⟨(2 : R) • LinearMap.id, fun _ => rfl⟩

private lemma z_value : z s = (2 : R) := by
  change raw s = 2
  simp only [raw, if_neg s_ne_one]

private lemma x_value : (H1IsoOfIsTrivial A).hom x (Additive.ofMul s) = (2 : R) :=
  (H1IsoOfIsTrivial_H1π_apply_apply (A := A) z (Additive.ofMul s)).trans z_value

example : (2 : R) ≠ 0 ∧ (2 : R) * 2 = 0 := by decide
example : z s = (2 : R) := z_value
example : (H1IsoOfIsTrivial A).hom x (Additive.ofMul s) = (2 : R) := x_value

example : x ≠ 0 := by
  intro h
  have he := congrArg (fun y : groupCohomology A 1 =>
    (H1IsoOfIsTrivial A).hom y (Additive.ofMul s)) h
  rw [x_value, map_zero] at he
  exact (by decide : (2 : R) ≠ 0) he

example : iteratedCupClassSucc A 0 (fun _ : Fin 1 => x) =
    (map (MonoidHom.id G) (TensorPower.tensorPowObjOneIso A).inv 1).hom x :=
  iteratedCupClassSucc_zero A (fun _ => x)

example : iteratedCupClassSucc A 1 ![x, 0] = 0 := by
  exact (iteratedCupMultilinearSucc A 1).map_coord_zero (1 : Fin 2) rfl

example : iteratedCupClassSucc A 2 ![x, 0, x] = 0 := by
  apply iteratedCupClassSucc_eq_zero_of_adjacent_cup A 2 ![x, 0, x] 0 (by decide)
  simp

example : (map (MonoidHom.id G) (TensorPower.tensorPowMap double 1) 1).hom
      (iteratedCupClassSucc A 0 (fun _ : Fin 1 => x)) =
    iteratedCupClassSucc A 0 (fun _ : Fin 1 => (map (MonoidHom.id G) double 1).hom x) :=
  iteratedCupClassSucc_naturality double 0 (fun _ => x)

end IteratedCupZModFourTests
