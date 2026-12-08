/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all
  MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroMapMonoCriterion
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Order.Field.Rat
meta import Mathlib.Tactic.NormNum

/-! A projection forgetting rational quaternions has a noncommutative kernel on points,
but it does not identify points on the native square-zero disks. -/

noncomputable section

open CategoryTheory firstOrderInfinitesimals
open scoped RingObj Quaternion

namespace SquareZeroMapDivisionFactorTests

open SquareZeroMapMonoCriterionTest (M projection)
attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev H := ℍ[ℚ]
private abbrev A := M × H
private abbrev p := projection H

private def iPoint : Bool ⟶ A := TypeCat.ofHom fun t ↦ (0, if t then ⟨0, 1, 0, 0⟩ else 0)
private def jPoint : Bool ⟶ A := TypeCat.ofHom fun t ↦ (0, if t then ⟨0, 0, 1, 0⟩ else 0)

private theorem readIJ : ((iPoint * jPoint) true).2.imK = 1 := by
  change ((⟨0, 1, 0, 0⟩ : H) * (⟨0, 0, 1, 0⟩ : H)).imK = 1
  norm_num [Quaternion.imK_mul]

private theorem readJI : ((jPoint * iPoint) true).2.imK = -1 := by
  change ((⟨0, 0, 1, 0⟩ : H) * (⟨0, 1, 0, 0⟩ : H)).imK = -1
  norm_num [Quaternion.imK_mul]

/-- The two kernel arrows are in the actual point ring; their products in the two orders
have distinct quaternion coefficients at the same stage. -/
example : iPoint ≫ p.hom = 0 ∧ jPoint ≫ p.hom = 0 ∧ iPoint * jPoint ≠ jPoint * iPoint := by
  refine ⟨ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl),
    ConcreteCategory.hom_ext _ _ (fun _ ↦ rfl), ?_⟩
  intro h
  have h' := congrArg (fun f : Bool ⟶ A ↦ (f true).2.imK) h
  exact (by norm_num : (1 : ℚ) ≠ -1) (readIJ.symm.trans (h'.trans readJI))

private def forgottenAt {T : Type} (t : T) : (T ⟶ A) →+* H where
  toFun f := (f t).2
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private theorem no_nilpotent {T : Type} (d : T ⟶ A) (hd : d ≫ p.hom = 0)
    (hn : IsNilpotent d) : d = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  have hl := ConcreteCategory.congr_hom hd t
  change (d t).1 = (0 : M) at hl
  have hr : (d t).2 = 0 := isNilpotent_iff_eq_zero.mp (hn.map (forgottenAt t))
  exact Prod.ext hl hr

/-- The criterion gives monicity of the original disk map even though the original carrier
projection identifies the nonzero quaternion kernel point with zero. -/
example : Mono (map p.hom) ∧ ¬ Mono p.hom := by
  refine ⟨(mono_map_iff_no_nonzero_nilpotent_kernel p).mpr (fun _ ↦ no_nilpotent), ?_⟩
  intro hp
  let z : Bool ⟶ A := 0
  have h : iPoint ≫ p.hom = z ≫ p.hom := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  have h' := congrArg (fun f : Bool ⟶ A ↦ (f true).2.imI) ((cancel_mono p.hom).mp h)
  exact (by norm_num : (1 : ℚ) ≠ 0) h'

end SquareZeroMapDivisionFactorTests
