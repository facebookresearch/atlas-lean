/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.Data.ZMod.Basic
import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroMapMono
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Disk monicity over nil and nonnil kernels

Reduction from `ℤ/16` to `ℤ/2` kills the nonzero square-zero point `8`, and its kernel
also contains `2`, which is nilpotent but not square-zero. Reduction from `ℤ/6` to `ℤ/2`
is not monic, while its disk map is monic: the source has only the zero square-zero
coordinate. A unital diagonal gives a positive example with nonzero disk points.
-/

noncomputable section

open CategoryTheory Limits firstOrderInfinitesimals CartesianMonoidalCategory
open scoped RingObj AddMonObj

namespace SquareZeroMapMonoTest

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev D (X : Type) [Ring X] := firstOrderInfinitesimals X

private def internal {X Y : Type} [Ring X] [Ring Y] (f : X →+* Y) :
    RingObjCat.mk X ⟶ RingObjCat.mk Y where
  hom := TypeCat.ofHom f
  isRingHom :=
    { zero_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_zero)
      one_hom := ConcreteCategory.hom_ext _ _ (fun _ ↦ f.map_one)
      add_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_add p.1 p.2)
      mul_hom := ConcreteCategory.hom_ext _ _ (fun p ↦ f.map_mul p.1 p.2) }

private def varying {X : Type} [Ring X] (a : X) (ha : a * a = 0) : Bool ⟶ D X :=
  lift (TypeCat.ofHom fun t ↦ if t then a else 0) (by
    apply ConcreteCategory.hom_ext
    intro t
    change (if t then a else 0) * (if t then a else 0) = 0
    cases t <;> simp [ha])

private abbrev zeroAt (X : Type) [Ring X] : Bool ⟶ D X := toUnit Bool ≫ zero X

private theorem eval_pow {X T : Type} [Ring X] (d : T ⟶ X) (n : ℕ) (t : T) :
    (d ^ n) t = (d t) ^ n := by
  induction n with
  | zero => simp only [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change (d ^ n) t * d t = (d t) ^ n * d t
    rw [ih]

section NilKernel

private abbrev r16 := ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2)
private abbrev red16 := internal r16

private theorem kernel16 (T : Type) (d : T ⟶ ZMod 16) (h : d ≫ red16.hom = 0) :
    IsNilpotent d := by
  refine ⟨4, ?_⟩
  apply ConcreteCategory.hom_ext
  intro t
  have hker : r16 (d t) = 0 := congrArg (fun f : T ⟶ ZMod 2 ↦ f t) h
  have hpow : ∀ a : ZMod 16, r16 a = 0 → a ^ 4 = 0 := by decide
  exact (eval_pow d 4 t).trans (hpow _ hker)

/-- The actual ring map kills a point that can be detected by its powers, but not directly
as a square-zero point. -/
example : red16.hom (2 : ZMod 16) = 0 ∧ (2 : ZMod 16) ^ 2 ≠ 0 ∧ (2 : ZMod 16) ^ 4 = 0 := by
  decide

/-- The same reduction fails carrier cancellation: the point with value `2` at `true`
and `0` at `false` has the same composite as the zero carrier point. -/
example : ¬ Mono red16.hom := by
  let two : Bool ⟶ ZMod 16 := TypeCat.ofHom fun t ↦ if t then 2 else 0
  let z : Bool ⟶ ZMod 16 := 0
  have same : two ≫ red16.hom = z ≫ red16.hom := by
    apply ConcreteCategory.hom_ext
    intro t
    change r16 (if t then 2 else 0) = r16 0
    cases t <;> decide
  have distinct : two ≠ z := by
    intro h
    have hv := congrArg (fun p : Bool ⟶ ZMod 16 ↦ p true) h
    change (2 : ZMod 16) = 0 at hv
    exact (by decide : (2 : ZMod 16) ≠ 0) hv
  intro h
  exact distinct ((cancel_mono red16.hom).mp same)

private abbrev eight := varying (8 : ZMod 16) (by decide)

/-- The native disk map of the nil-kernel reduction directly collides with its zero point. -/
example : ¬ Mono (map red16.hom) := by
  intro h
  have himage : eight ≫ map red16.hom = zeroAt (ZMod 16) ≫ map red16.hom := by
    apply firstOrderInfinitesimals.hom_ext
    simp only [Category.assoc, map_ι, eight, varying, lift_ι_assoc, zeroAt, zero_ι_assoc]
    apply ConcreteCategory.hom_ext
    intro t
    cases t <;> rfl
  have he := (cancel_mono (map red16.hom)).mp himage
  have hval := congrArg (fun p : Bool ⟶ D (ZMod 16) ↦ (p ≫ ι (ZMod 16)) true) he
  rw [toUnit_zero_ι] at hval
  simp only [eight, varying, lift_ι, TypeCat.ofHom_apply, ite_true] at hval
  exact (by decide : (8 : ZMod 16) ≠ 0) hval

/-- The comparison applies at all stages of the displayed reduction. -/
example : Mono (map red16.hom) ↔ Mono red16.hom := mono_map_iff_of_nil_kernel red16 kernel16

end NilKernel

section NonnilKernel

private abbrev red6 := internal (ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2))
private abbrev reduce3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)
private abbrev four : PUnit ⟶ ZMod 6 := TypeCat.ofHom fun _ ↦ 4

private theorem four_kernel : four ≫ red6.hom = 0 := by
  apply ConcreteCategory.hom_ext
  intro t
  change ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2) (4 : ZMod 6) = 0
  decide

/-- At a genuine stage, the kernel contains a nonnilpotent point: its coordinate becomes
`1` under the additional reduction to `ℤ/3`. -/
example : four ≫ red6.hom = 0 ∧ ¬ IsNilpotent four := by
  refine ⟨four_kernel, ?_⟩
  rintro ⟨n, hn⟩
  have hpow : (4 : ZMod 6) ^ n = 0 := (eval_pow four n PUnit.unit).symm.trans
    (congrArg (fun f : PUnit ⟶ ZMod 6 ↦ f PUnit.unit) hn)
  have h := congrArg (fun a : ZMod 6 ↦ reduce3 a) hpow
  rw [map_pow, (show reduce3 4 = 1 by decide), one_pow, map_zero] at h
  exact one_ne_zero h

/-- Without the nil hypothesis the native disk map can be monic while the carrier map
fails cancellation. Both assertions are checked without using the comparison theorem. -/
example : Mono (map red6.hom) ∧ ¬ Mono red6.hom := by
  constructor
  · constructor
    intro T x y _
    apply firstOrderInfinitesimals.hom_ext
    apply ConcreteCategory.hom_ext
    intro t
    have hred : ∀ a : ZMod 6, a * a = 0 → a = 0 := by decide
    have hx := congrArg (fun f : T ⟶ ZMod 6 ↦ f t) (comp_ι_mul_comp_ι _ x)
    have hy := congrArg (fun f : T ⟶ ZMod 6 ↦ f t) (comp_ι_mul_comp_ι _ y)
    exact (hred _ hx).trans (hred _ hy).symm
  · intro h
    have he : four ≫ red6.hom = (0 : PUnit ⟶ ZMod 6) ≫ red6.hom :=
      four_kernel.trans (AddMonObj.zero_comp red6.hom).symm
    have hval := congrArg (fun f : PUnit ⟶ ZMod 6 ↦ f PUnit.unit)
      ((cancel_mono red6.hom).mp he)
    exact (by decide : (4 : ZMod 6) ≠ 0) hval

end NonnilKernel

section Diagonal

private abbrev r4 := RingHom.id (ZMod 4)
private abbrev diagonal := internal (r4.prod r4)

/-- The unital diagonal is monic on both original carriers and the native disks. -/
example : Mono diagonal.hom ∧ Mono (map diagonal.hom) := by
  have hc : Mono diagonal.hom := by
    constructor
    intro T x y h
    apply ConcreteCategory.hom_ext
    intro t
    exact congrArg (fun f : T ⟶ (ZMod 4 × ZMod 4) ↦ (f t).1) h
  refine ⟨hc, ?_⟩
  constructor
  intro T x y h
  apply firstOrderInfinitesimals.hom_ext
  apply (cancel_mono diagonal.hom).mp
  simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι (ZMod 4 × ZMod 4)) h

/-- The actual diagonal disk map retains the nonzero infinitesimal in both coordinates. -/
example : ((varying (2 : ZMod 4) (by decide) ≫ map diagonal.hom) ≫ ι (ZMod 4 × ZMod 4))
    true = (2, 2) := by
  simp only [Category.assoc, map_ι, varying, lift_ι_assoc]
  rfl

end Diagonal

end SquareZeroMapMonoTest
