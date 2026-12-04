/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZero
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.ZMod.Defs

/-!
Consumer tests for the object of first-order infinitesimals. The abstract sections use an
arbitrary (for the action, commutative) ring object with only the one equalizer. The concrete
section computes in `Type` over `ZMod 4`, whose square-zero elements are `0` and `2`: the
classifier accepts `2` and rejects `1`, the points `0_D` and `2` of `D` are different, the action
of `ZMod 4` on `D` sends `2` to `3 * 2 = 2` and to `2 * 2 = 0`, and the subtype equalizer of
`Type` is identified with `D` over `ZMod 4`. No Kock–Lawvere axiom is assumed.

The ring objects of `Type` defined here are reused by the other consumer tests of this folder.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit)
open scoped AddMonObj RingObj CommRingObj

universe v u

noncomputable section

namespace SquareZeroTest

section Abstract

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [RingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

open firstOrderInfinitesimals

example : ι R * ι R = 0 := ι_mul_ι R

example {T : C} (x : T ⟶ firstOrderInfinitesimals R) : (x ≫ ι R) * (x ≫ ι R) = 0 :=
  comp_ι_mul_comp_ι R x

/-- The classifier at an arbitrary parameter object, in both directions. -/
example {T : C} (x : T ⟶ firstOrderInfinitesimals R) :
    (homEquiv R T).symm (homEquiv R T x) = x :=
  (homEquiv R T).symm_apply_apply x

example {T : C} (d : T ⟶ R) (hd : d * d = 0) : (homEquiv R T (lift d hd)).1 = d := by
  simp

example {T : C} (d : {d : T ⟶ R // d * d = 0}) : (homEquiv R T).symm d = lift d.1 d.2 :=
  rfl

example {T T' : C} (q : T' ⟶ T) (x : T ⟶ firstOrderInfinitesimals R) :
    (homEquiv R T' (q ≫ x)).1 = q ≫ (homEquiv R T x).1 :=
  homEquiv_comp R q x

/-- Restricting a classified element along a parameter map classifies the restriction. -/
example {T T' : C} (q : T' ⟶ T) (d : T ⟶ R) (hd : d * d = 0) :
    (q ≫ lift d hd) ≫ ι R = q ≫ d := by
  rw [comp_lift, lift_ι]

/-- Every coordinate of a generalized element of `D` factors uniquely through `D`. -/
example {T : C} (x : T ⟶ firstOrderInfinitesimals R) :
    ∃! y : T ⟶ firstOrderInfinitesimals R, y ≫ ι R = x ≫ ι R :=
  (existsUnique_lift_iff _).2 (comp_ι_mul_comp_ι R x)

example {T : C} (x y : T ⟶ firstOrderInfinitesimals R) (h : x ≫ ι R = y ≫ ι R) : x = y :=
  hom_ext h

example : zero R ≫ ι R = 0 := zero_ι R

example (T : C) : (toUnit T ≫ zero R) ≫ ι R = 0 := toUnit_zero_ι R T

/-- A supplied equalizer of the same pair is identified with `D` over `R`, in both directions. -/
example {c : Fork (𝟙 R * 𝟙 R) (0 : R ⟶ R)} (hc : IsLimit c) :
    (isoOfIsLimit hc).hom ≫ ι R = c.ι ∧ (isoOfIsLimit hc).inv ≫ c.ι = ι R :=
  ⟨isoOfIsLimit_hom_ι hc, isoOfIsLimit_inv_ι hc⟩

end Abstract

section Action

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

open firstOrderInfinitesimals

example : ModObj.smul (M := R) (X := firstOrderInfinitesimals R) ≫ ι R =
    fst R _ * (snd R _ ≫ ι R) :=
  smul_ι R

example {T : C} (r : T ⟶ R) (x : T ⟶ firstOrderInfinitesimals R) :
    (r • x) ≫ ι R = r * (x ≫ ι R) :=
  smul_comp_ι r x

/-- The action is associative and unital at every parameter object. -/
example {T : C} (r s : T ⟶ R) (x : T ⟶ firstOrderInfinitesimals R) :
    (r * s) • x = r • s • x ∧ (1 : T ⟶ R) • x = x :=
  ⟨mul_smul r s x, one_smul _ x⟩

/-- The action of `0` sends every infinitesimal to `0_D`. -/
example {T : C} (x : T ⟶ firstOrderInfinitesimals R) :
    (0 : T ⟶ R) • x = toUnit T ≫ zero R :=
  hom_ext (by rw [smul_comp_ι, zero_mul, toUnit_zero_ι])

end Action

section Types

/-- A ring `S` as a ring object of `Type u`: its operations as morphisms. -/
@[instance_reducible]
def typeRingObj (S : Type u) [Ring S] : RingObj (C := Type u) S where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2

/-- A commutative ring `S` as a commutative ring object of `Type u`. -/
@[instance_reducible]
def typeCommRingObj (S : Type u) [CommRing S] : CommRingObj (C := Type u) S :=
  { typeRingObj S with mul_comm := by ext p; exact _root_.mul_comm p.2 p.1 }

attribute [local instance] typeCommRingObj

open firstOrderInfinitesimals

/-- Generalized elements of `ZMod 4` multiply pointwise. -/
theorem mul_apply {X : Type} (f g : X ⟶ ZMod 4) (x : X) : (f * g) x = f x * g x :=
  rfl

/-- The global element `2` of `ZMod 4`. -/
def two : 𝟙_ Type ⟶ ZMod 4 := ↾fun _ ↦ 2

theorem two_mul_two : two * two = 0 := by
  ext x
  change (2 : ZMod 4) * 2 = 0
  decide

/-- `2` is a first-order infinitesimal of `ZMod 4`, and its factorization through `D` is
unique. -/
example : ∃! x : 𝟙_ Type ⟶ firstOrderInfinitesimals (ZMod 4), x ≫ ι _ = two :=
  (existsUnique_lift_iff two).2 two_mul_two

/-- `1` is not a first-order infinitesimal of `ZMod 4`: it does not factor through `D`. -/
example : ¬ ∃ x : 𝟙_ Type ⟶ firstOrderInfinitesimals (ZMod 4), x ≫ ι _ = 1 := by
  rintro ⟨x, hx⟩
  have h := congrArg (fun f : 𝟙_ Type ⟶ ZMod 4 ↦ f PUnit.unit) (comp_ι_mul_comp_ι _ x)
  rw [hx] at h
  exact absurd h (by decide)

/-- The point `2` of `D`. -/
def twoD : 𝟙_ Type ⟶ firstOrderInfinitesimals (ZMod 4) := lift two two_mul_two

/-- `D` has a point other than `0_D`: the object of first-order infinitesimals of `ZMod 4` is not
the point `{0}`. -/
example : twoD ≠ zero (ZMod 4) := by
  intro h
  have h' := congrArg (· ≫ ι (ZMod 4)) h
  rw [twoD, lift_ι, zero_ι] at h'
  have h'' := congrArg (fun f : 𝟙_ Type ⟶ ZMod 4 ↦ f PUnit.unit) h'
  change (2 : ZMod 4) = 0 at h''
  exact absurd h'' (by decide)

/-- The action of `ZMod 4` on `D` multiplies coordinates: `3 • 2 = 2` and `2 • 2 = 0_D`. -/
example : (↾fun _ ↦ (3 : ZMod 4) : 𝟙_ Type ⟶ ZMod 4) • twoD = twoD := by
  apply hom_ext
  rw [smul_comp_ι, twoD, lift_ι]
  ext x
  change (3 : ZMod 4) * 2 = 2
  decide

example : two • twoD = zero (ZMod 4) := by
  apply hom_ext
  rw [smul_comp_ι, twoD, lift_ι, zero_ι, two_mul_two]

theorem two_mem_equalizer :
    (𝟙 (ZMod 4) * 𝟙 (ZMod 4)) (2 : ZMod 4) = (0 : ZMod 4 ⟶ ZMod 4) 2 :=
  (by decide : (2 : ZMod 4) * 2 = 0)

/-- The subtype equalizer `{x // x * x = 0}` of the pair defining `D` for `ZMod 4` in `Type`. -/
abbrev subtypeEqualizer : LimitCone (parallelPair (𝟙 (ZMod 4) * 𝟙 (ZMod 4)) 0) :=
  Types.equalizerLimit

/-- The identification of the subtype equalizer with `D` preserves coordinates: its element `2`
goes to the point `2` of `D`. -/
example : (↾fun _ ↦ ⟨2, two_mem_equalizer⟩ : 𝟙_ Type ⟶ subtypeEqualizer.cone.pt) ≫
    (isoOfIsLimit subtypeEqualizer.isLimit).hom = twoD := by
  apply hom_ext
  rw [Category.assoc, isoOfIsLimit_hom_ι, twoD, lift_ι]
  rfl

end Types

end SquareZeroTest
