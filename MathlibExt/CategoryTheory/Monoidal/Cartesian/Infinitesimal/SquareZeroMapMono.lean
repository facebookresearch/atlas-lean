/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring

/-!
# Monicity of ring morphisms detected by square-zero disks

If every kernel element of the map on each generalized-point ring is nilpotent, then the
induced map of square-zero disks is monic exactly when the original carrier map is monic.
Monicity on disks rules out nonzero square-zero points in the kernel; successively lowering
the exponent of a nilpotent kernel element then rules out all nonzero kernel points.
-/

public noncomputable section

open CategoryTheory Limits Opposite CartesianMonoidalCategory
open scoped RingObj AddMonObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R S : RingObjCat C}
  [HasEqualizer (𝟙 R.X * 𝟙 R.X) (0 : R.X ⟶ R.X)]
  [HasEqualizer (𝟙 S.X * 𝟙 S.X) (0 : S.X ⟶ S.X)]

/-- With a nil kernel on every generalized-point ring, the native disk map of a ring morphism
is a monomorphism if and only if the original carrier map is a monomorphism. Nilpotence is
required element by element, without a uniform exponent or commutativity. -/
theorem mono_map_iff_of_nil_kernel (f : R ⟶ S)
    (hnil : ∀ (T : C) (d : T ⟶ R.X), d ≫ f.hom = 0 → IsNilpotent d) :
    Mono (map f.hom) ↔ Mono f.hom := by
  constructor
  · intro hmono
    refine ⟨fun {T} x y hxy ↦ ?_⟩
    let F : (T ⟶ R.X) →+* (T ⟶ S.X) := ((yonedaRing.map f).app (op T)).hom
    have cancelZero (d : T ⟶ R.X) (hd : F d = 0) (hsq : d * d = 0) : d = 0 := by
      let z : T ⟶ firstOrderInfinitesimals R.X := toUnit T ≫ zero R.X
      have h : lift d hsq ≫ map f.hom = z ≫ map f.hom := by
        apply hom_ext
        calc
          (lift d hsq ≫ map f.hom) ≫ ι S.X = (lift d hsq ≫ ι R.X) ≫ f.hom := by
            simp only [Category.assoc, map_ι]
          _ = 0 := (congrArg (· ≫ f.hom) (lift_ι d hsq)).trans hd
          _ = (z ≫ map f.hom) ≫ ι S.X := by
            simp only [z, Category.assoc, zero_map, zero_ι, AddMonObj.comp_zero]
      have h' := congrArg (· ≫ ι R.X) ((cancel_mono (map f.hom)).mp h)
      exact (lift_ι d hsq).symm.trans (h'.trans (toUnit_zero_ι R.X T))
    have dk : F (x - y) = 0 := (map_sub F x y).trans (sub_eq_zero.mpr hxy)
    let d := x - y
    have descent (n : ℕ) : d ^ (n + 1) = 0 → d = 0 := by
      induction n with
      | zero =>
        intro h
        simpa only [Nat.zero_add, pow_one] using h
      | succ n ih =>
        intro hn
        apply ih
        apply cancelZero
        · rw [map_pow, show F d = 0 from dk, zero_pow (Nat.succ_ne_zero n)]
        · rw [← pow_add, show n + 1 + (n + 1) = (n + 1 + 1) + n by omega,
            pow_add, hn, zero_mul]
    obtain ⟨n, h⟩ := hnil T d dk
    exact sub_eq_zero.mp (descent n (by rw [pow_succ, h, zero_mul]))
  · intro hmono
    refine ⟨fun x y hxy ↦ hom_ext ?_⟩
    apply (cancel_mono f.hom).mp
    simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι S.X) hxy

end CategoryTheory.firstOrderInfinitesimals
