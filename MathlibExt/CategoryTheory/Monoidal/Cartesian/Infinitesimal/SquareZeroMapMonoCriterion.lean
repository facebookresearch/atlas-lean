/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Nilpotent.Defs
public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroProductNaturality
import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
import Mathlib.Data.Nat.Find

/-!
# The nilpotent-kernel criterion for monicity on square-zero disks

The induced map on square-zero disks is monic precisely when each generalized-point ring
map has no nonzero nilpotent in its kernel. A nonzero nilpotent supplies a nonzero
square-zero power. Conversely, for square-zero elements with equal images, sandwiching
their difference by each element gives square-zero kernel elements. Their vanishing forces
the difference to cube to zero, including in a noncommutative ring.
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

/-- The native square-zero disk map of a ring morphism is monic if and only if the kernel
on each ring of generalized points contains no nonzero nilpotent. Neither commutativity
of the ring objects nor monicity of the carrier map is required. -/
theorem mono_map_iff_no_nonzero_nilpotent_kernel (f : R ⟶ S) :
    Mono (map f.hom) ↔ ∀ (T : C) (d : T ⟶ R.X), d ≫ f.hom = 0 → IsNilpotent d → d = 0 := by
  constructor
  · intro hm T d hd hnil
    classical
    by_contra hne
    let n := Nat.find hnil
    have hn : d ^ n = 0 := Nat.find_spec hnil
    have hn₂ : 2 ≤ n := by
      by_contra! hlt
      have h : n = 0 ∨ n = 1 := by omega
      rcases h with h | h
      · have ho : (1 : T ⟶ R.X) = 0 := by simpa only [h, pow_zero] using hn
        exact hne ((mul_one d).symm.trans ((congrArg (d * ·) ho).trans (mul_zero d)))
      · exact hne (by simpa only [h, pow_one] using hn)
    let e := d ^ (n - 1)
    have he₂ : e * e = 0 := by
      dsimp only [e]
      rw [← pow_add, show (n - 1) + (n - 1) = n + (n - 2) by omega, pow_add, hn, zero_mul]
    let F : (T ⟶ R.X) →+* (T ⟶ S.X) := ((yonedaRing.map f).app (op T)).hom
    have hef : F e = 0 := by
      dsimp only [e]
      rw [map_pow, show F d = 0 from hd, zero_pow (by omega)]
    let z : T ⟶ firstOrderInfinitesimals R.X := toUnit T ≫ zero R.X
    have hemap : lift e he₂ ≫ map f.hom = z ≫ map f.hom := by
      apply hom_ext
      calc
        (lift e he₂ ≫ map f.hom) ≫ ι S.X = (lift e he₂ ≫ ι R.X) ≫ f.hom := by
          simp only [Category.assoc, map_ι]
        _ = 0 := (congrArg (· ≫ f.hom) (lift_ι e he₂)).trans hef
        _ = (z ≫ map f.hom) ≫ ι S.X := by
          simp only [z, Category.assoc, zero_map, zero_ι, AddMonObj.comp_zero]
    have hecoord := congrArg (· ≫ ι R.X) ((cancel_mono (map f.hom)).mp hemap)
    exact Nat.find_min hnil (show n - 1 < n by omega)
      ((lift_ι e he₂).symm.trans (hecoord.trans (toUnit_zero_ι R.X T)))
  · intro h
    refine ⟨fun {T} x y hxy ↦ hom_ext ?_⟩
    let a := x ≫ ι R.X
    let b := y ≫ ι R.X
    let d := a - b
    let F : (T ⟶ R.X) →+* (T ⟶ S.X) := ((yonedaRing.map f).app (op T)).hom
    have ha : a * a = 0 := comp_ι_mul_comp_ι _ x
    have hb : b * b = 0 := comp_ι_mul_comp_ι _ y
    have hEq : F a = F b := by
      change (x ≫ ι R.X) ≫ f.hom = (y ≫ ι R.X) ≫ f.hom
      simpa only [Category.assoc, map_ι] using congrArg (· ≫ ι S.X) hxy
    have hd : F d = 0 := (map_sub F a b).trans (sub_eq_zero.mpr hEq)
    have sandwich (t : T ⟶ R.X) (ht : t * t = 0) : t * d * t = 0 := by
      apply h T
      · change F (t * d * t) = 0
        simp only [map_mul, hd, mul_zero, zero_mul]
      · refine ⟨2, ?_⟩
        rw [pow_two, show (t * d * t) * (t * d * t) = (t * d) * ((t * t) * (d * t)) by
          simp only [mul_assoc], ht, zero_mul, mul_zero]
    have hneg : -(a * b * a) = 0 := by
      have ht := sandwich a ha
      dsimp only [d] at ht
      rwa [mul_sub, sub_mul, ha, zero_mul, zero_sub] at ht
    have hpos : b * a * b = 0 := by
      have ht := sandwich b hb
      dsimp only [d] at ht
      rwa [mul_sub, sub_mul, hb, zero_mul, sub_zero] at ht
    have hd₂ : d * d = -(a * b) - b * a := by
      dsimp only [d]
      rw [sub_mul, mul_sub, mul_sub, ha, hb, zero_sub, sub_zero]
    have habb : a * b * b = 0 := by rw [mul_assoc, hb, mul_zero]
    have hbaa : b * a * a = 0 := by rw [mul_assoc, ha, mul_zero]
    have hd₃ : d ^ 3 = 0 := by
      change d ^ (2 + 1) = 0
      rw [pow_succ, pow_two, hd₂]
      simp only [d, mul_sub, sub_mul, neg_mul, habb, hbaa, hneg, hpos, neg_zero, sub_zero]
    exact sub_eq_zero.mp (h T d hd ⟨3, hd₃⟩)

end CategoryTheory.firstOrderInfinitesimals
