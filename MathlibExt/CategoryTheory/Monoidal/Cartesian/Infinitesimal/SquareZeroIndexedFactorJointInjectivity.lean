/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroIndexedProductFactorMorphism
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Joint injectivity of selected indexed disk maps

The selected maps out of each source disk must jointly separate its points. In the
absence of selected occurrences this requires the source disk to be a subsingleton.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped AddMonObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe v i j

local notation "HasDisk[" X "]" => HasEqualizer (𝟙 X * 𝟙 X) (0 : X ⟶ X)
local notation "D[" X "]" => firstOrderInfinitesimals X

private theorem diskPoints_ext {K : Type i} {P : Type v} {A : K → Type v}
    [RingObj P] [∀ k, RingObj (A k)] [HasDisk[P]] [∀ k, HasDisk[A k]]
    (p : ∀ k, P ⟶ A k) [∀ k, IsRingHom (p k)] (hp : IsLimit (Fan.mk P p))
    {x y : D[P]} (h : ∀ k, map (p k) x = map (p k) y) : x = y := by
  apply (mono_iff_injective (ι P)).mp inferInstance
  have e : (↾fun _ : PUnit.{v + 1} ↦ ι P x) = (↾fun _ ↦ ι P y) := by
    apply Fan.IsLimit.hom_ext hp
    intro k
    apply ConcreteCategory.hom_ext
    intro t
    exact (ConcreteCategory.congr_hom (map_ι (p k)) x).symm.trans
      ((congrArg (ι (A k)) (h k)).trans (ConcreteCategory.congr_hom (map_ι (p k)) y))
  exact ConcreteCategory.congr_hom e PUnit.unit

private theorem diskPoints_assemble {K : Type i} {P : Type v} {A : K → Type v}
    [RingObj P] [∀ k, RingObj (A k)] [HasDisk[P]] [∀ k, HasDisk[A k]]
    (p : ∀ k, P ⟶ A k) [∀ k, IsRingHom (p k)] (hp : IsLimit (Fan.mk P p))
    (x : ∀ k, D[A k]) : ∃ y : D[P], ∀ k, map (p k) y = x k := by
  let point (k : K) : PUnit.{v + 1} ⟶ D[A k] := ↾fun _ ↦ x k
  let coor (k : K) := point k ≫ ι (A k)
  let r : PUnit.{v + 1} ⟶ P := hp.lift (Fan.mk _ coor)
  have hr (k : K) : r ≫ p k = coor k := Fan.IsLimit.fac hp coor k
  have hrsq : r * r = 0 := by
    apply Fan.IsLimit.hom_ext hp
    intro k
    change (r * r) ≫ p k = (0 : PUnit.{v + 1} ⟶ P) ≫ p k
    rw [MonObj.mul_comp, hr, AddMonObj.zero_comp]
    exact comp_ι_mul_comp_ι _ (point k)
  refine ⟨lift r hrsq PUnit.unit, fun k ↦ ?_⟩
  apply (mono_iff_injective (ι (A k))).mp inferInstance
  exact (ConcreteCategory.congr_hom (map_ι (p k)) _).trans
    (ConcreteCategory.congr_hom ((congrArg (· ≫ p k) (lift_ι r hrsq)).trans (hr k)) PUnit.unit)

variable {I : Type i} {J : Type j} {P Q : Type v} {R : I → Type v} {S : J → Type v}
  (sel : J → I) (p : ∀ i, P ⟶ R i) (q : ∀ j, Q ⟶ S j) (f : ∀ j, R (sel j) ⟶ S j)
  (hp : IsLimit (Fan.mk P p)) (hq : IsLimit (Fan.mk Q q))
  [RingObj P] [RingObj Q] [∀ i, RingObj (R i)] [∀ j, RingObj (S j)]
  [∀ i, IsRingHom (p i)] [∀ j, IsRingHom (q j)] [∀ j, IsRingHom (f j)]
  [HasDisk[P]] [HasDisk[Q]] [∀ i, HasDisk[R i]] [∀ j, HasDisk[S j]]

include hp in
/-- The actual selected disk map is injective exactly when the factor disk maps indexed by
 each fiber jointly separate points of its source disk. For an omitted label this condition
 says that any two points of the omitted disk are equal. -/
theorem injective_indexedDiskFactorMorphism_iff :
    Function.Injective (indexedDiskFactorMorphism sel p q f hq : D[P] → D[Q]) ↔
      ∀ i (x y : D[R i]), (∀ j (e : sel j = i),
        map (f j) (cast (congrArg (fun k ↦ D[R k]) e.symm) x) =
          map (f j) (cast (congrArg (fun k ↦ D[R k]) e.symm) y)) → x = y := by
  classical
  let actual := indexedDiskFactorMorphism sel p q f hq
  have proj (z : D[P]) (j : J) : map (q j) (actual z) = map (f j) (map (p (sel j)) z) := by
    apply (mono_iff_injective (ι (S j))).mp inferInstance
    have h : actual ≫ ι Q ≫ q j = ι P ≫ p (sel j) ≫ f j :=
      indexedDiskReindex_ι_proj (id : J → J) (fun k ↦ p (sel k) ≫ f k) q hq j
    exact (ConcreteCategory.congr_hom (map_ι (q j)) _).trans
      ((ConcreteCategory.congr_hom h z).trans
        ((ConcreteCategory.congr_hom (map_ι (f j)) _).trans
          (congrArg (f j) (ConcreteCategory.congr_hom (map_ι (p (sel j))) z))).symm)
  constructor
  · intro inj i x y he
    let z (k : I) := zero (R k) PUnit.unit
    obtain ⟨a, ha⟩ := diskPoints_assemble p hp (Function.update z i x)
    obtain ⟨b, hb⟩ := diskPoints_assemble p hp (Function.update z i y)
    have eq : actual a = actual b := by
      apply diskPoints_ext q hq
      intro j
      rw [proj, proj, ha, hb]
      by_cases e : sel j = i
      · have hu (k : I) (h : k = i) (t : D[R i]) :
            Function.update z i t k = cast (congrArg (fun a ↦ D[R a]) h.symm) t := by
          subst k
          exact Function.update_self _ _ _
        rw [hu _ e x, hu _ e y]
        exact he j e
      · rw [Function.update_of_ne e, Function.update_of_ne e]
    have ab : a = b := inj eq
    exact (Function.update_self i x z).symm.trans ((ha i).symm.trans
      ((congrArg (map (p i)) ab).trans ((hb i).trans (Function.update_self i y z))))
  · intro joint x y eq
    apply diskPoints_ext p hp
    intro i
    apply joint i
    intro j e
    cases e
    exact (proj x j).symm.trans ((congrArg (map (q j)) eq).trans (proj y j))

end CategoryTheory.firstOrderInfinitesimals
