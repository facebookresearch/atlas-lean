/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteCyclic
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Two-sided Yoneda coefficient composition in a nonzero cyclic Ext group

The existing finite-cyclic calculation supplies the Ext¹ classes. Native
degree-zero Yoneda maps act on both sides: double/class-one/double is nonzero
class four, double/class-one/triple is zero, and five/class-one/five is class one.
The underlying degree pattern is 0,1,0; no nonzero product in Ext² is asserted.
The original native injective-resolution cocycle formula is retained.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian

namespace MathlibExtTest.FiniteCyclicTwoSidedYoneda

abbrev C := AddCommGrpCat.{0}
abbrev G : C := AddCommGrpCat.of (ZMod 6)

variable [HasExt.{0} C]

abbrev E := Ext.{0} G G 1
abbrev cyclicCoordinate := AddCommGrpCat.extOneZModEquivQuotient.{0} 6 (by decide) G
abbrev ε (x : ZMod 6) : E := cyclicCoordinate.symm (QuotientAddGroup.mk x)

/-- The native coefficient endomorphism, with the same pointwise scalar action. -/
abbrev scale (n : ℕ) : G ⟶ G := n • (𝟙 G)

theorem scale_apply (n : ℕ) (x : ZMod 6) : scale n x = n • x := rfl

theorem ε_zero : ε 0 = 0 := by
  change cyclicCoordinate.symm 0 = 0
  exact map_zero cyclicCoordinate.symm

theorem ε_nsmul (n : ℕ) (x : ZMod 6) : ε (n • x) = n • ε x := by
  let q := QuotientAddGroup.mk' (nsmulAddMonoidHom (α := ZMod 6) 6).range
  change cyclicCoordinate.symm (q (n • x)) = n • cyclicCoordinate.symm (q x)
  rw [map_nsmul, map_nsmul]

theorem ε_ne_zero (x : ZMod 6) (hx : x ≠ 0) : ε x ≠ 0 := by
  intro h
  have hq : (QuotientAddGroup.mk x :
      ZMod 6 ⧸ (nsmulAddMonoidHom (α := ZMod 6) 6).range) = 0 := by
    apply cyclicCoordinate.symm.injective
    simpa only [ε, map_zero] using h
  have hm : x ∈ (nsmulAddMonoidHom (α := ZMod 6) 6).range :=
    (QuotientAddGroup.eq_zero_iff x).1 hq
  rcases hm with ⟨y, hy⟩
  apply hx
  rw [← hy]
  simp only [nsmul_eq_mul, show (6 : ZMod 6) = 0 from by decide, zero_mul]

/-- Native degree-zero additivity supplies the scalar map in Ext⁰. -/
theorem mk₀_scale (n : ℕ) : Ext.mk₀ (scale n) = n • Ext.mk₀ (𝟙 G) := by
  change Ext.addEquiv₀.symm (n • (𝟙 G)) = n • Ext.addEquiv₀.symm (𝟙 G)
  exact map_nsmul _ _ _

theorem precompose_scale (n : ℕ) (x : ZMod 6) :
    (Ext.mk₀ (scale n)).comp (ε x) (zero_add 1) = ε (n • x) := by
  calc
    _ = ((ε x).postcomp G (zero_add 1)) (n • Ext.mk₀ (𝟙 G)) := by
      change (Ext.mk₀ (scale n)).comp (ε x) (zero_add 1) =
        (n • Ext.mk₀ (𝟙 G)).comp (ε x) (zero_add 1)
      rw [mk₀_scale]
    _ = n • (((ε x).postcomp G (zero_add 1)) (Ext.mk₀ (𝟙 G))) := map_nsmul _ _ _
    _ = n • ε x := by
      change n • ((Ext.mk₀ (𝟙 G)).comp (ε x) (zero_add 1)) = _
      rw [Ext.mk₀_id_comp]
    _ = ε (n • x) := (ε_nsmul n x).symm

theorem postcompose_scale (n : ℕ) (x : ZMod 6) :
    (ε x).comp (Ext.mk₀ (scale n)) (add_zero 1) = ε (n • x) := by
  simpa only [scale_apply] using
    AddCommGrpCat.extOneZModEquivQuotient_naturality 6 (by decide) (scale n) x

theorem precompose_eq_postcompose (n : ℕ) (x : ZMod 6) :
    (Ext.mk₀ (scale n)).comp (ε x) (zero_add 1) =
      (ε x).comp (Ext.mk₀ (scale n)) (add_zero 1) := by
  rw [precompose_scale, postcompose_scale]

abbrev twoSided (a b : ℕ) (x : ZMod 6) : E :=
  ((Ext.mk₀ (scale a)).comp (ε x) (zero_add 1)).comp (Ext.mk₀ (scale b)) (add_zero 1)

theorem twoSided_native_associativity (a b : ℕ) (x : ZMod 6) :
    twoSided a b x = (Ext.mk₀ (scale a)).comp
      ((ε x).comp (Ext.mk₀ (scale b)) (add_zero 1)) (zero_add 1) :=
  Ext.comp_assoc_of_third_deg_zero _ _ _ (zero_add 1)

theorem twoSided_value (a b : ℕ) (x : ZMod 6) :
    twoSided a b x = ε (b • (a • x)) := by
  rw [twoSided, precompose_scale, postcompose_scale]

theorem twoSided_coefficient (a b : ℕ) (x : ZMod 6) (c : G ⟶ G) :
    (twoSided a b x).comp (Ext.mk₀ c) (add_zero 1) = ε (c (b • (a • x))) := by
  rw [twoSided_value]
  exact AddCommGrpCat.extOneZModEquivQuotient_naturality 6 (by decide) c _

theorem double_double_one : twoSided 2 2 1 = ε 4 := by
  rw [twoSided_value, show (2 : ℕ) • ((2 : ℕ) • (1 : ZMod 6)) = 4 from by decide]

theorem double_double_one_ne_zero : twoSided 2 2 1 ≠ 0 := by
  rw [double_double_one]
  exact ε_ne_zero 4 (by decide)

theorem double_triple_one : twoSided 2 3 1 = 0 := by
  rw [twoSided_value, show (3 : ℕ) • ((2 : ℕ) • (1 : ZMod 6)) = 0 from by decide, ε_zero]

theorem five_five_one : twoSided 5 5 1 = ε 1 := by
  rw [twoSided_value, show (5 : ℕ) • ((5 : ℕ) • (1 : ZMod 6)) = 1 from by decide]

theorem five_five_one_ne_zero : twoSided 5 5 1 ≠ 0 := by
  rw [five_five_one]
  exact ε_ne_zero 1 (by decide)

/-- The same two-sided Yoneda operation keeps the actual original resolution cocycle. -/
theorem twoSided_native_cocycle (J : InjectiveResolution G) (a b : ℕ)
    (f : G ⟶ J.cocomplex.X 1) (hf : f ≫ J.cocomplex.d 1 2 = 0)
    (r : InjectiveResolution.Hom J J (scale b)) :
    ((Ext.mk₀ (scale a)).comp (J.extMk f 2 rfl hf) (zero_add 1)).comp
        (Ext.mk₀ (scale b)) (add_zero 1) =
      J.extMk ((scale a ≫ f) ≫ r.hom.f 1) 2 rfl (by
        calc
          _ = (scale a ≫ f) ≫ (r.hom.f 1 ≫ J.cocomplex.d 1 2) :=
            Category.assoc _ _ _
          _ = (scale a ≫ f) ≫ (J.cocomplex.d 1 2 ≫ r.hom.f 2) :=
            congrArg (fun z => (scale a ≫ f) ≫ z) (r.hom.comm 1 2).symm
          _ = ((scale a ≫ f) ≫ J.cocomplex.d 1 2) ≫ r.hom.f 2 :=
            (Category.assoc _ _ _).symm
          _ = (scale a ≫ (f ≫ J.cocomplex.d 1 2)) ≫ r.hom.f 2 :=
            congrArg (fun z => z ≫ r.hom.f 2) (Category.assoc _ _ _)
          _ = 0 := by rw [hf, comp_zero, zero_comp]) := by
  rw [J.mk₀_comp_extMk _ _ _ _ (scale a), J.extMk_comp_mk₀ _ _ _ _ r]

end MathlibExtTest.FiniteCyclicTwoSidedYoneda

end
