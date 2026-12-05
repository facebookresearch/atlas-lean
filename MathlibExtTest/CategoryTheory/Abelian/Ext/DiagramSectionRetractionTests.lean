/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Abelian.Ext.DiagramSectionRetraction
import MathlibExt.CategoryTheory.Abelian.Ext.ArrowVertexBoundaryShift
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.Algebra.Group.Nat.Hom
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Linear.FunctorCategory

meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.Linarith

/-!
# Nonzero loop classes killed by section restriction

The rational loop operator `(x,y) ↦ (x+t*y,y)` gives an actual extension
of trivial loop diagrams. For nonzero `t`, equivariant splitting would force
`t=0`. Restriction to the index section gives the ordinary split vector-space
row, so the nonzero class is killed by the section reader and cannot come
from the inflation map. A genuine doubling square changes the class.

The nonzero rational class is then used as the base of the signed vertex
product. Its diagram Ext² coordinate is negative and differs from the
positive class, so the sign is visible in this client.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian
open CategoryTheory.ArrowVertex

namespace DiagramSectionRetractionTests

abbrev Base := ModuleCat.{0} ℚ
abbrev Loop := SingleObj (Multiplicative ℕ)
abbrev Index := Fin 2 × Loop
abbrev VertexDiagrams := Diagrams Base
abbrev LoopDiagrams := Index ⥤ Base
abbrev Q : Base := ModuleCat.of ℚ ℚ
abbrev V : Base := ModuleCat.of ℚ (ℚ × ℚ)
abbrev projection : Index ⥤ Fin 2 := CategoryTheory.Prod.fst _ _
abbrev inflation : VertexDiagrams ⥤ LoopDiagrams :=
  (Functor.whiskeringLeft Index (Fin 2) Base).obj projection

abbrev section : Fin 2 ⥤ Index :=
  CategoryTheory.Prod.sectL (Fin 2) (SingleObj.star (Multiplicative ℕ))

def sectionProjectionIso : section ⋙ projection ≅ 𝟭 (Fin 2) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; simp)

abbrev restrictSection : LoopDiagrams ⥤ VertexDiagrams :=
  (Functor.whiskeringLeft (Fin 2) Index Base).obj section
abbrev A₀ : VertexDiagrams := (diagonal Base).obj Q
abbrev A : LoopDiagrams := inflation.obj A₀

private instance : HasExt.{1} VertexDiagrams := HasExt.standard _
private instance : HasExt.{1} LoopDiagrams := HasExt.standard _
private instance : HasExt.{1} (Diagrams LoopDiagrams) := HasExt.standard _

def includeLinear : ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun x := (x, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def projectLinear : (ℚ × ℚ) →ₗ[ℚ] ℚ where
  toFun x := x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sectionLinear : ℚ →ₗ[ℚ] ℚ × ℚ where
  toFun x := (0, x)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

abbrev inclusion : Q ⟶ V := ModuleCat.ofHom includeLinear
abbrev quotient : V ⟶ Q := ModuleCat.ofHom projectLinear
abbrev vectorSection : Q ⟶ V := ModuleCat.ofHom sectionLinear

def shearLinear (t : ℚ) : (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ where
  toFun x := (x.1 + t * x.2, x.2)
  map_add' x y := by ext <;> simp [mul_add] <;> ring
  map_smul' a x := by ext <;> simp [smul_eq_mul] <;> ring

def shear (t : ℚ) : End V := End.of (ModuleCat.ofHom (shearLinear t))

private theorem square_pow {X Y : Base} (a : End X) (b : End Y) (f : X ⟶ Y)
    (h : a.asHom ≫ f = f ≫ b.asHom) (n : ℕ) :
    (a ^ n).asHom ≫ f = f ≫ (b ^ n).asHom := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom]
      rw [Category.assoc, ih, ← Category.assoc, h, Category.assoc]

private theorem inclusion_square (t : ℚ) :
    (1 : End Q).asHom ≫ inclusion = inclusion ≫ (shear t).asHom := by
  apply ModuleCat.hom_ext
  ext x
  simp [includeLinear, shear, shearLinear]

private theorem quotient_square (t : ℚ) :
    (shear t).asHom ≫ quotient = quotient ≫ (1 : End Q).asHom := by
  apply ModuleCat.hom_ext
  ext x
  rfl

private theorem inclusion_power (t : ℚ) (n : ℕ) :
    inclusion ≫ (shear t ^ n).asHom = inclusion := by
  simpa using (square_pow (1 : End Q) (shear t) inclusion (inclusion_square t) n).symm

private theorem quotient_power (t : ℚ) (n : ℕ) :
    (shear t ^ n).asHom ≫ quotient = quotient := by
  simpa using square_pow (shear t) (1 : End Q) quotient (quotient_square t) n

def middle (t : ℚ) : LoopDiagrams :=
  CategoryTheory.Prod.snd (Fin 2) Loop ⋙ SingleObj.functor (powersHom (End V) (shear t))

def loopInclusion (t : ℚ) : A ⟶ middle t where
  app _ := inclusion
  naturality {i j} f := by
    change (𝟙 Q) ≫ inclusion = inclusion ≫ (shear t ^ f.2.toAdd).asHom
    simp only [Category.id_comp, inclusion_power]

def loopQuotient (t : ℚ) : middle t ⟶ A where
  app _ := quotient
  naturality {i j} f := by
    change (shear t ^ f.2.toAdd).asHom ≫ quotient = quotient ≫ (𝟙 Q)
    simp only [quotient_power, Category.comp_id]

def vectorRow : ShortComplex Base := ShortComplex.mk inclusion quotient (by
  apply ModuleCat.hom_ext
  ext x
  rfl)

private instance : Mono inclusion := (ModuleCat.mono_iff_injective _).mpr (by
  intro x y h
  exact congrArg Prod.fst h)

private instance : Epi quotient := (ModuleCat.epi_iff_surjective _).mpr (by
  intro x
  exact ⟨(0, x), rfl⟩)

theorem vectorRow_shortExact : vectorRow.ShortExact where
  mono_f := inferInstance
  epi_g := inferInstance
  exact := by
    apply (vectorRow.exact_iff_of_hasForget).mpr
    intro x hx
    change x.2 = 0 at hx
    refine ⟨x.1, ?_⟩
    exact Prod.ext rfl hx.symm

def loopRow (t : ℚ) : ShortComplex LoopDiagrams :=
  ShortComplex.mk (loopInclusion t) (loopQuotient t) (by
    ext i
    exact vectorRow.zero)

theorem loopRow_shortExact (t : ℚ) : (loopRow t).ShortExact := by
  have hk : IsLimit (KernelFork.ofι (loopInclusion t) (loopRow t).zero) := by
    apply evaluationJointlyReflectsLimits
    intro i
    apply (KernelFork.isLimitMapConeEquiv ..).2
    change IsLimit (KernelFork.ofι inclusion vectorRow.zero)
    exact vectorRow_shortExact.exact.fIsKernel
  refine { exact := (loopRow t).exact_of_f_is_kernel hk
           mono_f := mono_of_isLimit_fork hk
           epi_g := ?_ }
  haveI : ∀ i : Index, Epi ((loopQuotient t).app i) := by
    intro i
    change Epi quotient
    infer_instance
  exact NatTrans.epi_of_epi_app _

def firstPoint : Index := (0, SingleObj.star (Multiplicative ℕ))
def generatorLoop : firstPoint ⟶ firstPoint :=
  CategoryTheory.Prod.mkHom (𝟙 (0 : Fin 2)) (Multiplicative.ofAdd 1)

theorem shear_raw (t : ℚ) : (shear t).asHom (0, 1) = (t, 1) := by
  simp [shear, shearLinear]

theorem no_loop_section (t : ℚ) (ht : t ≠ 0) (s : A ⟶ middle t) :
    s ≫ loopQuotient t ≠ 𝟙 A := by
  intro hs
  have hunit := congrArg (fun f : Q ⟶ Q => f (1 : ℚ)) (NatTrans.congr_app hs firstPoint)
  change ((s.app firstPoint) (1 : ℚ)).2 = 1 at hunit
  have hn := s.naturality generatorLoop
  simp only [A, A₀, inflation, diagonal, Functor.comp_map, Functor.const_obj_map,
    middle, SingleObj.functor_map, powersHom_apply, generatorLoop,
    CategoryTheory.Prod.snd_map, pow_one, Category.id_comp] at hn
  have hv := congrArg (fun f : Q ⟶ V => f (1 : ℚ)) hn
  have hx := congrArg Prod.fst hv
  change ((s.app firstPoint) (1 : ℚ)).1 =
    ((s.app firstPoint) (1 : ℚ)).1 + t * ((s.app firstPoint) (1 : ℚ)).2 at hx
  rw [hunit, mul_one] at hx
  exact ht (by linarith)

def loopClass (t : ℚ) : Ext.{1} A A 1 := (loopRow_shortExact t).extClass

theorem loopClass_ne_zero (t : ℚ) (ht : t ≠ 0) : loopClass t ≠ 0 := by
  intro hz
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ (loopRow_shortExact t)
    (X := A) (Ext.mk₀ (𝟙 A)) (n₁ := 1) rfl
    ((Ext.mk₀_id_comp (loopRow_shortExact t).extClass).trans hz)
  let s := Ext.addEquiv₀ x
  have hsClass : Ext.mk₀ s = x := Ext.mk₀_addEquiv₀_apply x
  apply no_loop_section t ht s
  apply (Ext.mk₀_bijective A A).injective
  calc
    Ext.mk₀ (s ≫ loopQuotient t) =
        (Ext.mk₀ s).comp (Ext.mk₀ (loopQuotient t)) (zero_add 0) :=
      (Ext.mk₀_comp_mk₀ s (loopQuotient t)).symm
    _ = Ext.mk₀ (𝟙 A) := by rw [hsClass]; exact hx

def sectionRestricted (t : ℚ) : restrictSection.obj A ⟶ restrictSection.obj (middle t) where
  app _ := vectorSection
  naturality {i j} f := by
    change (𝟙 Q) ≫ vectorSection = vectorSection ≫ (shear t ^ 0).asHom
    simp

theorem restricted_section_quotient (t : ℚ) :
    sectionRestricted t ≫ restrictSection.map (loopQuotient t) = 𝟙 _ := by
  ext i
  apply ModuleCat.hom_ext
  ext x
  rfl

theorem restrictedClass_eq_zero (t : ℚ) : (loopClass t).mapExactFunctor restrictSection = 0 := by
  rw [loopClass, Ext.mapExactFunctor_extClass]
  let S := (loopRow t).map restrictSection
  have hS := (loopRow_shortExact t).map_of_exact restrictSection
  have h := hS.comp_extClass
  calc
    hS.extClass = (Ext.mk₀ (𝟙 S.X₃)).comp hS.extClass (zero_add 1) :=
      (Ext.mk₀_id_comp _).symm
    _ = ((Ext.mk₀ (sectionRestricted t)).comp (Ext.mk₀ S.g) (zero_add 0)).comp
        hS.extClass (zero_add 1) := by
      rw [Ext.mk₀_comp_mk₀, restricted_section_quotient]
    _ = 0 := by rw [Ext.comp_assoc_of_second_deg_zero, h, Ext.comp_zero]

abbrev reader := DiagramSectionExt.extRetraction Base projection section sectionProjectionIso A₀ A₀ 1

theorem reader_loopClass_eq_zero (t : ℚ) : reader (loopClass t) = 0 := by
  rw [DiagramSectionExt.extRetraction_apply, restrictedClass_eq_zero,
    Ext.comp_zero, Ext.zero_comp]

theorem loopClass_not_in_image (t : ℚ) (ht : t ≠ 0) (z : Ext.{1} A₀ A₀ 1) :
    z.mapExactFunctor inflation ≠ loopClass t := by
  intro hz
  have hr := congrArg reader hz
  rw [DiagramSectionExt.extRetraction_map_precomp, reader_loopClass_eq_zero] at hr
  have hzero : z.mapExactFunctor inflation = 0 := by rw [hr, Ext.mapExactFunctor_zero]
  exact loopClass_ne_zero t ht (hz.symm.trans hzero)

def doubleLinear : (ℚ × ℚ) →ₗ[ℚ] ℚ × ℚ where
  toFun x := (2 * x.1, x.2)
  map_add' _ _ := by ext <;> simp [mul_add]
  map_smul' _ _ := by ext <;> simp [smul_eq_mul] <;> ring

abbrev doubleHom : V ⟶ V := ModuleCat.ofHom doubleLinear

private theorem double_square (t : ℚ) :
    (shear t).asHom ≫ doubleHom = doubleHom ≫ (shear (2 * t)).asHom := by
  apply ModuleCat.hom_ext
  ext x
  ext <;> simp [doubleLinear, shear, shearLinear] <;> ring

def doubleMap (t : ℚ) : middle t ⟶ middle (2 * t) where
  app _ := doubleHom
  naturality {i j} f := by
    change (shear t ^ f.2.toAdd).asHom ≫ doubleHom =
      doubleHom ≫ (shear (2 * t) ^ f.2.toAdd).asHom
    exact square_pow (shear t) (shear (2 * t)) doubleHom (double_square t) _

def doubleRowMap (t : ℚ) : loopRow t ⟶ loopRow (2 * t) where
  τ₁ := (2 : ℚ) • 𝟙 A
  τ₂ := doubleMap t
  τ₃ := 𝟙 A
  comm₁₂ := by
    ext i
    apply ModuleCat.hom_ext
    ext x
    simp [includeLinear, doubleMap, doubleLinear]
  comm₂₃ := by
    ext i
    apply ModuleCat.hom_ext
    ext x
    rfl

theorem loopClass_double (t : ℚ) :
    (loopClass t).comp (Ext.mk₀ ((2 : ℚ) • 𝟙 A)) (add_zero 1) = loopClass (2 * t) := by
  have h := ShortComplex.ShortExact.extClass_naturality
    (loopRow_shortExact t) (loopRow_shortExact (2 * t)) (doubleRowMap t)
  simpa only [Ext.mk₀_id_comp] using h

theorem loopClass_two_ne_one : loopClass 2 ≠ loopClass 1 := by
  intro h
  have hs : (2 : ℚ) • loopClass 1 = loopClass 1 := by
    rw [Ext.smul_eq_comp_mk₀, loopClass_double]
    simpa using h
  have hz : ((2 : ℚ) - 1) • loopClass 1 = 0 := by
    rw [sub_smul, one_smul, hs, sub_self]
  norm_num at hz
  exact loopClass_ne_zero 1 (by norm_num) hz

theorem reader_double_product_eq_zero :
    reader ((loopClass 1).comp (Ext.mk₀ ((2 : ℚ) • 𝟙 A)) (add_zero 1)) = 0 := by
  rw [DiagramSectionExt.extRetraction_comp, reader_loopClass_eq_zero, Ext.zero_comp]

theorem double_product_ne_zero :
    (loopClass 1).comp (Ext.mk₀ ((2 : ℚ) • 𝟙 A)) (add_zero 1) ≠ 0 := by
  simpa only [loopClass_double, mul_one] using loopClass_ne_zero 2 (by norm_num)

def nestedProduct : Ext.{1} ((source LoopDiagrams).obj A) ((target LoopDiagrams).obj A) 2 :=
  vertexYonedaProduct A A 1 (loopClass 1)

theorem nestedCoordinate : degreeShiftEquiv A A 1 nestedProduct = -loopClass 1 := by
  have h := degreeShiftEquiv_vertexYonedaProduct A A 1 (loopClass 1)
  have hsign : (1 : ℤ).negOnePow = (-1 : ℤˣ) := by decide
  simpa only [nestedProduct, hsign, Units.smul_def, neg_one_smul] using h

theorem negativeClass_ne_positive : -loopClass 1 ≠ loopClass 1 := by
  intro h
  have htwo : (2 : ℚ) • loopClass 1 = 0 := by
    calc
      _ = loopClass 1 + loopClass 1 := by
        rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul]
        simp only [one_smul]
      _ = -loopClass 1 + loopClass 1 := congrArg (fun z => z + loopClass 1) h.symm
      _ = 0 := neg_add_cancel _
  have hh := congrArg (fun z : Ext.{1} A A 1 => (1 / 2 : ℚ) • z) htwo
  have hp : (1 / 2 : ℚ) * 2 = 1 := by norm_num
  have hz : loopClass 1 = 0 := by
    simpa only [smul_smul, hp, one_smul, smul_zero] using hh
  exact loopClass_ne_zero 1 (by norm_num) hz

theorem nestedProduct_ne_zero : nestedProduct ≠ 0 := by
  intro h
  have he := congrArg (degreeShiftEquiv A A 1) h
  rw [nestedCoordinate, map_zero] at he
  exact loopClass_ne_zero 1 (by norm_num) (neg_eq_zero.mp he)

example : (shear 1).asHom (0, 1) = (1, 1) ∧ loopClass 1 ≠ 0 ∧
    reader (loopClass 1) = 0 ∧ (∀ z : Ext.{1} A₀ A₀ 1, z.mapExactFunctor inflation ≠ loopClass 1) ∧
    (loopClass 1).comp (Ext.mk₀ ((2 : ℚ) • 𝟙 A)) (add_zero 1) = loopClass 2 ∧
    loopClass 2 ≠ loopClass 1 ∧
    reader ((loopClass 1).comp (Ext.mk₀ ((2 : ℚ) • 𝟙 A)) (add_zero 1)) = 0 ∧
    (loopClass 1).comp (Ext.mk₀ ((2 : ℚ) • 𝟙 A)) (add_zero 1) ≠ 0 ∧
    degreeShiftEquiv A A 1 nestedProduct = -loopClass 1 ∧
    degreeShiftEquiv A A 1 nestedProduct ≠ loopClass 1 ∧ nestedProduct ≠ 0 := by
  refine ⟨shear_raw 1, loopClass_ne_zero 1 (by norm_num), reader_loopClass_eq_zero 1,
    loopClass_not_in_image 1 (by norm_num), ?_, loopClass_two_ne_one,
    reader_double_product_eq_zero, double_product_ne_zero, nestedCoordinate,
    ?_, nestedProduct_ne_zero⟩
  · simpa using loopClass_double 1
  · rw [nestedCoordinate]
    exact negativeClass_ne_positive

end DiagramSectionRetractionTests
