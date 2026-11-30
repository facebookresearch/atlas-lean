/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.HomologyExtensionObstruction
public import MathlibExt.Algebra.Homology.ShortComplex.HomExtObstruction
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Data.ZMod.Basic
meta import Lean.Elab.Tactic.Omega

/-!
# Integer lifts and torsion obstructions

The coefficient sequence is ULift ℤ --2→ ULift ℤ → ULift (ℤ/2).
Its exactness and nonsplitting are proved directly. Place it at degree zero
in integer-indexed chain complexes and form the canonical homology
extension at 1→0→−1. The scalar ring and indices have universe zero,
while the module carriers and Ext groups have universe one.

The kernel generator is the image of the independently chosen middle
unit. Identity maps on the kernel and cokernel are obstructed. The map
from the middle term to the kernel lifts, and the left decoder extends.
Actual lifts of the right projection have integer coordinates 1,3,5,−1;
changing the lift changes its affine coordinate. The dual fiber contains
the nonzero residue map and its zero translate. The fixture is shared by
the companion unequal-universe exact-functor client.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open CategoryTheory.ShortComplex.ShortExact
open scoped ZeroObject

namespace MathlibExtTest.HomologyExtensionObstruction

/-- The category of integer modules with carriers in universe one. -/
abbrev C := ModuleCat.{1} ℤ

/-- The regular integer module, with its carrier lifted to universe one. -/
abbrev Z : C :=
  letI : Module ℤ (ULift.{1} ℤ) := (AddCommGroup.uniqueIntModule (M := ULift.{1} ℤ)).default
  ModuleCat.of ℤ (ULift.{1} ℤ)

/-- The order-two integer module, with its carrier lifted to universe one. -/
abbrev N : C :=
  letI : Module ℤ (ULift.{1} (ZMod 2)) :=
    (AddCommGroup.uniqueIntModule (M := ULift.{1} (ZMod 2))).default
  ModuleCat.of ℤ (ULift.{1} (ZMod 2))

instance z_intModule : Module ℤ Z := Z.isModule
instance n_intModule : Module ℤ N := N.isModule

abbrev shape := ComplexShape.down ℤ
abbrev oneZ : Z := ULift.up (1 : ℤ)
abbrev oneN : N := ULift.up (1 : ZMod 2)

/-- Multiplication by two on the lifted regular integer module. -/
def double : Z ⟶ Z := ModuleCat.ofHom
  { toFun z := ULift.up (z.down + z.down)
    map_add' x y := by
      apply ULift.ext
      exact add_add_add_comm x.down y.down x.down y.down
    map_smul' r z := by
      apply ULift.ext
      exact (smul_add r z.down z.down).symm }

def residueAdd : Z →+ N where
  toFun z := ULift.up (z.down : ZMod 2)
  map_zero' := rfl
  map_add' x y := by
    apply ULift.ext
    exact Int.cast_add x.down y.down

/-- The actual reduction map from lifted integers to the order-two module. -/
def residue : Z ⟶ N := ModuleCat.ofHom residueAdd.toIntLinearMap

lemma double_apply (z : Z) : double.hom z = ULift.up (z.down + z.down) := rfl
lemma residue_apply (z : Z) : residue.hom z = ULift.up (z.down : ZMod 2) := rfl

lemma double_residue : double ≫ residue = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rw [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply, LinearMap.zero_apply,
    double_apply, residue_apply]
  apply ULift.ext
  exact (Int.cast_add z.down z.down).trans (ZModModule.add_self (z.down : ZMod 2))

lemma double_mono : Mono double := by
  apply (ModuleCat.mono_iff_injective double).mpr
  intro x y h
  apply ULift.ext
  have hv : x.down + x.down = y.down + y.down :=
    (congrArg ULift.down (double_apply x)).symm.trans
      ((congrArg ULift.down h).trans (congrArg ULift.down (double_apply y)))
  omega

lemma residue_epi : Epi residue := by
  apply (ModuleCat.epi_iff_surjective residue).mpr
  intro n
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective n.down
  refine ⟨ULift.up z, ?_⟩
  exact (residue_apply (ULift.up z)).trans (ULift.ext hz)

abbrev coefficients := ShortComplex.mk double residue double_residue

/-- The literal sequence ℤ--2→ℤ→ℤ/2 is short exact at the lifted carriers. -/
theorem coefficients_exact : coefficients.ShortExact where
  exact := by
    apply (ShortComplex.moduleCat_exact_iff coefficients).mpr
    intro z hz
    have hres : residue.hom z = 0 := hz
    have hc : (z.down : ZMod 2) = 0 :=
      (congrArg ULift.down (residue_apply z)).symm.trans (congrArg ULift.down hres)
    obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.down 2).mp hc
    refine ⟨ULift.up a, ?_⟩
    change double.hom (ULift.up a) = z
    apply ULift.ext
    exact (congrArg ULift.down (double_apply (ULift.up a))).trans
      ((two_mul a).symm.trans ha.symm)
  mono_f := double_mono
  epi_g := residue_epi

abbrev single := HomologicalComplex.single C shape (0 : ℤ)
abbrev sequence := coefficients.map single

theorem sequence_exact : sequence.ShortExact := coefficients_exact.map_of_exact single
theorem h10 : shape.Rel (1 : ℤ) 0 := by decide
theorem h0n : shape.Rel (0 : ℤ) (-1) := by decide

abbrev extension := sequence_exact.homologyExtensionSequence (1 : ℤ) 0 (-1) h10 h0n
abbrev previousBoundary := sequence_exact.δ (1 : ℤ) 0 h10
abbrev nextBoundary := sequence_exact.δ (0 : ℤ) (-1) h0n

theorem extension_exact : extension.ShortExact :=
  sequence_exact.homologyExtensionSequence_shortExact (1 : ℤ) 0 (-1) h10 h0n

def middleIso : extension.X₂ ≅ Z :=
  HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) Z
def rightIso : sequence.X₃.homology 0 ≅ N :=
  HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) N
def decodeMiddle : extension.X₂ ⟶ Z := middleIso.hom
def decodeLeft : extension.X₁ ⟶ Z := extension.f ≫ decodeMiddle
def decodeRight : extension.X₃ ⟶ N := kernel.ι nextBoundary ≫ rightIso.hom

/-- The native single-complex unit, chosen before the homology-extension comparisons. -/
def oneClass : extension.X₂ := middleIso.inv.hom oneZ
def leftClass : extension.X₁ := (cokernel.π previousBoundary).hom oneClass
def rightClass : extension.X₃ := extension.g.hom oneClass
abbrev q : extension.X₂ ⟶ extension.X₁ := cokernel.π previousBoundary

lemma middle_value : decodeMiddle.hom oneClass = oneZ :=
  ModuleCat.hom_inv_apply middleIso oneZ

lemma left_characteristic :
    cokernel.π previousBoundary ≫ decodeLeft = decodeMiddle ≫ double := by
  have h := sequence_exact.homologyExtensionSequence_π_f (1 : ℤ) 0 (-1) h10 h0n
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f : sequence.X₁.homology 0 ⟶ extension.X₂ => f ≫ decodeMiddle) h).trans
      (HomologicalComplex.singleObjHomologySelfIso_hom_naturality shape (0 : ℤ) double))

lemma right_characteristic : extension.g ≫ decodeRight = decodeMiddle ≫ residue := by
  have h := sequence_exact.homologyExtensionSequence_g_ι (1 : ℤ) 0 (-1) h10 h0n
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun f : extension.X₂ ⟶ sequence.X₃.homology 0 => f ≫ rightIso.hom) h).trans
      (HomologicalComplex.singleObjHomologySelfIso_hom_naturality shape (0 : ℤ) residue))

lemma left_value : (decodeLeft.hom leftClass).down = (2 : ℤ) := by
  have h := ConcreteCategory.congr_hom left_characteristic oneClass
  have hv := (congrArg ULift.down h).trans
    (congrArg (fun z : Z => (double.hom z).down) middle_value)
  exact hv.trans (by decide : (double.hom oneZ).down = (2 : ℤ))

lemma right_value : decodeRight.hom rightClass = oneN := by
  have h := ConcreteCategory.congr_hom right_characteristic oneClass
  simp only [ConcreteCategory.comp_apply] at h
  exact h.trans ((congrArg residue.hom middle_value).trans (residue_apply oneZ))

instance decodeRight_mono : Mono decodeRight :=
  inferInstanceAs (Mono
    (((kernel.ι nextBoundary) : kernel nextBoundary ⟶ sequence.X₃.homology 0) ≫ rightIso.hom))

lemma right_two (x : extension.X₃) : x + x = 0 := by
  apply (ModuleCat.mono_iff_injective decodeRight).mp inferInstance
  have h : decodeRight.hom x + decodeRight.hom x = 0 := by
    apply ULift.ext
    exact ZModModule.add_self (decodeRight.hom x).down
  exact (decodeRight.hom.map_add x x).trans (h.trans decodeRight.hom.map_zero.symm)

/-- The homology extension has no section: its right generator has order
two and nonzero residue, while its decoded integer middle coordinate has no torsion. -/
lemma no_section : ¬ ∃ s : extension.X₃ ⟶ extension.X₂, s ≫ extension.g = 𝟙 _ := by
  rintro ⟨s, hs⟩
  let f : extension.X₃ ⟶ Z := s ≫ decodeMiddle
  have hv : f.hom rightClass + f.hom rightClass = 0 :=
    (f.hom.map_add rightClass rightClass).symm.trans
      ((congrArg f.hom (right_two rightClass)).trans f.hom.map_zero)
  have hz : (f.hom rightClass).down = 0 := by
    have hdown := congrArg ULift.down hv
    change (f.hom rightClass).down + (f.hom rightClass).down = 0 at hdown
    omega
  have hf : f.hom rightClass = decodeMiddle.hom (s.hom rightClass) :=
    congrArg (fun a : extension.X₃ →ₗ[ℤ] Z => a rightClass) (ModuleCat.hom_comp s decodeMiddle)
  have hz' : decodeMiddle.hom (s.hom rightClass) = 0 := hf.symm.trans (ULift.ext hz)
  have hc := ConcreteCategory.congr_hom right_characteristic (s.hom rightClass)
  simp only [ConcreteCategory.comp_apply] at hc
  have hzero : decodeRight.hom (extension.g.hom (s.hom rightClass)) = 0 :=
    hc.trans ((congrArg residue.hom hz').trans residue.hom.map_zero)
  have hr := ConcreteCategory.congr_hom hs rightClass
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hr
  have he : oneN = 0 := right_value.symm.trans
    ((congrArg decodeRight.hom hr).symm.trans hzero)
  exact one_ne_zero (congrArg ULift.down he)

abbrev extensionClass : Ext.{1} extension.X₃ extension.X₁ 1 :=
  homologyExtensionClass sequence_exact (1 : ℤ) 0 (-1) h10 h0n

lemma extensionClass_ne_zero : extensionClass ≠ 0 := by
  intro h
  exact no_section ((extClass_eq_zero_iff_exists_section extension_exact).1 h)

lemma rightClass_ne_zero : rightClass ≠ 0 := by
  intro h
  have hz : oneN = 0 := right_value.symm.trans
    ((congrArg decodeRight.hom h).trans decodeRight.hom.map_zero)
  exact one_ne_zero (congrArg ULift.down hz)

lemma evaluate_lift (l₀ : extension.X₂ ⟶ extension.X₂) (a : extension.X₂ ⟶ extension.X₁) :
    decodeMiddle.hom ((liftEquiv extension_exact l₀ a).val.hom oneClass) =
      decodeLeft.hom (a.hom oneClass) + decodeMiddle.hom (l₀.hom oneClass) := by
  have h := congrArg
    (fun f : extension.X₂ ⟶ extension.X₂ => decodeMiddle.hom (f.hom oneClass))
    (liftEquiv_val extension_exact l₀ a)
  simpa only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply, map_add, decodeLeft] using h

lemma evaluate_q : decodeLeft.hom (q.hom oneClass) = ULift.up (2 : ℤ) :=
  ULift.ext left_value

abbrev liftOne := liftEquiv extension_exact (𝟙 extension.X₂) q
abbrev liftTwo := liftEquiv extension_exact (𝟙 extension.X₂) (q + q)
abbrev liftNegative := liftEquiv extension_exact (𝟙 extension.X₂) (-q)
abbrev residueLift : extension.X₂ ⟶ N := extension.g ≫ decodeRight

-- The class and both identity obstructions are genuinely nonzero.
example : extensionClass ≠ 0 := extensionClass_ne_zero

example : (Ext.mk₀ (𝟙 extension.X₃)).comp extensionClass (zero_add 1) ≠ 0 := by
  rw [Ext.mk₀_id_comp]
  exact extensionClass_ne_zero

example : extensionClass.comp (Ext.mk₀ (𝟙 extension.X₁)) (add_zero 1) ≠ 0 := by
  rw [Ext.comp_mk₀_id]
  exact extensionClass_ne_zero

-- The criterion is applied to the literal original homology maps.
example : ¬ ∃ l : extension.X₃ ⟶ sequence.X₂.homology 0,
    l ≫ HomologicalComplex.homologyMap sequence.g 0 = kernel.ι nextBoundary := by
  intro h
  obtain ⟨l, hl⟩ := h
  apply no_section
  refine ⟨l, ?_⟩
  apply (homologyExtension_lift_eq_iff sequence_exact (1 : ℤ) 0 (-1) h10 h0n
    l (𝟙 extension.X₃)).2
  simpa only [Category.id_comp] using hl

example : (Ext.mk₀ extension.g).comp extensionClass (zero_add 1) = 0 :=
  (exists_lift_iff_extClass_comp_eq_zero extension_exact extension.g).1
    ⟨𝟙 extension.X₂, Category.id_comp _⟩

example : extensionClass.comp (Ext.mk₀ decodeLeft) (add_zero 1) = 0 :=
  (exists_extension_iff_extClass_comp_eq_zero extension_exact decodeLeft).1
    ⟨decodeMiddle, rfl⟩

example : rightClass ≠ 0 ∧ decodeRight.hom rightClass = oneN :=
  ⟨rightClass_ne_zero, right_value⟩

-- These coordinates distinguish the actual different lifts of the same map.
example : (decodeMiddle.hom (liftOne.val.hom oneClass)).down = (3 : ℤ) := by
  rw [evaluate_lift, evaluate_q]
  change (2 : ℤ) + (decodeMiddle.hom oneClass).down = 3
  rw [middle_value]

example : (decodeMiddle.hom (liftTwo.val.hom oneClass)).down = (5 : ℤ) := by
  rw [evaluate_lift, ModuleCat.hom_add, LinearMap.add_apply, map_add, evaluate_q]
  change (2 : ℤ) + 2 + (decodeMiddle.hom oneClass).down = 5
  rw [middle_value]

example : (decodeMiddle.hom (liftNegative.val.hom oneClass)).down = (-1 : ℤ) := by
  rw [evaluate_lift, ModuleCat.hom_neg, LinearMap.neg_apply, map_neg, evaluate_q]
  change -(2 : ℤ) + (decodeMiddle.hom oneClass).down = -1
  rw [middle_value]

example : liftOne.val ≠ 𝟙 extension.X₂ := by
  intro h
  have hv := congrArg (fun f : extension.X₂ ⟶ extension.X₂ =>
    (decodeMiddle.hom (f.hom oneClass)).down) h
  have hthree : (decodeMiddle.hom (liftOne.val.hom oneClass)).down = (3 : ℤ) := by
    rw [evaluate_lift, evaluate_q]
    change (2 : ℤ) + (decodeMiddle.hom oneClass).down = 3
    rw [middle_value]
  have hone : (decodeMiddle.hom ((𝟙 extension.X₂).hom oneClass)).down = (1 : ℤ) := by
    simpa only [ModuleCat.hom_id, LinearMap.id_apply] using congrArg ULift.down middle_value
  exact (by decide : (3 : ℤ) ≠ 1) (hthree.symm.trans (hv.trans hone))

example : liftOne.val ≫ extension.g = extension.g := by
  exact liftOne.property.trans (Category.id_comp _)

example :
    (decodeLeft.hom (((liftEquiv extension_exact (𝟙 extension.X₂)).symm liftTwo).hom
      oneClass)).down = (4 : ℤ) := by
  simp only [Equiv.symm_apply_apply, ModuleCat.hom_add, LinearMap.add_apply, map_add, evaluate_q]

example :
    (liftEquiv extension_exact (𝟙 extension.X₂)).symm
      ⟨(liftEquiv extension_exact liftOne.val q).val,
        (liftEquiv extension_exact liftOne.val q).property.trans liftOne.property⟩ = q + q := by
  rw [liftEquiv_change_base, Equiv.symm_apply_apply]

-- The dual affine fiber contains a nonzero residue map and its zero translate.
example : residueLift.hom oneClass = oneN := right_value

example : (extensionEquiv extension_exact residueLift decodeRight).val = 0 := by
  rw [extensionEquiv_val]
  change residueLift + residueLift = 0
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_add, ModuleCat.hom_zero, LinearMap.add_apply, LinearMap.zero_apply]
  apply ULift.ext
  exact ZModModule.add_self (residueLift.hom x).down

example : residueLift ≠ 0 := by
  intro h
  have hv := congrArg (fun f : extension.X₂ ⟶ N => f.hom oneClass) h
  have hz : oneN = 0 := right_value.symm.trans
    (hv.trans (by simp only [ModuleCat.hom_zero, LinearMap.zero_apply]))
  exact one_ne_zero (congrArg ULift.down hz)


section FiniteTorsion

/-- The order-four integer module in the same lifted carrier universe. -/
abbrev Four : C :=
  letI : Module ℤ (ULift.{1} (ZMod 4)) :=
    (AddCommGroup.uniqueIntModule (M := ULift.{1} (ZMod 4))).default
  ModuleCat.of ℤ (ULift.{1} (ZMod 4))

instance four_intModule : Module ℤ Four := Four.isModule

def includeTwoBase : ZMod 2 →+ ZMod 4 where
  toFun x := if x = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

def includeTwoAdd : N →+ Four where
  toFun x := ULift.up (includeTwoBase x.down)
  map_zero' := ULift.ext includeTwoBase.map_zero
  map_add' x y := ULift.ext (includeTwoBase.map_add x.down y.down)

def includeTwo : N ⟶ Four := ModuleCat.ofHom includeTwoAdd.toIntLinearMap
def reduceFourBase : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (show 2 ∣ 4 from by decide) (ZMod 2)

def reduceFourAdd : Four →+ N where
  toFun x := ULift.up (reduceFourBase x.down)
  map_zero' := ULift.ext reduceFourBase.map_zero
  map_add' x y := ULift.ext (reduceFourBase.map_add x.down y.down)

def reduceFour : Four ⟶ N := ModuleCat.ofHom reduceFourAdd.toIntLinearMap

lemma includeTwo_reduceFour : includeTwo ≫ reduceFour = 0 := by
  have h : ∀ x : ZMod 2, reduceFourBase (includeTwoBase x) = 0 := by decide
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply ULift.ext
  exact h x.down

lemma includeTwo_mono : Mono includeTwo := by
  have h : Function.Injective (includeTwoBase : ZMod 2 → ZMod 4) := by decide
  apply (ModuleCat.mono_iff_injective includeTwo).mpr
  intro x y hxy
  apply ULift.ext
  exact h (congrArg ULift.down hxy)

lemma reduceFour_epi : Epi reduceFour := by
  apply (ModuleCat.epi_iff_surjective reduceFour).mpr
  intro y
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective (show 2 ∣ 4 from by decide) y.down
  exact ⟨ULift.up x, ULift.ext hx⟩

abbrev finiteCoefficients := ShortComplex.mk includeTwo reduceFour includeTwo_reduceFour

/-- The genuine torsion sequence ℤ/2→ℤ/4→ℤ/2 is short exact over ℤ.
The left unit maps to 2 and the right map is native reduction modulo two. -/
theorem finiteCoefficients_exact : finiteCoefficients.ShortExact where
  exact := by
    have h : ∀ x : ZMod 4, reduceFourBase x = 0 →
        ∃ y : ZMod 2, includeTwoBase y = x := by decide
    apply (ShortComplex.moduleCat_exact_iff finiteCoefficients).mpr
    intro x hx
    obtain ⟨y, hy⟩ := h x.down (congrArg ULift.down hx)
    exact ⟨ULift.up y, ULift.ext hy⟩
  mono_f := includeTwo_mono
  epi_g := reduceFour_epi

lemma finite_no_section :
    ¬ ∃ s : N ⟶ Four, s ≫ reduceFour = 𝟙 N := by
  rintro ⟨s, hs⟩
  have htwo : oneN + oneN = 0 := ULift.ext (by decide : (1 : ZMod 2) + 1 = 0)
  have hsum : s.hom oneN + s.hom oneN = 0 :=
    (s.hom.map_add oneN oneN).symm.trans
      ((congrArg s.hom htwo).trans s.hom.map_zero)
  have hbase : ∀ x : ZMod 4, x + x = 0 → reduceFourBase x = 0 := by decide
  have hz : reduceFourBase (s.hom oneN).down = 0 :=
    hbase _ (congrArg ULift.down hsum)
  have h := ConcreteCategory.congr_hom hs oneN
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
  have hc := congrArg ULift.down h
  change reduceFourBase (s.hom oneN).down = (1 : ZMod 2) at hc
  exact one_ne_zero (hc.symm.trans hz)

abbrev finiteClass : Ext.{1} N N 1 := finiteCoefficients_exact.extClass

example : finiteClass ≠ 0 := by
  intro h
  exact finite_no_section ((extClass_eq_zero_iff_exists_section finiteCoefficients_exact).1 h)

example : includeTwo.hom oneN = ULift.up (2 : ZMod 4) := by rfl

example : reduceFour.hom (ULift.up (1 : ZMod 4)) = oneN := by rfl

example : (Ext.mk₀ (𝟙 N)).comp finiteClass (zero_add 1) ≠ 0 := by
  intro h
  exact finite_no_section
    ((exists_lift_iff_extClass_comp_eq_zero finiteCoefficients_exact (𝟙 N)).2 h)

example : (extensionEquiv finiteCoefficients_exact reduceFour (𝟙 N)).val = 0 := by
  rw [extensionEquiv_val, Category.comp_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_add, ModuleCat.hom_zero, LinearMap.add_apply, LinearMap.zero_apply]
  apply ULift.ext
  exact ZModModule.add_self (reduceFour.hom x).down

end FiniteTorsion


section SplitControl

private abbrev splitCoefficients : ShortComplex C :=
  ShortComplex.mk (biprod.inl : Z ⟶ Z ⊞ N) (biprod.snd : Z ⊞ N ⟶ N) biprod.inl_snd
private def coefficientSplitting : splitCoefficients.Splitting :=
  ShortComplex.Splitting.ofHasBinaryBiproduct Z N
private abbrev splitSequence := splitCoefficients.map single
private def sequenceSplitting : splitSequence.Splitting := coefficientSplitting.map single
private theorem splitSequence_exact : splitSequence.ShortExact := sequenceSplitting.shortExact
private abbrev splitExtension :=
  splitSequence_exact.homologyExtensionSequence (1 : ℤ) 0 (-1) h10 h0n

private lemma splitClass_zero :
    homologyExtensionClass splitSequence_exact (1 : ℤ) 0 (-1) h10 h0n = 0 :=
  homologyExtensionClass_eq_zero_of_splitting splitSequence_exact sequenceSplitting
    (1 : ℤ) 0 (-1) h10 h0n

private def chosenSplitting : splitExtension.Splitting :=
  homologyExtensionSplittingOfClassEqZero splitSequence_exact
    (1 : ℤ) 0 (-1) h10 h0n splitClass_zero

private def splitRawPoint : Z ⊞ N :=
  (biprod.inl : Z ⟶ Z ⊞ N).hom (ULift.up (2 : ℤ)) +
    (biprod.inr : N ⟶ Z ⊞ N).hom oneN
private def splitMiddleIso : splitExtension.X₂ ≅ Z ⊞ N :=
  HomologicalComplex.singleObjHomologySelfIso shape (0 : ℤ) (Z ⊞ N)
private def splitPoint : splitExtension.X₂ := splitMiddleIso.inv.hom splitRawPoint
private def splitDecodeZ : splitExtension.X₂ ⟶ Z := splitMiddleIso.hom ≫ biprod.fst
private def splitDecodeN : splitExtension.X₂ ⟶ N := splitMiddleIso.hom ≫ biprod.snd

private lemma split_point_Z : splitDecodeZ.hom splitPoint = ULift.up (2 : ℤ) := by
  have hp := ModuleCat.hom_inv_apply splitMiddleIso splitRawPoint
  have h₁ := ConcreteCategory.congr_hom
    (show (biprod.inl : Z ⟶ Z ⊞ N) ≫ biprod.fst = 𝟙 Z from biprod.inl_fst)
    (ULift.up (2 : ℤ) : Z)
  have h₂ := ConcreteCategory.congr_hom
    (show (biprod.inr : N ⟶ Z ⊞ N) ≫ biprod.fst = 0 from biprod.inr_fst) oneN
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h₁
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h₂
  change (biprod.fst : Z ⊞ N ⟶ Z).hom (splitMiddleIso.hom.hom
    (splitMiddleIso.inv.hom splitRawPoint)) = ULift.up (2 : ℤ)
  rw [hp, splitRawPoint, map_add, h₁, h₂, add_zero]

private lemma split_point_N : splitDecodeN.hom splitPoint = oneN := by
  have hp := ModuleCat.hom_inv_apply splitMiddleIso splitRawPoint
  have h₁ := ConcreteCategory.congr_hom
    (show (biprod.inl : Z ⟶ Z ⊞ N) ≫ biprod.snd = 0 from biprod.inl_snd)
    (ULift.up (2 : ℤ) : Z)
  have h₂ := ConcreteCategory.congr_hom
    (show (biprod.inr : N ⟶ Z ⊞ N) ≫ biprod.snd = 𝟙 N from biprod.inr_snd) oneN
  simp only [ConcreteCategory.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply] at h₁
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h₂
  change (biprod.snd : Z ⊞ N ⟶ N).hom (splitMiddleIso.hom.hom
    (splitMiddleIso.inv.hom splitRawPoint)) = oneN
  rw [hp, splitRawPoint, map_add, h₁, h₂, zero_add]

private lemma chosen_reconstruction :
    splitExtension.f.hom (chosenSplitting.r.hom splitPoint) +
      chosenSplitting.s.hom (splitExtension.g.hom splitPoint) = splitPoint := by
  have h := ConcreteCategory.congr_hom chosenSplitting.id splitPoint
  simpa only [ModuleCat.hom_add, LinearMap.add_apply, ConcreteCategory.comp_apply,
    ConcreteCategory.id_apply] using h

-- The class is earned zero from a literal source splitting, and its constructed
-- maps reconstruct a point with two independent nonzero coordinates.
example : homologyExtensionClass splitSequence_exact (1 : ℤ) 0 (-1) h10 h0n = 0 :=
  splitClass_zero

example : splitDecodeZ.hom
    (splitExtension.f.hom (chosenSplitting.r.hom splitPoint) +
      chosenSplitting.s.hom (splitExtension.g.hom splitPoint)) = ULift.up (2 : ℤ) :=
  (congrArg splitDecodeZ.hom chosen_reconstruction).trans split_point_Z

example : splitDecodeN.hom
    (splitExtension.f.hom (chosenSplitting.r.hom splitPoint) +
      chosenSplitting.s.hom (splitExtension.g.hom splitPoint)) = oneN :=
  (congrArg splitDecodeN.hom chosen_reconstruction).trans split_point_N

example : splitPoint ≠ 0 := by
  intro h
  have hz : oneN = 0 := split_point_N.symm.trans
    ((congrArg splitDecodeN.hom h).trans splitDecodeN.hom.map_zero)
  exact one_ne_zero (congrArg ULift.down hz)

end SplitControl


section HomBoundaries

example : liftBoundary extension_exact extension.X₃ (𝟙 extension.X₃) ≠ 0 := by
  rw [liftBoundary_apply, Ext.mk₀_id_comp]
  exact extensionClass_ne_zero

example : extensionBoundary extension_exact extension.X₁ (𝟙 extension.X₁) ≠ 0 := by
  intro h
  have hz : -(extensionClass : Ext.{1} extension.X₃ extension.X₁ 1) = 0 := by
    simpa only [extensionBoundary_apply, Ext.comp_mk₀_id] using h
  exact extensionClass_ne_zero ((neg_eq_zero).1 hz)

example : extension.g ∈ (liftBoundary extension_exact extension.X₂).ker := by
  rw [liftBoundary_ker]
  change ∃ l : extension.X₂ ⟶ extension.X₂, l ≫ extension.g = extension.g
  exact ⟨𝟙 extension.X₂, Category.id_comp _⟩

example : decodeLeft ∈ (extensionBoundary extension_exact Z).ker := by
  rw [extensionBoundary_ker]
  change ∃ r : extension.X₂ ⟶ Z, extension.f ≫ r = decodeLeft
  exact ⟨decodeMiddle, rfl⟩

example : (Ext.mk₀ extension.g).comp
    (liftBoundary extension_exact extension.X₃ (𝟙 extension.X₃)) (zero_add 1) = 0 := by
  have h := liftBoundary_precomp extension_exact extension.g (𝟙 extension.X₃)
  rw [Category.comp_id] at h
  exact h.symm.trans ((liftBoundary_apply extension_exact extension.X₂ extension.g).trans
    ((exists_lift_iff_extClass_comp_eq_zero extension_exact extension.g).1
      ⟨𝟙 extension.X₂, Category.id_comp _⟩))

example : (extensionBoundary extension_exact extension.X₁ (𝟙 extension.X₁)).comp
    (Ext.mk₀ decodeLeft) (add_zero 1) = 0 := by
  have h := extensionBoundary_postcomp extension_exact (𝟙 extension.X₁) decodeLeft
  rw [Category.id_comp] at h
  have hz : extensionClass.comp (Ext.mk₀ decodeLeft) (add_zero 1) = 0 :=
    (exists_extension_iff_extClass_comp_eq_zero extension_exact decodeLeft).1
      ⟨decodeMiddle, rfl⟩
  exact h.symm.trans (by simpa only [extensionBoundary_apply, hz, neg_zero])

end HomBoundaries

end MathlibExtTest.HomologyExtensionObstruction
