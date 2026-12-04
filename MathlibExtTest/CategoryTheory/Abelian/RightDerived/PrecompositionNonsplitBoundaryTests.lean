/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.PrecompositionNormalization
public import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeData
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# A nonzero connecting class under right-derived precomposition

Universe lift maps the nonsplit integer sequence Z --×3--> Z --> Z/3 to modules in
universe one. The coefficient functors are Hom(ULift(Z/3), ULift(-)) on the source
and Hom(ULift(Z/3), -) on the target. The quotient identity is mapped by universe
lift before its native degree-zero derived class is formed.

Exactness of the actual horseshoe long sequence proves that this class has a nonzero
connecting image of order three. The constructed precomposition comparison transports
that image to the boundary of its transported degree-zero class. Multiplication by two
gives a nonzero, different degree-one class and the same transport square.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Functor.RightDerived

universe u v

namespace MathlibExtTest.RightDerivedPrecompositionNonsplitBoundary

private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{1} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev Q : C := ModuleCat.of ℤ (ZMod 3)
private abbrev T : C ⥤ D := ModuleCat.uliftFunctor.{1, 0} ℤ
private abbrev B : D ⥤ AddCommGrpCat.{1} :=
  preadditiveCoyoneda.obj (Opposite.op (T.obj Q))
private abbrev P : C ⥤ AddCommGrpCat.{1} := T ⋙ B
private def α : P ≅ T ⋙ B := Iso.refl P

private def timesThree : Z ⟶ Z := ModuleCat.ofHom
  { toFun := fun x => 3 * x
    map_add' := by intro x y; ring
    map_smul' := by intro a x; simp only [smul_eq_mul, RingHom.id_apply]; ring }

private def quotientThree : Z ⟶ Q :=
  ModuleCat.ofHom (Int.castAddHom (ZMod 3)).toIntLinearMap

private def S : ShortComplex C := ShortComplex.mk timesThree quotientThree (by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change ((3 * x : ℤ) : ZMod 3) = 0
  rw [Int.cast_mul, Int.cast_ofNat]
  have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  rw [h3, zero_mul])

private theorem short_exact : S.ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · apply (ShortComplex.moduleCat_exact_iff S).2
    change ∀ x : ℤ, (x : ZMod 3) = 0 → ∃ y : ℤ, 3 * y = x
    intro x hx
    obtain ⟨y, hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 3).1 hx
    exact ⟨y, hy.symm⟩
  · apply (ModuleCat.mono_iff_injective timesThree).2
    change Function.Injective (fun x : ℤ => 3 * x)
    intro x y hxy
    omega
  · apply (ModuleCat.epi_iff_surjective quotientThree).2
    change Function.Surjective (fun x : ℤ => (x : ZMod 3))
    exact ZMod.intCast_surjective

private theorem hom_to_integer_zero (f : Q ⟶ Z) : f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : (3 : ℤ) • x = 0 := by
    rw [zsmul_eq_mul, Int.cast_ofNat]
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    rw [h3, zero_mul]
  have hf := f.hom.map_smul (3 : ℤ) x
  rw [hx, f.hom.map_zero] at hf
  have hm : (3 : ℤ) * (f.hom x : ℤ) = 0 := by
    simpa only [RingHom.id_apply, smul_eq_mul] using hf.symm
  exact (mul_eq_zero.mp hm).resolve_left (by decide : (3 : ℤ) ≠ 0)

private theorem nonsplit : ¬ Nonempty S.Splitting := by
  rintro ⟨split⟩
  have hs : split.s = 0 := hom_to_integer_zero split.s
  have hc : (split.s : Q ⟶ Z) ≫ (quotientThree : Z ⟶ Q) = 0 :=
    (congrArg (fun g : Q ⟶ Z => g ≫ quotientThree) hs).trans zero_comp
  have hid : (𝟙 Q : Q ⟶ Q) = 0 := split.s_g.symm.trans hc
  have hv := congrArg (fun f : Q ⟶ Q => f.hom (1 : ZMod 3)) hid
  change (1 : ZMod 3) = 0 at hv
  exact (by decide : (1 : ZMod 3) ≠ 0) hv

private theorem lifted_hom_to_integer_zero (f : T.obj Q ⟶ T.obj Z) : f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : (3 : ℤ) • x = 0 := by
    apply ULift.ext
    change (3 : ℤ) • (x.down : ZMod 3) = 0
    rw [zsmul_eq_mul, Int.cast_ofNat]
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    rw [h3, zero_mul]
  have hf := f.hom.map_smul (3 : ℤ) x
  rw [hx, f.hom.map_zero] at hf
  have hm := congrArg (fun y : T.obj Z => y.down) hf.symm
  change (3 : ℤ) * (f.hom x).down = 0 at hm
  apply ULift.ext
  change (f.hom x).down = 0
  exact (mul_eq_zero.mp hm).resolve_left (by decide : (3 : ℤ) ≠ 0)

private def quotientHom : P.obj Q := T.map (𝟙 Q)
private def quotientTwice : P.obj Q := (2 : ℤ) • quotientHom

private theorem quotientHom_eq_identity :
    quotientHom = (𝟙 (T.obj Q) : T.obj Q ⟶ T.obj Q) := T.map_id Q

private theorem quotientHom_nonzero : quotientHom ≠ 0 := by
  rw [quotientHom_eq_identity]
  intro h
  have hv := congrArg (fun f : T.obj Q ⟶ T.obj Q =>
    f.hom (ULift.up (1 : ZMod 3))) h
  have hd := congrArg ULift.down hv
  change (1 : ZMod 3) = 0 at hd
  exact (by decide : (1 : ZMod 3) ≠ 0) hd

private theorem quotientTwice_nonzero : quotientTwice ≠ 0 := by
  intro h
  rw [quotientTwice, quotientHom_eq_identity] at h
  have hv := congrArg (fun f : T.obj Q ⟶ T.obj Q =>
    f.hom (ULift.up (1 : ZMod 3))) h
  have hd := congrArg ULift.down hv
  change (2 : ZMod 3) = 0 at hd
  norm_num at hd

private theorem quotientTwice_ne_quotientHom : quotientTwice ≠ quotientHom := by
  intro h
  rw [quotientTwice, quotientHom_eq_identity] at h
  have hv := congrArg (fun f : T.obj Q ⟶ T.obj Q =>
    f.hom (ULift.up (1 : ZMod 3))) h
  have hd := congrArg ULift.down hv
  change (2 : ZMod 3) = 1 at hd
  norm_num at hd

private theorem quotientHom_three_smul_zero : (3 : ℤ) • quotientHom = 0 := by
  rw [quotientHom_eq_identity]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (3 : ℤ) • x = 0
  apply ULift.ext
  change (3 : ℤ) • (x.down : ZMod 3) = 0
  rw [zsmul_eq_mul, Int.cast_ofNat]
  have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
  rw [h3, zero_mul]

private theorem hom_integer_isZero : IsZero (P.obj Z) := by
  letI : Subsingleton (P.obj Z) := ⟨fun f g =>
    (lifted_hom_to_integer_zero f).trans (lifted_hom_to_integer_zero g).symm⟩
  exact AddCommGrpCat.isZero_of_subsingleton _

private theorem derived_zero_integer_isZero : IsZero ((P.rightDerived 0).obj Z) :=
  hom_integer_isZero.of_iso (P.rightDerivedZeroIsoSelf.app Z)

private def quotientClass : (P.rightDerived 0).obj Q :=
  (P.toRightDerivedZero.app Q) quotientHom
private def twiceClass : (P.rightDerived 0).obj Q :=
  (P.toRightDerivedZero.app Q) quotientTwice

private theorem quotientClass_nonzero : quotientClass ≠ 0 := by
  intro hz
  have hinj : Function.Injective (P.toRightDerivedZero.app Q) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  exact quotientHom_nonzero
    (hinj (hz.trans (P.toRightDerivedZero.app Q).hom.map_zero.symm))

private theorem twiceClass_nonzero : twiceClass ≠ 0 := by
  intro hz
  have hinj : Function.Injective (P.toRightDerivedZero.app Q) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  exact quotientTwice_nonzero
    (hinj (hz.trans (P.toRightDerivedZero.app Q).hom.map_zero.symm))

private theorem twiceClass_ne_quotientClass : twiceClass ≠ quotientClass := by
  intro h
  have hinj : Function.Injective (P.toRightDerivedZero.app Q) :=
    (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  exact quotientTwice_ne_quotientHom (hinj h)

private theorem quotientClass_three_smul_zero : (3 : ℤ) • quotientClass = 0 := by
  change (3 : ℤ) • ((P.toRightDerivedZero.app Q).hom quotientHom) = 0
  rw [← map_zsmul, quotientHom_three_smul_zero, map_zero]

private def H : HorseshoeData S short_exact :=
  HorseshoeData.ofEndpoints S short_exact
    (InjectiveResolution.of S.X₁) (InjectiveResolution.of S.X₃)
private def delta : (P.rightDerived 0).obj Q ⟶ (P.rightDerived 1).obj Z :=
  H.delta P 0 1 rfl

private theorem delta_mono : Mono delta := by
  let E := H.longSequence_exact P 0 1 rfl
  have hzero : (E.sc 1).f = 0 := derived_zero_integer_isZero.eq_zero_of_src _
  have hm : Mono (E.sc 1).g := ((E.sc 1).exact_iff_mono hzero).1 (E.exact 1)
  exact hm

private theorem delta_injective : Function.Injective delta := by
  letI : Mono delta := delta_mono
  exact (AddCommGrpCat.mono_iff_injective delta).1 inferInstance

private theorem source_connector_eq :
    (Functor.rightDerivedConnecting P 0).app ⟨S, short_exact⟩ = delta :=
  canonicalConnecting_eq_horseshoe P 0 H

private def boundaryIdentity : (P.rightDerived 1).obj Z := delta quotientClass
private def boundaryTwice : (P.rightDerived 1).obj Z := delta twiceClass

private theorem boundaryIdentity_nonzero : boundaryIdentity ≠ 0 := by
  intro hz
  exact quotientClass_nonzero (delta_injective (hz.trans delta.hom.map_zero.symm))

private theorem boundaryTwice_nonzero : boundaryTwice ≠ 0 := by
  intro hz
  exact twiceClass_nonzero (delta_injective (hz.trans delta.hom.map_zero.symm))

private theorem boundaryTwice_ne_boundaryIdentity : boundaryTwice ≠ boundaryIdentity := by
  intro h
  exact twiceClass_ne_quotientClass (delta_injective h)

private theorem boundaryIdentity_three_smul_zero : (3 : ℤ) • boundaryIdentity = 0 := by
  change (3 : ℤ) • (delta.hom quotientClass) = 0
  rw [← map_zsmul, quotientClass_three_smul_zero, map_zero]

private def comparison (n : ℕ) (X : C) :
    (P.rightDerived n).obj X ⟶ (B.rightDerived n).obj (T.obj X) :=
  (Functor.rightDerivedPrecompIsoOfIso T B α n).hom.app X

private theorem comparison_injective (n : ℕ) (X : C) :
    Function.Injective (comparison n X) := by
  let e := (Functor.rightDerivedPrecompIsoOfIso T B α n).app X
  have he : comparison n X = e.hom := by simp only [comparison, e, Iso.app_hom]
  rw [he]
  exact (AddCommGrpCat.mono_iff_injective e.hom).1 inferInstance

private def targetDelta : (B.rightDerived 0).obj (T.obj Q) ⟶
    (B.rightDerived 1).obj (T.obj Z) :=
  (Functor.rightDerivedConnecting B 0).app ⟨S.map T, precompShortExact T S short_exact⟩

private theorem comparison_boundary (x : (P.rightDerived 0).obj Q) :
    comparison 1 Z (delta x) = targetDelta (comparison 0 Q x) := by
  have h := canonicalConnecting_precompOfIso_value T B α 0 ⟨S, short_exact⟩ x
  rw [source_connector_eq] at h
  exact h

private theorem transported_boundary_nonzero : comparison 1 Z boundaryIdentity ≠ 0 := by
  intro hz
  exact boundaryIdentity_nonzero
    (comparison_injective 1 Z (hz.trans (comparison 1 Z).hom.map_zero.symm))

private def twice : P ⟶ P where
  app X := (2 : ℤ) • 𝟙 (P.obj X)
  naturality {X Y} f := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

private def action (n : ℕ) (X : C) : (P.rightDerived n).obj X ⟶
    (P.rightDerived n).obj X := (NatTrans.rightDerived twice n).app X

private def targetTwice : B ⟶ B where
  app X := (2 : ℤ) • 𝟙 (B.obj X)
  naturality {X Y} f := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

private def targetAction (n : ℕ) (X : D) : (B.rightDerived n).obj X ⟶
    (B.rightDerived n).obj X := (NatTrans.rightDerived targetTwice n).app X

private theorem derived_zero_naturality
    {E : Type u} [Category.{v} E] [Abelian E] [HasInjectiveResolutions E]
    (F : E ⥤ AddCommGrpCat.{1}) [F.Additive] [PreservesFiniteLimits F]
    (τ : F ⟶ F) (X : E) :
    (NatTrans.rightDerived τ 0).app X ≫ F.rightDerivedZeroIsoSelf.hom.app X =
      F.rightDerivedZeroIsoSelf.hom.app X ≫ τ.app X := by
  apply (cancel_epi (F.toRightDerivedZero.app X)).1
  rw [← Category.assoc, NatTrans.rightDerived_toRightDerivedZero, Category.assoc,
    Functor.rightDerivedZeroIsoSelf_inv_hom_id_app, Category.comp_id,
    ← Category.assoc, Functor.rightDerivedZeroIsoSelf_inv_hom_id_app, Category.id_comp]

private theorem comparison_coefficient_naturality (n : ℕ) (X : C) :
    comparison n X ≫ targetAction n (T.obj X) = action n X ≫ comparison n X := by
  let e := (precompDeltaIsoOfIso T B α).hom
  let m := NatTrans.rightDerivedDeltaFunctorMap twice
  let m' := (CohomologicalDeltaFunctor.precomposeFunctor T (precompShortExact T)).map
    (NatTrans.rightDerivedDeltaFunctorMap targetTwice)
  have hm : e ≫ m' = m ≫ e := by
    apply CohomologicalDeltaFunctor.hom_eq_of_app_zero _ P.isUniversal_rightDerivedDeltaFunctor _
    apply NatTrans.ext
    funext Y
    change comparison 0 Y ≫ targetAction 0 (T.obj Y) = action 0 Y ≫ comparison 0 Y
    let I := P.rightDerivedZeroIsoSelf.app Y
    let J := B.rightDerivedZeroIsoSelf.app (T.obj Y)
    have hP : action 0 Y ≫ I.hom = I.hom ≫ twice.app Y := by
      simpa only [action, I, Iso.app_hom] using derived_zero_naturality P twice Y
    have hB : targetAction 0 (T.obj Y) ≫ J.hom = J.hom ≫ targetTwice.app (T.obj Y) := by
      simpa only [targetAction, J, Iso.app_hom] using
        derived_zero_naturality B targetTwice (T.obj Y)
    have hc : comparison 0 Y ≫ J.hom = I.hom := by
      simpa only [comparison, I, J, Iso.app_hom, α, Iso.refl_hom, NatTrans.id_app,
        Category.comp_id] using Functor.rightDerivedPrecompIsoOfIso_zeroIsoSelf T B α Y
    apply (cancel_mono J.hom).1
    calc
      (comparison 0 Y ≫ targetAction 0 (T.obj Y)) ≫ J.hom =
          comparison 0 Y ≫ (J.hom ≫ targetTwice.app (T.obj Y)) :=
        (Category.assoc _ _ _).trans (congrArg (fun f => comparison 0 Y ≫ f) hB)
      _ = (comparison 0 Y ≫ J.hom) ≫ targetTwice.app (T.obj Y) :=
        (Category.assoc _ _ _).symm
      _ = I.hom ≫ targetTwice.app (T.obj Y) :=
        congrArg (fun f => f ≫ targetTwice.app (T.obj Y)) hc
      _ = I.hom ≫ twice.app Y := rfl
      _ = action 0 Y ≫ I.hom := hP.symm
      _ = action 0 Y ≫ (comparison 0 Y ≫ J.hom) :=
        congrArg (fun f => action 0 Y ≫ f) hc.symm
      _ = (action 0 Y ≫ comparison 0 Y) ≫ J.hom := (Category.assoc _ _ _).symm
  have hn := congrArg (fun f => CohomologicalDeltaFunctor.Hom.app f n) hm
  have hx := congrArg (fun f => f.app X) hn
  change comparison n X ≫ targetAction n (T.obj X) = action n X ≫ comparison n X at hx
  exact hx

private theorem action_quotientClass : action 0 Q quotientClass = twiceClass := by
  have h : P.toRightDerivedZero.app Q ≫ action 0 Q =
      twice.app Q ≫ P.toRightDerivedZero.app Q :=
    NatTrans.rightDerived_toRightDerivedZero twice Q
  have hv := congrArg (fun f : P.obj Q ⟶ (P.rightDerived 0).obj Q => f quotientHom) h
  change action 0 Q quotientClass =
    (P.toRightDerivedZero.app Q) ((2 : ℤ) • quotientHom) at hv
  exact hv

private theorem action_boundaryIdentity : action 1 Z boundaryIdentity = boundaryTwice := by
  have h : delta ≫ action 1 Z = action 0 Q ≫ delta := by
    have h := canonicalConnecting_naturality_functor twice 0 ⟨S, short_exact⟩
    rw [source_connector_eq] at h
    exact h
  have hv := congrArg (fun f : (P.rightDerived 0).obj Q ⟶
    (P.rightDerived 1).obj Z => f quotientClass) h
  change action 1 Z boundaryIdentity = delta (action 0 Q quotientClass) at hv
  exact hv.trans (congrArg delta action_quotientClass)

private theorem target_action_boundaryIdentity :
    targetAction 1 (T.obj Z) (comparison 1 Z boundaryIdentity) =
      comparison 1 Z boundaryTwice := by
  have h := congrArg (fun f : (P.rightDerived 1).obj Z ⟶
    (B.rightDerived 1).obj (T.obj Z) => f boundaryIdentity)
      (comparison_coefficient_naturality 1 Z)
  change targetAction 1 (T.obj Z) (comparison 1 Z boundaryIdentity) =
    comparison 1 Z (action 1 Z boundaryIdentity) at h
  exact h.trans (congrArg (comparison 1 Z) action_boundaryIdentity)

example : S.ShortExact := short_exact

example : ¬ Nonempty S.Splitting := nonsplit

example : (S.map T).ShortExact := precompShortExact T S short_exact

example : quotientClass ≠ 0 := quotientClass_nonzero

example : boundaryIdentity ≠ 0 := boundaryIdentity_nonzero

example : (3 : ℤ) • boundaryIdentity = 0 := boundaryIdentity_three_smul_zero

example : comparison 1 Z boundaryIdentity ≠ 0 := transported_boundary_nonzero

example : comparison 1 Z boundaryIdentity = targetDelta (comparison 0 Q quotientClass) :=
  comparison_boundary quotientClass

example : action 1 Z boundaryIdentity = boundaryTwice := action_boundaryIdentity

example : action 1 Z boundaryIdentity ≠ 0 :=
  fun h => boundaryTwice_nonzero (action_boundaryIdentity.symm.trans h)

example : action 1 Z boundaryIdentity ≠ boundaryIdentity :=
  fun h => boundaryTwice_ne_boundaryIdentity (action_boundaryIdentity.symm.trans h)

example : comparison 1 Z (action 1 Z boundaryIdentity) =
    targetDelta (comparison 0 Q (action 0 Q quotientClass)) := by
  have h : action 1 Z boundaryIdentity = delta (action 0 Q quotientClass) :=
    action_boundaryIdentity.trans (congrArg delta action_quotientClass).symm
  exact (congrArg (comparison 1 Z) h).trans (comparison_boundary (action 0 Q quotientClass))

example : targetAction 1 (T.obj Z) (comparison 1 Z boundaryIdentity) =
    comparison 1 Z boundaryTwice := target_action_boundaryIdentity

example : targetAction 1 (T.obj Z) (comparison 1 Z boundaryIdentity) ≠ 0 := by
  intro h
  have hc : comparison 1 Z boundaryTwice = 0 := target_action_boundaryIdentity.symm.trans h
  exact boundaryTwice_nonzero
    (comparison_injective 1 Z (hc.trans (comparison 1 Z).hom.map_zero.symm))

example : targetAction 1 (T.obj Z) (comparison 1 Z boundaryIdentity) ≠
    comparison 1 Z boundaryIdentity := by
  intro h
  have hc : comparison 1 Z boundaryTwice = comparison 1 Z boundaryIdentity :=
    target_action_boundaryIdentity.symm.trans h
  exact boundaryTwice_ne_boundaryIdentity (comparison_injective 1 Z hc)

end MathlibExtTest.RightDerivedPrecompositionNonsplitBoundary
