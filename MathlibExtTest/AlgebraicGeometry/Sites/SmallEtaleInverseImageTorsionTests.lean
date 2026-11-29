/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageExactness
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleInverseImageGerms
public import MathlibExt.AlgebraicGeometry.Sites.SmallEtaleCoefficientLiftExactness
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public meta import Mathlib.Tactic.NormNum

/-!
# A nonsplit integer sequence under small étale inverse image

The coefficient sequence is `ℤ → ℤ → ZMod 6`, with multiplication by six and the native
integer quotient map. Its kernel, injectivity and surjectivity are proved directly. A right
inverse to the quotient would send a nonzero six-torsion element into the torsion-free integers,
so the coefficient sequence does not split.

Coefficients are lifted to universe one. Exact constant sheafification gives a short exact
sequence on `Spec ℝ`, and inverse image along `Spec ℂ → Spec ℝ` gives the tested sequence on
`Spec ℂ`. Constant sections produce source germs before comparison. The inverse-image unit
and base-change coordinate independently produce target germs. Their stalk coordinates retain
the inclusion value six and the nonzero quotient value one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.DerivedSections

namespace SmallEtaleInverseImageTorsionTests

private abbrev integers : AddCommGrpCat.{1} := AddCommGrpCat.of (ULift.{1} ℤ)
private abbrev residues : AddCommGrpCat.{1} := AddCommGrpCat.of (ULift.{1} (ZMod 6))

private def six : integers ⟶ integers :=
  AddCommGrpCat.ofHom ((6 : ℤ) • AddMonoidHom.id (ULift.{1} ℤ))

private def quotient : integers ⟶ residues :=
  AddCommGrpCat.ofHom
    { toFun := fun n => ULift.up (n.down : ZMod 6)
      map_zero' := by rfl
      map_add' := by
        intro a b
        apply ULift.ext
        exact Int.cast_add a.down b.down }

private lemma six_apply (n : ℤ) : six.hom (ULift.up n) = ULift.up (6 * n) := by
  apply ULift.ext
  change (6 : ℤ) • n = 6 * n
  exact zsmul_eq_mul _ _

private lemma quotient_apply (n : ℤ) :
    quotient.hom (ULift.up n) = (ULift.up (n : ZMod 6) : residues) := rfl

private def coefficientSequence : ShortComplex AddCommGrpCat.{1} :=
  ShortComplex.mk six quotient (by
    ext n
    apply ULift.ext
    change (((6 : ℤ) • n.down : ℤ) : ZMod 6) = 0
    rw [zsmul_eq_mul, Int.cast_mul]
    norm_num)

private lemma coefficientSequence_shortExact : coefficientSequence.ShortExact where
  exact := by
    apply (ShortComplex.ab_exact_iff coefficientSequence).2
    intro n hn
    have hd : (6 : ℤ) ∣ n.down :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd n.down 6).mp (congrArg ULift.down hn)
    obtain ⟨k, hk⟩ := hd
    refine ⟨ULift.up k, ?_⟩
    exact (six_apply k).trans (congrArg ULift.up hk.symm)
  mono_f := by
    apply (AddCommGrpCat.mono_iff_injective six).2
    intro a b h
    apply ULift.ext
    have hh := congrArg ULift.down h
    change (6 : ℤ) • a.down = (6 : ℤ) • b.down at hh
    rw [zsmul_eq_mul, zsmul_eq_mul] at hh
    exact mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0) hh
  epi_g := by
    apply (AddCommGrpCat.epi_iff_surjective quotient).2
    intro n
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective n.down
    refine ⟨ULift.up k, ?_⟩
    exact congrArg ULift.up hk

private lemma quotient_no_section : ¬ ∃ s : residues ⟶ integers, s ≫ quotient = 𝟙 residues := by
  rintro ⟨s, hs⟩
  have ht : (6 : ℤ) • s.hom (ULift.up (1 : ZMod 6)) = 0 := by
    rw [← map_zsmul]
    have h6 : (6 : ℤ) • (ULift.up (1 : ZMod 6) : residues) = 0 := by
      apply ULift.ext
      change (6 : ℤ) • (1 : ZMod 6) = 0
      norm_num [zsmul_eq_mul]
    rw [h6, map_zero]
  have hz : s.hom (ULift.up (1 : ZMod 6)) = 0 := by
    apply ULift.ext
    have hh := congrArg ULift.down ht
    change (6 : ℤ) • (s.hom (ULift.up (1 : ZMod 6))).down = 0 at hh
    rw [zsmul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by decide : (6 : ℤ) ≠ 0)
  have h := ConcreteCategory.congr_hom hs (ULift.up (1 : ZMod 6))
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
  change quotient.hom (s.hom (ULift.up (1 : ZMod 6))) = ULift.up (1 : ZMod 6) at h
  rw [hz, map_zero] at h
  have hh := congrArg ULift.down h
  norm_num at hh

private abbrev X := Spec (.of ℂ)
private abbrev Y := Spec (.of ℝ)
private abbrev f : X ⟶ Y := Spec.algebraMap ℝ ℂ
private abbrev x : Spec (.of ℂ) ⟶ X := 𝟙 X
private abbrev Φ := smallEtaleGeometricPointCommon.{0, 1} x
private abbrev Ψ := smallEtaleGeometricPointCommon.{0, 1} (x ≫ f)
private abbrev J := Y.smallEtaleTopology
private abbrev C := constantSheaf J AddCommGrpCat.{1}
private abbrev L := smallEtaleInverseImage.{0, 1} f
private instance : L.Additive := smallEtaleInverseImage_additive.{0, 1} f

private abbrev sourceSequence := coefficientSequence.map C
private abbrev targetSequence := sourceSequence.map L

private lemma sourceSequence_shortExact : sourceSequence.ShortExact := by
  let : PreservesFiniteLimits C := by
    change PreservesFiniteLimits
      (Functor.const Y.Etaleᵒᵖ ⋙ presheafToSheaf J AddCommGrpCat.{1})
    infer_instance
  let : PreservesFiniteColimits C := by
    change PreservesFiniteColimits
      (Functor.const Y.Etaleᵒᵖ ⋙ presheafToSheaf J AddCommGrpCat.{1})
    infer_instance
  exact coefficientSequence_shortExact.map_of_exact C

private lemma targetSequence_shortExact : targetSequence.ShortExact :=
  smallEtaleInverseImage_shortExact.{0, 1} f sourceSequence sourceSequence_shortExact

private abbrev U : Y.Etale := Scheme.Etale.mk (𝟙 Y)
private def z : Ψ.fiber.obj U := ULift.up (Over.homMk (x ≫ f) (by simp))
private abbrev β := smallEtaleBaseChangeCommonPointFiberIso.{0, 1} f x
private abbrev τ := smallEtaleInverseImageCommonGeometricStalkIso.{0, 1} f x
private abbrev P (M : AddCommGrpCat.{1}) := (Functor.const Y.Etaleᵒᵖ).obj M
private abbrev Q (M : AddCommGrpCat.{1}) := C.obj M

private def sectionMap (M : AddCommGrpCat.{1}) : M ⟶ (Q M).obj.obj (op U) :=
  (toSheafify J (P M)).app (op U)

private def sourceGerm (M : AddCommGrpCat.{1}) : M ⟶ Ψ.sheafFiber.obj (Q M) :=
  sectionMap M ≫ Ψ.toPresheafFiber U z (Q M).obj

private def rawDetector (M : AddCommGrpCat.{1}) : Ψ.presheafFiber.obj (P M) ⟶ M :=
  Ψ.presheafFiberDesc (fun _ _ => 𝟙 M) (by
    intro V W g y
    simp only [Functor.const_obj_map, Category.id_comp])

private abbrev σ (M : AddCommGrpCat.{1}) :=
  (Ψ.presheafToSheafCompSheafFiberIso AddCommGrpCat.{1}).app (P M)

private def sourceDetector (M : AddCommGrpCat.{1}) : Ψ.sheafFiber.obj (Q M) ⟶ M :=
  (σ M).hom ≫ rawDetector M

private lemma raw_to_source (M : AddCommGrpCat.{1}) :
    Ψ.toPresheafFiber U z (P M) ≫ (σ M).inv = sourceGerm M := by
  change Ψ.toPresheafFiber U z (P M) ≫ Ψ.presheafFiber.map (toSheafify J (P M)) = _
  exact Ψ.toPresheafFiber_naturality (toSheafify J (P M)) U z

private lemma source_coordinate (M : AddCommGrpCat.{1}) :
    sourceGerm M ≫ sourceDetector M = 𝟙 M := by
  change sourceGerm M ≫ (σ M).hom ≫ rawDetector M = _
  rw [← raw_to_source, Category.assoc, (σ M).inv_hom_id_assoc]
  exact Ψ.toPresheafFiber_presheafFiberDesc (fun _ _ => 𝟙 M) _ U z

private lemma source_germ_naturality {M N : AddCommGrpCat.{1}} (g : M ⟶ N) :
    sourceGerm M ≫ Ψ.sheafFiber.map (C.map g) = g ≫ sourceGerm N := by
  have hs : sectionMap M ≫ (C.map g).hom.app (op U) = g ≫ sectionMap N := by
    have h := NatTrans.congr_app (toSheafify_naturality J ((Functor.const Y.Etaleᵒᵖ).map g))
      (op U)
    change g ≫ sectionMap N = sectionMap M ≫ (C.map g).hom.app (op U) at h
    exact h.symm
  change (sectionMap M ≫ Ψ.toPresheafFiber U z (Q M).obj) ≫
    Ψ.presheafFiber.map (C.map g).hom = _
  rw [Category.assoc, Ψ.toPresheafFiber_naturality (C.map g).hom U z,
    ← Category.assoc, hs, Category.assoc]

private def targetGerm (M : AddCommGrpCat.{1}) : M ⟶ Φ.sheafFiber.obj (L.obj (Q M)) :=
  sectionMap M ≫ ((smallEtaleInverseImageAdjunction.{0, 1} f).unit.app (Q M)).hom.app (op U) ≫
    Φ.toPresheafFiber ((smallEtaleBaseChange f).obj U) (β.inv.app U z) (L.obj (Q M)).obj

private lemma inverse_germ (M : AddCommGrpCat.{1}) :
    sourceGerm M ≫ τ.inv.app (Q M) = targetGerm M := by
  change (sectionMap M ≫ Ψ.toPresheafFiber U z (Q M).obj) ≫ τ.inv.app (Q M) = _
  rw [Category.assoc,
    smallEtaleInverseImageCommonGeometricStalkIso_inv_original_germ.{0, 1} f x (Q M) U z]
  rfl

private lemma forward_germ (M : AddCommGrpCat.{1}) :
    targetGerm M ≫ τ.hom.app (Q M) = sourceGerm M := by
  rw [← inverse_germ, Category.assoc, τ.inv_hom_id_app, Category.comp_id]

private def targetDetector (M : AddCommGrpCat.{1}) : Φ.sheafFiber.obj (L.obj (Q M)) ⟶ M :=
  τ.hom.app (Q M) ≫ sourceDetector M

private lemma target_coordinate (M : AddCommGrpCat.{1}) :
    targetGerm M ≫ targetDetector M = 𝟙 M := by
  change targetGerm M ≫ τ.hom.app (Q M) ≫ sourceDetector M = _
  rw [← Category.assoc, forward_germ, source_coordinate]

private lemma target_germ_naturality {M N : AddCommGrpCat.{1}} (g : M ⟶ N) :
    targetGerm M ≫ (L ⋙ Φ.sheafFiber).map (C.map g) = g ≫ targetGerm N := by
  rw [← inverse_germ M, Category.assoc, ← τ.inv.naturality (C.map g),
    ← Category.assoc, source_germ_naturality, Category.assoc, inverse_germ N]

private lemma target_map_coordinate {M N : AddCommGrpCat.{1}} (g : M ⟶ N) :
    targetGerm M ≫ (L ⋙ Φ.sheafFiber).map (C.map g) ≫ targetDetector N = g := by
  rw [← Category.assoc, target_germ_naturality, Category.assoc, target_coordinate,
    Category.comp_id]

private lemma source_localShortExact :
    originalSmallEtaleLocalShortExact sourceSequence.f sourceSequence.g :=
  (smallEtaleCommon_shortExact_iff_local.{0, 1} sourceSequence).mp sourceSequence_shortExact

private abbrev liftedSequence := coefficientLiftLocalShortComplex.{0, 1} source_localShortExact

private def sourceDouble :
    OriginalSmallEtaleLocalShortExactHom source_localShortExact source_localShortExact where
  τ₁ := (2 : ℤ) • 𝟙 _
  τ₂ := (2 : ℤ) • 𝟙 _
  τ₃ := (2 : ℤ) • 𝟙 _
  comm₁₂ := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]
  comm₂₃ := by
    simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

private abbrev liftedDouble :=
  coefficientLiftSequenceMorphism.{0, 1} source_localShortExact source_localShortExact sourceDouble

private def liftedUnitSection : liftedSequence.X₂.obj.obj (op U) :=
  ULift.up ((sectionMap integers).hom (ULift.up 1))

/-- The coefficient sequence is short exact, with the literal native integer quotient. -/
example : coefficientSequence.ShortExact := coefficientSequence_shortExact

/-- The six-torsion quotient has no additive section into the integers. -/
example : ¬ ∃ s : residues ⟶ integers, s ≫ quotient = 𝟙 residues := quotient_no_section

/-- The inclusion sends one to six. -/
example : six.hom (ULift.up 1) = (ULift.up 6 : integers) := by
  simpa only [mul_one] using six_apply 1

/-- The quotient retains a nonzero six-torsion element. -/
example : quotient.hom (ULift.up 1) = (ULift.up 1 : residues) ∧
    (ULift.up (1 : ZMod 6) : residues) ≠ 0 ∧
    (6 : ℤ) • (ULift.up (1 : ZMod 6) : residues) = 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    have hh := congrArg ULift.down h
    norm_num at hh
  · apply ULift.ext
    change (6 : ℤ) • (1 : ZMod 6) = 0
    norm_num [zsmul_eq_mul]

/-- Exact constant sheafification produces the actual source sequence on Spec ℝ. -/
example : sourceSequence.ShortExact := sourceSequence_shortExact

/-- Inverse image of that proved sequence is short exact on Spec ℂ. -/
example : targetSequence.ShortExact := targetSequence_shortExact

/-- Both transported arrows are the inverse-image maps of the original sheaf arrows. -/
example : targetSequence.f = L.map (C.map six) ∧
    targetSequence.g = L.map (C.map quotient) := ⟨rfl, rfl⟩

/-- The source torsion germ has value one before the inverse-image comparison. -/
example : (sourceDetector residues).hom ((sourceGerm residues).hom (ULift.up 1)) =
    (ULift.up 1 : residues) := by
  have h := ConcreteCategory.congr_hom (source_coordinate residues) (ULift.up 1)
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
  exact h

/-- The inverse-image unit constructs the target germ used by the stalk comparison. -/
example : sourceGerm residues ≫ τ.inv.app (Q residues) = targetGerm residues :=
  inverse_germ residues

/-- The independently constructed target torsion germ remains nonzero. -/
example : (targetDetector residues).hom ((targetGerm residues).hom (ULift.up 1)) =
    (ULift.up 1 : residues) ∧ (targetGerm residues).hom (ULift.up 1) ≠ 0 := by
  have hv := ConcreteCategory.congr_hom (target_coordinate residues) (ULift.up 1)
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hv
  change (targetDetector residues).hom ((targetGerm residues).hom (ULift.up 1)) =
    (ULift.up 1 : residues) at hv
  refine ⟨hv, ?_⟩
  intro h
  rw [h, map_zero] at hv
  have hh := congrArg ULift.down hv
  norm_num at hh

/-- On actual pullback stalks the inclusion still sends the unit germ to six. -/
example : (targetDetector integers).hom
    (((L ⋙ Φ.sheafFiber).map (C.map six)).hom
      ((targetGerm integers).hom (ULift.up 1))) = (ULift.up 6 : integers) := by
  have h := ConcreteCategory.congr_hom (target_map_coordinate six) (ULift.up 1)
  simp only [ConcreteCategory.comp_apply] at h
  exact h.trans (by simpa only [mul_one] using six_apply 1)

/-- On actual pullback stalks the quotient sends the integer unit germ to the torsion unit. -/
example : (targetDetector residues).hom
    (((L ⋙ Φ.sheafFiber).map (C.map quotient)).hom
      ((targetGerm integers).hom (ULift.up 1))) = (ULift.up 1 : residues) := by
  have h := ConcreteCategory.congr_hom (target_map_coordinate quotient) (ULift.up 1)
  simp only [ConcreteCategory.comp_apply] at h
  exact h.trans (quotient_apply 1)

/-- The proved source sequence also supplies the original local lifting condition. -/
example : originalSmallEtaleLocalShortExact sourceSequence.f sourceSequence.g :=
  source_localShortExact

/-- Coefficient lifting preserves this actual torsion sequence with its original covering sieves. -/
example : liftedSequence.ShortExact := coefficientLift_shortExact.{0, 1} source_localShortExact

/-- Doubling is an actual endomorphism of the coefficient-lifted short complex. -/
example : liftedSequence ⟶ liftedSequence := liftedDouble

/-- The lifted doubling map sends a separately formed integral unit section to stalk value two. -/
example : (sourceDetector integers).hom
    (Ψ.toPresheafFiber U z (Q integers).obj
      ((liftedDouble.τ₂.hom.app (op U) liftedUnitSection).down)) =
    (ULift.up 2 : integers) := by
  change (sourceDetector integers).hom
    (Ψ.toPresheafFiber U z (Q integers).obj
      ((2 : ℤ) • (sectionMap integers).hom (ULift.up 1))) = _
  rw [map_zsmul, map_zsmul]
  have h := ConcreteCategory.congr_hom (source_coordinate integers) (ULift.up 1)
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
  change (sourceDetector integers).hom
    (Ψ.toPresheafFiber U z (Q integers).obj ((sectionMap integers).hom (ULift.up 1))) =
      (ULift.up 1 : integers) at h
  rw [h]
  apply ULift.ext
  change (2 : ℤ) • (1 : ℤ) = 2
  rw [zsmul_eq_mul, mul_one]

end SmallEtaleInverseImageTorsionTests
