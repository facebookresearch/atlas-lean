/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.ExactCategory.FiniteResolving
public import MathlibExt.Algebra.Homology.FiniteResolutionComparison
public import MathlibExt.CategoryTheory.Functor.RelativeProjectivityTransport
public import MathlibExt.CategoryTheory.Preadditive.SplitProjector
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public meta import Lean.Elab.Tactic.Omega

/-!
# Concrete resolving data and augmented comparisons

The identity on integer modules is kernel-resolving and finite-resolving;
the latter uses the genuine degree-zero resolution of each individual module.
It does not assert that every integer module is projective. For the chosen
resolution of Z², projectivity is proved only for its terms.

Two noncommuting shears of Z² give explicit augmented comparisons. Their
composition has value (1,1) on (1,0), and the native projective comparison
recovers the prescribed degree-zero map. Rational modules give a separate
legitimate finite projective-resolving example. A non-idempotent diagonal
map has a nonzero kernel element whose mapped restriction is computed.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace MathlibExtTest.FiniteResolving

private def identityKernelLift {A : Type*} [Category A] [Abelian A]
    {X Y : A} (f : X ⟶ Y) : Functor.KernelLift (𝟭 A) f where
  K := kernel f
  ι := kernel.ι f
  zero := kernel.condition f
  mappedIsLimit := kernelIsKernel f

private theorem identityKernelResolving {A : Type*} [Category A] [Abelian A] :
    Functor.KernelResolvingData (𝟭 A) where
  kernelOfEpi f _ := ⟨identityKernelLift f⟩

private theorem identityFiniteResolving {A : Type*} [Category A] [Abelian A] :
    Functor.FiniteResolvingData (𝟭 A) where
  toKernelResolvingData := identityKernelResolving
  finiteResolution X := ⟨Abelian.FiniteResolution.single (𝟭 A) X⟩

private abbrev A := ModuleCat.{0} ℤ
private abbrev Z := ModuleCat.of ℤ ℤ
private abbrev Z2 := ModuleCat.of ℤ (ℤ × ℤ)
private def π : Z2 ⟶ Z := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private def j : Z ⟶ Z2 := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
private lemma j_π : j ≫ π = 0 := by
  apply ModuleCat.hom_ext
  ext z
  rfl
private instance : Epi π :=
  (ModuleCat.epi_iff_surjective π).mpr (fun z => ⟨(z, 0), rfl⟩)

private def sectionData : SplitEpi π where
  section_ := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
  id := by
    apply ModuleCat.hom_ext
    ext z
    rfl

private lemma relativeIdentity (X : A) : (𝟭 A).IsRelativeProjective X := by
  intro Y Z g s f
  have hs : s.section_ ≫ g = 𝟙 Z := s.id
  exact ⟨f ≫ s.section_, (Category.assoc _ _ _).trans
    ((congrArg (fun h => f ≫ h) hs).trans (Category.comp_id f))⟩

private def kernelPoint : kernel (C := A) π := (kernel.lift (C := A) π j j_π) (1 : ℤ)

private lemma kernelPoint_value : kernel.ι (C := A) π kernelPoint = ((0, 1) : ℤ × ℤ) := by
  have h := congrArg (fun f : Z ⟶ Z2 => f (1 : ℤ)) (kernel.lift_ι (C := A) π j j_π)
  exact h

private instance : Module.Projective ℤ (ℤ × ℤ) := inferInstance
private def Q : Abelian.FiniteResolution (𝟭 A) Z2 :=
  Abelian.FiniteResolution.single (𝟭 A) Z2

private lemma Q_terms (n : ℕ) : Projective ((𝟭 A).obj (Q.complex.X n)) := by
  cases n with
  | zero =>
      change Projective Z2
      infer_instance
  | succ n =>
      exact (Q.isZero_above (n + 1) (by change 0 < n + 1; omega)).projective

private def upper : Z2 ⟶ Z2 :=
  ModuleCat.ofHom
    ((LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ))
private def lower : Z2 ⟶ Z2 :=
  ModuleCat.ofHom
    ((LinearMap.fst ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ))

private def singleHom (f : Z2 ⟶ Z2) : Abelian.FiniteResolution.Hom Q Q f where
  map := (ChainComplex.single₀ A).map f
  augmentation_comm := by
    exact (HomologicalComplex.singleMapHomologicalComplex (𝟭 A)
      (ComplexShape.down ℕ) 0).hom.naturality f

private lemma singleHom_f_zero (f : Z2 ⟶ Z2) : (singleHom f).map.f 0 = f :=
  ChainComplex.single₀_map_f_zero f

private lemma Q_augmentation (z : Q.mappedComplex.X 0) :
    (Q.augmentation.f 0).hom z = (show Z2 from z) := by
  have h := HomologicalComplex.singleMapHomologicalComplex_hom_app_self
    (F := 𝟭 A) (c := ComplexShape.down ℕ) 0 Z2
  have hp := congrArg
    (fun f : Q.mappedComplex.X 0 ⟶ ((ChainComplex.single₀ A).obj Z2).X 0 => f z) h
  exact hp.trans (by rfl)

private lemma comparison_value :
    ((Abelian.FiniteResolution.comparisonHom Q Q upper Q_terms Q_terms).map.f 0).hom
      ((0, 1) : ℤ × ℤ) = ((1, 1) : ℤ × ℤ) := by
  let h := Abelian.FiniteResolution.comparisonHom Q Q upper Q_terms Q_terms
  let v : Q.mappedComplex.X 0 := (0, 1)
  have hc := congrArg
    (fun f : Q.mappedComplex ⟶ (ChainComplex.single₀ A).obj Z2 => f.f 0)
    h.augmentation_comm
  have hp := congrArg
    (fun f : Q.mappedComplex.X 0 ⟶ ((ChainComplex.single₀ A).obj Z2).X 0 => f v) hc
  change (Q.augmentation.f 0).hom ((h.map.f 0).hom v) =
    ((ChainComplex.single₀ A).map upper).f 0 ((Q.augmentation.f 0).hom v) at hp
  have hs := congrArg
    (fun f : Z2 ⟶ Z2 => f ((Q.augmentation.f 0).hom v))
    (ChainComplex.single₀_map_f_zero upper)
  have hu := congrArg (fun z : Z2 => upper z) (Q_augmentation v)
  exact (Q_augmentation ((h.map.f 0).hom v)).symm.trans
    (hp.trans (hs.trans (hu.trans (by rfl))))

private theorem rationalProjective (X : ModuleCat.{0} ℚ) : Projective X :=
  ModuleCat.projective_of_free (Module.Basis.ofVectorSpace ℚ X)

private theorem rationalFiniteProjective :
    Functor.FiniteProjectiveResolvingData (𝟭 (ModuleCat.{0} ℚ)) where
  toProjectiveResolvingData :=
    { toKernelResolvingData := identityKernelResolving
      projective_obj := rationalProjective }
  finiteResolution X := ⟨Abelian.FiniteResolution.single (𝟭 (ModuleCat.{0} ℚ)) X⟩

private def p : Z2 ⟶ Z2 :=
  ModuleCat.ofHom (((2 : ℤ) • LinearMap.fst ℤ ℤ ℤ).prod (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ))
private def vertical : Z2 ⟶ Z2 :=
  ModuleCat.ofHom ((LinearMap.fst ℤ ℤ ℤ).prod ((3 : ℤ) • LinearMap.snd ℤ ℤ ℤ))
private lemma j_p : j ≫ p = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  rfl
private lemma commute : p ≫ vertical = vertical ≫ p := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (2 * z.1, 3 * (0 : ℤ)) = (2 * z.1, 0)
  rw [mul_zero]
private def kp : kernel (C := A) p := (kernel.lift (C := A) p j j_p) (1 : ℤ)
private lemma kp_value : kernel.ι (C := A) p kp = ((0, 1) : ℤ × ℤ) :=
  congrArg (fun f : Z ⟶ Z2 => f (1 : ℤ)) (kernel.lift_ι (C := A) p j j_p)

example : ((identityKernelLift π).shortComplex.map (𝟭 A)).ShortExact :=
  (identityKernelLift π).mappedShortExact

example : kernel.ι (C := A) π kernelPoint = ((0, 1) : ℤ × ℤ) := kernelPoint_value

example : kernelPoint ≠ 0 := by
  intro h
  have hz : ((0, 1) : ℤ × ℤ) = 0 :=
    kernelPoint_value.symm.trans ((congrArg (kernel.ι (C := A) π) h).trans (map_zero _))
  exact Int.one_ne_zero (congrArg Prod.snd hz)

example : Functor.FiniteResolvingData (𝟭 A) := identityFiniteResolving

example : Nonempty
    (Abelian.FiniteResolution (𝟭 A) (ModuleCat.of ℤ (ZMod 2))) :=
  (identityFiniteResolving (A := A)).finiteResolution _

example : Functor.FiniteProjectiveResolvingData (𝟭 (ModuleCat.{0} ℚ)) :=
  rationalFiniteProjective

example :
    (((𝟭 A).splitEpiEquiv π).symm (sectionData.map (𝟭 A))).section_ (1 : ℤ) =
      ((1, 0) : ℤ × ℤ) := by
  have h := congrArg (fun s : SplitEpi ((𝟭 A).map π) => s.section_ (1 : ℤ))
    (((𝟭 A).splitEpiEquiv π).apply_symm_apply (sectionData.map (𝟭 A)))
  exact h

example : ((𝟭 A) ⋙ (𝟭 A)).IsRelativeProjective (ModuleCat.of ℤ (ZMod 2)) :=
  (Functor.isRelativeProjective_comp_iff_of_full_faithful (𝟭 A) (𝟭 A) _).mpr
    (relativeIdentity _)

example :
    (((Abelian.FiniteResolution.Hom.comp (singleHom upper) (singleHom lower)).map.f 0).hom)
      ((1, 0) : ℤ × ℤ) = ((1, 1) : ℤ × ℤ) := by
  change (((singleHom upper).map ≫ (singleHom lower).map).f 0).hom
    ((1, 0) : ℤ × ℤ) = ((1, 1) : ℤ × ℤ)
  rw [HomologicalComplex.comp_f, singleHom_f_zero, singleHom_f_zero]
  rfl

example :
    ((Abelian.FiniteResolution.comparisonHom Q Q upper Q_terms Q_terms).map.f 0).hom
      ((0, 1) : ℤ × ℤ) = ((1, 1) : ℤ × ℤ) := comparison_value

example :
    (((Abelian.FiniteResolution.Hom.comp (Abelian.FiniteResolution.Hom.id Q)
      (singleHom upper)).map.f 0).hom) ((0, 1) : ℤ × ℤ) = ((1, 1) : ℤ × ℤ) := by
  change (((𝟙 Q.complex) ≫ (singleHom upper).map).f 0).hom
    ((0, 1) : ℤ × ℤ) = ((1, 1) : ℤ × ℤ)
  rw [Category.id_comp, singleHom_f_zero]
  rfl

example : Nonempty (HomotopyEquiv Q.complex Q.complex) :=
  ⟨Abelian.FiniteResolution.comparisonHomotopyEquiv Q Q Q_terms Q_terms⟩

example :
    kernel.ι (C := A) p (mappedProjectorKernelMap (𝟭 A) (𝟭 A) p p vertical commute kp) =
      ((0, 3) : ℤ × ℤ) := by
  have h := congrArg (fun f : kernel (C := A) p ⟶ Z2 => f kp)
    (mappedProjectorKernelMap_ι (𝟭 A) (𝟭 A) p p vertical commute)
  change kernel.ι (C := A) p (mappedProjectorKernelMap (𝟭 A) (𝟭 A) p p vertical commute kp) =
    vertical (kernel.ι (C := A) p kp) at h
  rw [kp_value] at h
  exact h

end MathlibExtTest.FiniteResolving
