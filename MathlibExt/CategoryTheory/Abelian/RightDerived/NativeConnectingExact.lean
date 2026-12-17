/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.NativeConnectingCoefficients
public import MathlibExt.Algebra.Homology.DerivedCategory.NativeSingleTriangleNaturality
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-! # Exactness of the original native right-derived connecting map -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Functor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasInjectiveResolutions A] [EnoughInjectives A]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- The original native right-derived connecting map kills the original short-exact projection. -/
@[reassoc (attr := simp)]
theorem nativeRightDerivedConnecting_zero (F : A ⥤ B) [F.Additive]
    (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    (F.rightDerived n).map S.g ≫ nativeRightDerivedConnecting F n S hS = 0 := by
  let Q := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := Q.mapTriangle.obj hS.nativeSingleTrianglePlus
  let H := DerivedCategory.homologyFunctor B 0
  have hT : T ∈ distTriang (DerivedCategory B) :=
    Q.map_distinguished _ hS.nativeSingleTrianglePlus_distinguished
  let δH := H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  have hz : (H.shift (n : ℤ)).map T.mor₂ ≫ δH = 0 :=
    H.comp_homologySequenceδ T hT _ _ (by omega)
  let I₂ := injectiveResolution S.X₂
  let I₃ := injectiveResolution S.X₃
  let e₂ := InjectiveResolution.nativeSingleComputation F I₂ n
  let e₃ := InjectiveResolution.nativeSingleComputation F I₃ n
  let e₁ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₁) (n + 1)
  have hm := InjectiveResolution.nativeSingleComputation_hom_naturality
    F S.g I₂ I₃ (InjectiveResolution.desc S.g I₃ I₂)
    (InjectiveResolution.desc_commutes_zero S.g I₃ I₂) n
  change (H.shift (n : ℤ)).map T.mor₂ ≫ e₃.hom =
    e₂.hom ≫ (F.rightDerived n).map S.g at hm
  change (F.rightDerived n).map S.g ≫ (e₃.inv ≫ δH ≫ e₁.hom) = 0
  apply (cancel_epi e₂.hom).1
  rw [← Category.assoc, ← hm]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_zero]
  rw [← Category.assoc, hz, zero_comp]

/-- The original right-derived projection and native connecting map form a short complex. -/
def nativeRightDerivedConnectingShortComplex (F : A ⥤ B) [F.Additive]
    (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) : ShortComplex B :=
  ShortComplex.mk _ _ (nativeRightDerivedConnecting_zero F n S hS)

/-- The actual native connecting short complex is exact by the mapped distinguished
single triangle and the original injective-resolution model comparisons. -/
theorem nativeRightDerivedConnecting_exact (F : A ⥤ B) [F.Additive]
    (n : ℕ) (S : ShortComplex A) (hS : S.ShortExact) :
    (nativeRightDerivedConnectingShortComplex F n S hS).Exact := by
  let Q := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T := Q.mapTriangle.obj hS.nativeSingleTrianglePlus
  let H := DerivedCategory.homologyFunctor B 0
  have hT : T ∈ distTriang (DerivedCategory B) :=
    Q.map_distinguished _ hS.nativeSingleTrianglePlus_distinguished
  let δH := H.homologySequenceδ T (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let hz := H.comp_homologySequenceδ T hT (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let T₀ := ShortComplex.mk _ _ hz
  have hT₀ : T₀.Exact := H.homologySequence_exact₃ T hT _ _ (by omega)
  let I₂ := injectiveResolution S.X₂
  let I₃ := injectiveResolution S.X₃
  let e₂ := InjectiveResolution.nativeSingleComputation F I₂ n
  let e₃ := InjectiveResolution.nativeSingleComputation F I₃ n
  let e₁ := InjectiveResolution.nativeSingleComputation F (injectiveResolution S.X₁) (n + 1)
  have hm := InjectiveResolution.nativeSingleComputation_hom_naturality
    F S.g I₂ I₃ (InjectiveResolution.desc S.g I₃ I₂)
    (InjectiveResolution.desc_commutes_zero S.g I₃ I₂) n
  change (H.shift (n : ℤ)).map T.mor₂ ≫ e₃.hom =
    e₂.hom ≫ (F.rightDerived n).map S.g at hm
  let e : T₀ ≅ nativeRightDerivedConnectingShortComplex F n S hS :=
    ShortComplex.isoMk e₂ e₃ e₁ hm.symm (by
      change e₃.hom ≫ (e₃.inv ≫ δH ≫ e₁.hom) = δH ≫ e₁.hom
      simp only [Iso.hom_inv_id_assoc])
  exact ShortComplex.exact_of_iso e hT₀

/-- The actual native connecting map is natural for every original short-exact
diagram morphism, using its original first and third components. -/
theorem nativeRightDerivedConnecting_naturality (F : A ⥤ B) [F.Additive]
    (n : ℕ) {S T : ShortComplex A} (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) :
    (F.rightDerived n).map f.τ₃ ≫ nativeRightDerivedConnecting F n T hT =
      nativeRightDerivedConnecting F n S hS ≫ (F.rightDerived (n + 1)).map f.τ₁ := by
  let Q := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let T₁ := Q.mapTriangle.obj hS.nativeSingleTrianglePlus
  let T₂ := Q.mapTriangle.obj hT.nativeSingleTrianglePlus
  let a := Q.mapTriangle.map (ShortComplex.ShortExact.nativeSingleTrianglePlusMap hS hT f)
  let H := DerivedCategory.homologyFunctor B 0
  let δS := H.homologySequenceδ T₁ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let δT := H.homologySequenceδ T₂ (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega)
  let I₃ := injectiveResolution S.X₃
  let J₃ := injectiveResolution T.X₃
  let I₁ := injectiveResolution S.X₁
  let J₁ := injectiveResolution T.X₁
  let eS₃ := InjectiveResolution.nativeSingleComputation F I₃ n
  let eT₃ := InjectiveResolution.nativeSingleComputation F J₃ n
  let eS₁ := InjectiveResolution.nativeSingleComputation F I₁ (n + 1)
  let eT₁ := InjectiveResolution.nativeSingleComputation F J₁ (n + 1)
  have ha₃ : a.hom₃ = Q.map ((DerivedCategory.Plus.singleFunctor A 0).map f.τ₃) := by
    change Q.map (ShortComplex.ShortExact.nativeSingleTrianglePlusMap hS hT f).hom₃ = _
    rw [ShortComplex.ShortExact.nativeSingleTrianglePlusMap_hom₃]
  have ha₁ : a.hom₁ = Q.map ((DerivedCategory.Plus.singleFunctor A 0).map f.τ₁) := by
    change Q.map (ShortComplex.ShortExact.nativeSingleTrianglePlusMap hS hT f).hom₁ = _
    rw [ShortComplex.ShortExact.nativeSingleTrianglePlusMap_hom₁]
  have hm₃ := InjectiveResolution.nativeSingleComputation_hom_naturality
    F f.τ₃ I₃ J₃ (InjectiveResolution.desc f.τ₃ J₃ I₃)
    (InjectiveResolution.desc_commutes_zero f.τ₃ J₃ I₃) n
  change (H.shift (n : ℤ)).map
      (Q.map ((DerivedCategory.Plus.singleFunctor A 0).map f.τ₃)) ≫ eT₃.hom =
    eS₃.hom ≫ (F.rightDerived n).map f.τ₃ at hm₃
  rw [← ha₃] at hm₃
  have hm₁ := InjectiveResolution.nativeSingleComputation_hom_naturality
    F f.τ₁ I₁ J₁ (InjectiveResolution.desc f.τ₁ J₁ I₁)
    (InjectiveResolution.desc_commutes_zero f.τ₁ J₁ I₁) (n + 1)
  change (H.shift ((n + 1 : ℕ) : ℤ)).map
      (Q.map ((DerivedCategory.Plus.singleFunctor A 0).map f.τ₁)) ≫ eT₁.hom =
    eS₁.hom ≫ (F.rightDerived (n + 1)).map f.τ₁ at hm₁
  rw [← ha₁] at hm₁
  have hδ := congrArg (fun a => a ≫ eT₁.hom)
    (H.homologySequenceδ_naturality a (n : ℤ) ((n + 1 : ℕ) : ℤ) (by omega))
  have hδ' : (H.shift (n : ℤ)).map a.hom₃ ≫ δT ≫ eT₁.hom =
      δS ≫ (H.shift ((n + 1 : ℕ) : ℤ)).map a.hom₁ ≫ eT₁.hom := by
    simpa only [Category.assoc] using hδ
  have hL : eS₃.hom ≫ (F.rightDerived n).map f.τ₃ ≫ eT₃.inv ≫ δT ≫ eT₁.hom =
      (H.shift (n : ℤ)).map a.hom₃ ≫ δT ≫ eT₁.hom := by
    calc
      _ = (eS₃.hom ≫ (F.rightDerived n).map f.τ₃) ≫ eT₃.inv ≫ δT ≫ eT₁.hom := by
        simp only [Category.assoc]
      _ = ((H.shift (n : ℤ)).map a.hom₃ ≫ eT₃.hom) ≫ eT₃.inv ≫ δT ≫ eT₁.hom := by
        rw [← hm₃]
      _ = _ := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have hR : eS₃.hom ≫ ((eS₃.inv ≫ δS ≫ eS₁.hom) ≫
      (F.rightDerived (n + 1)).map f.τ₁) =
      δS ≫ (H.shift ((n + 1 : ℕ) : ℤ)).map a.hom₁ ≫ eT₁.hom := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    simpa only [Category.assoc] using (congrArg (fun a => δS ≫ a) hm₁).symm
  apply (cancel_epi eS₃.hom).1
  change eS₃.hom ≫ (F.rightDerived n).map f.τ₃ ≫ eT₃.inv ≫ δT ≫ eT₁.hom =
    eS₃.hom ≫ ((eS₃.inv ≫ δS ≫ eS₁.hom) ≫ (F.rightDerived (n + 1)).map f.τ₁)
  exact hL.trans (hδ'.trans hR.symm)

/-- The degree-zero connecting map starts at the original coefficient object through
the canonical right-derived unit. -/
def nativeRightDerivedZeroConnecting (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) :
    F.obj S.X₃ ⟶ (F.rightDerived 1).obj S.X₁ :=
  F.toRightDerivedZero.app S.X₃ ≫ nativeRightDerivedConnecting F 0 S hS

/-- The normalized degree-zero connecting map kills the same original projection. -/
@[reassoc (attr := simp)]
theorem nativeRightDerivedZeroConnecting_zero (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) :
    F.map S.g ≫ nativeRightDerivedZeroConnecting F S hS = 0 := by
  calc
    _ = (F.map S.g ≫ F.toRightDerivedZero.app S.X₃) ≫
        nativeRightDerivedConnecting F 0 S hS := (Category.assoc _ _ _).symm
    _ = (F.toRightDerivedZero.app S.X₂ ≫ (F.rightDerived 0).map S.g) ≫
        nativeRightDerivedConnecting F 0 S hS := by
      rw [F.toRightDerivedZero.naturality]
    _ = _ := by rw [Category.assoc, nativeRightDerivedConnecting_zero, comp_zero]

/-- The normalized degree-zero obstruction preserves the same short-exact diagrams. -/
theorem nativeRightDerivedZeroConnecting_naturality (F : A ⥤ B) [F.Additive]
    {S T : ShortComplex A} (hS : S.ShortExact) (hT : T.ShortExact) (f : S ⟶ T) :
    F.map f.τ₃ ≫ nativeRightDerivedZeroConnecting F T hT =
      nativeRightDerivedZeroConnecting F S hS ≫ (F.rightDerived 1).map f.τ₁ := by
  calc
    _ = (F.map f.τ₃ ≫ F.toRightDerivedZero.app T.X₃) ≫
        nativeRightDerivedConnecting F 0 T hT := (Category.assoc _ _ _).symm
    _ = (F.toRightDerivedZero.app S.X₃ ≫ (F.rightDerived 0).map f.τ₃) ≫
        nativeRightDerivedConnecting F 0 T hT := by rw [F.toRightDerivedZero.naturality]
    _ = F.toRightDerivedZero.app S.X₃ ≫
        (nativeRightDerivedConnecting F 0 S hS ≫ (F.rightDerived 1).map f.τ₁) := by
      rw [Category.assoc, nativeRightDerivedConnecting_naturality]
    _ = _ := (Category.assoc _ _ _).symm

/-- The normalized degree-zero projection and connecting map form their original short complex. -/
def nativeRightDerivedZeroConnectingShortComplex (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) : ShortComplex B :=
  ShortComplex.mk _ _ (nativeRightDerivedZeroConnecting_zero F S hS)

/-- Left exactness identifies the degree-zero endpoint with the original coefficient functor. -/
theorem nativeRightDerivedZeroConnecting_exact (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) :
    (nativeRightDerivedZeroConnectingShortComplex F S hS).Exact := by
  let e₂ := F.rightDerivedZeroIsoSelf.app S.X₂
  let e₃ := F.rightDerivedZeroIsoSelf.app S.X₃
  let e : nativeRightDerivedConnectingShortComplex F 0 S hS ≅
      nativeRightDerivedZeroConnectingShortComplex F S hS :=
    ShortComplex.isoMk e₂ e₃ (Iso.refl _) (F.rightDerivedZeroIsoSelf.hom.naturality S.g).symm
      (by
        change e₃.hom ≫ (F.toRightDerivedZero.app S.X₃ ≫
          nativeRightDerivedConnecting F 0 S hS) = nativeRightDerivedConnecting F 0 S hS ≫ 𝟙 _
        simp only [← Category.assoc, rightDerivedZeroIsoSelf_hom_inv_id_app,
          Category.id_comp, Category.comp_id])
  exact ShortComplex.exact_of_iso e (nativeRightDerivedConnecting_exact F 0 S hS)

/-- The original projection is epic exactly when its normalized connecting obstruction vanishes. -/
theorem epi_map_iff_nativeRightDerivedZeroConnecting_eq_zero (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) :
    Epi (F.map S.g) ↔ nativeRightDerivedZeroConnecting F S hS = 0 := by
  constructor
  · intro h
    letI := h
    apply (cancel_epi (F.map S.g)).1
    rw [nativeRightDerivedZeroConnecting_zero, comp_zero]
  · intro h
    exact (ShortComplex.exact_iff_epi
      (nativeRightDerivedZeroConnectingShortComplex F S hS) h).1
      (nativeRightDerivedZeroConnecting_exact F S hS)

/-- The original coefficient projection maps to the actual kernel of the normalized obstruction. -/
def nativeRightDerivedZeroConnectingKernelProjection (F : A ⥤ B) [F.Additive]
    (S : ShortComplex A) (hS : S.ShortExact) :
    F.obj S.X₂ ⟶ kernel (nativeRightDerivedZeroConnecting F S hS) :=
  kernel.lift _ (F.map S.g) (nativeRightDerivedZeroConnecting_zero F S hS)

/-- Left exactness makes the original projection onto this native obstruction kernel epic. -/
instance nativeRightDerivedZeroConnectingKernelProjection_epi (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) :
    Epi (nativeRightDerivedZeroConnectingKernelProjection F S hS) :=
  (ShortComplex.exact_iff_epi_kernel_lift
    (nativeRightDerivedZeroConnectingShortComplex F S hS)).1
    (nativeRightDerivedZeroConnecting_exact F S hS)

/-- A projective test object lifts through the original projection when its
actual obstruction is zero. -/
def nativeRightDerivedZeroConnectingLift (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) {Z : B} [Projective Z]
    (x : Z ⟶ F.obj S.X₃) (hx : x ≫ nativeRightDerivedZeroConnecting F S hS = 0) :
    Z ⟶ F.obj S.X₂ :=
  Projective.factorThru (kernel.lift _ x hx)
    (nativeRightDerivedZeroConnectingKernelProjection F S hS)

/-- The projective lift has the specified original coefficient projection. -/
theorem nativeRightDerivedZeroConnectingLift_projection (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) {Z : B} [Projective Z]
    (x : Z ⟶ F.obj S.X₃) (hx : x ≫ nativeRightDerivedZeroConnecting F S hS = 0) :
    nativeRightDerivedZeroConnectingLift F S hS x hx ≫ F.map S.g = x := by
  rw [← kernel.lift_ι _ (F.map S.g) (nativeRightDerivedZeroConnecting_zero F S hS)]
  change Projective.factorThru (kernel.lift _ x hx)
      (nativeRightDerivedZeroConnectingKernelProjection F S hS) ≫
        (nativeRightDerivedZeroConnectingKernelProjection F S hS ≫ kernel.ι _) = x
  rw [← Category.assoc, Projective.factorThru_comp, kernel.lift_ι]

/-- The actual normalized obstruction is the precise lifting criterion for a
projective test object. -/
theorem exists_lift_iff_nativeRightDerivedZeroConnecting_eq_zero (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] (S : ShortComplex A) (hS : S.ShortExact) {Z : B} [Projective Z]
    (x : Z ⟶ F.obj S.X₃) :
    (∃ y : Z ⟶ F.obj S.X₂, y ≫ F.map S.g = x) ↔
      x ≫ nativeRightDerivedZeroConnecting F S hS = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    rw [Category.assoc, nativeRightDerivedZeroConnecting_zero, comp_zero]
  · intro hx
    exact ⟨nativeRightDerivedZeroConnectingLift F S hS x hx,
      nativeRightDerivedZeroConnectingLift_projection F S hS x hx⟩

end CategoryTheory.Functor
