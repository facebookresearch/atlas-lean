/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua

The bounded-below derived-functor construction is supplied by
`Mathlib/Algebra/Homology/DerivedCategory/RightDerivedFunctorPlus.lean`:
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusLeftTExact
public import MathlibExt.Algebra.Homology.DerivedCategory.TruncGELTSingle
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusSingle
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
meta import Lean.Elab.Tactic.Omega

/-!
# Right-derived lower truncation maps

An additive functor between abelian categories with enough injectives in the source has
the canonical bounded-below right derived functor. Applying this actual derived functor
to the standard lower-truncation projection gives a natural map on derived objects and
on each cohomology object. The right derived functor preserves lower cohomological bounds:
an injective replacement can be chosen with the same lower bound, and its termwise image
has that bound too.
-/

@[expose] public section

noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory.Plus

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]

/-- The actual map from the degree-`n` single object `H^n(K)[-n]` to `τ≥n K`.
It is the inverse canonical singleton comparison followed by the truncation of the
standard upper-truncation inclusion. -/
def homologyToTruncGE (n : ℤ) :
    homologyFunctor C n ⋙ singleFunctor C n ⟶ TStructure.t.truncGE n :=
  (truncGELTIsoHomologyFunctorCompSingleFunctor n).inv ≫
    Functor.whiskerRight (TStructure.t.truncLTι (n + 1)) (TStructure.t.truncGE n) ≫
      (TStructure.t.truncGE n).leftUnitor.hom

@[simp]
theorem homologyToTruncGE_app (n : ℤ) (K : Plus C) :
    (homologyToTruncGE (C := C) n).app K =
      (truncGELTIsoHomologyFunctorCompSingleFunctor n).inv.app K ≫
        (TStructure.t.truncGE n).map ((TStructure.t.truncLTι (n + 1)).app K) := by
  simp only [homologyToTruncGE, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app]
  simpa only [Functor.id_obj, Functor.comp_obj, Category.assoc] using
    (Category.comp_id
      ((truncGELTIsoHomologyFunctorCompSingleFunctor n).inv.app K ≫
        (TStructure.t.truncGE n).map ((TStructure.t.truncLTι (n + 1)).app K)))

/-- The canonical singleton inclusion respects the actual cohomology map of every input map. -/
@[reassoc]
theorem homologyToTruncGE_naturality (n : ℤ) {K L : Plus C} (f : K ⟶ L) :
    (singleFunctor C n).map ((homologyFunctor C n).map f) ≫
        (homologyToTruncGE (C := C) n).app L =
      (homologyToTruncGE (C := C) n).app K ≫ (TStructure.t.truncGE n).map f :=
  (homologyToTruncGE (C := C) n).naturality f

/-- The actual singleton inclusion induces an isomorphism on the retained cohomology. -/
theorem homologyToTruncGE_isIso_homologyMap (n : ℤ) (K : Plus C) :
    IsIso ((homologyFunctor C n).map ((homologyToTruncGE (C := C) n).app K)) := by
  let u := (TStructure.t.truncLTι (n + 1)).app K
  have hLT : IsIso ((homologyFunctor C n).map u) :=
    isIso_homologyMap_truncLTι_app (n + 1) n (by omega) K
  letI := hLT
  have hGE : IsIso ((homologyFunctor C n).map ((TStructure.t.truncGE n).map u)) :=
    (NatIso.isIso_map_iff (truncGECompHomologyFunctorIso n n le_rfl) u).1 hLT
  letI := hGE
  rw [homologyToTruncGE_app, Functor.map_comp]
  infer_instance

end DerivedCategory.Plus

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  [EnoughInjectives C] (F : C ⥤ D) [F.Additive]

/-- The actual right derived functor followed after lower truncation of its input. -/
abbrev rightDerivedFunctorPlusTruncGE (n : ℤ) :
    DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  (DerivedCategory.Plus.TStructure.t (C := C)).truncGE n ⋙ F.rightDerivedFunctorPlus

/-- Apply the actual bounded-below right derived functor to the canonical projection
`K ⟶ τ≥n K`. -/
def rightDerivedFunctorPlusVerticalTruncation (n : ℤ) :
    F.rightDerivedFunctorPlus ⟶ F.rightDerivedFunctorPlusTruncGE n where
  app K := F.rightDerivedFunctorPlus.map
    (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K)
  naturality {K L} f :=
    (F.rightDerivedFunctorPlus.map_comp f
      (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app L)).symm.trans
      ((F.rightDerivedFunctorPlus.congr_map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).naturality f)).trans
        (F.rightDerivedFunctorPlus.map_comp
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K)
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).map f)))

/-- The component is the image of the standard truncation projection, with no replacement
map supplied by the caller. -/
@[simp]
theorem rightDerivedFunctorPlusVerticalTruncation_app (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.rightDerivedFunctorPlusVerticalTruncation n).app K =
      F.rightDerivedFunctorPlus.map
        (((DerivedCategory.Plus.TStructure.t (C := C)).truncGEπ n).app K) := rfl

/-- The actual lower-truncation maps commute with every input morphism. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalTruncation_naturality (n : ℤ)
    {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    F.rightDerivedFunctorPlus.map f ≫ (F.rightDerivedFunctorPlusVerticalTruncation n).app L =
      (F.rightDerivedFunctorPlusVerticalTruncation n).app K ≫
        F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).map f) :=
  (F.rightDerivedFunctorPlusVerticalTruncation n).naturality f

/-- Cohomology of the actual lower-truncation map. -/
def rightDerivedFunctorPlusVerticalTruncationHomology (n q : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D q ⟶
      F.rightDerivedFunctorPlusTruncGE n ⋙ DerivedCategory.Plus.homologyFunctor D q :=
  whiskerRight (F.rightDerivedFunctorPlusVerticalTruncation n)
    (DerivedCategory.Plus.homologyFunctor D q)

/-- Cohomology in degree `n` of the actual right derived functor on an object placed
in degree `n`. -/
abbrev rightDerivedFunctorPlusSingleHomology (n : ℤ) : C ⥤ D :=
  (DerivedCategory.Plus.singleFunctor C n ⋙ F.rightDerivedFunctorPlus) ⋙
    DerivedCategory.Plus.homologyFunctor D n

/-- An object placed in degree `n` is the degree-zero object shifted by `-n`; the canonical
derived shift comparison identifies its degree-`n` cohomology with degree zero. -/
def rightDerivedFunctorPlusSingleHomologyIsoZero (n : ℤ) :
    F.rightDerivedFunctorPlusSingleHomology n ≅
      F.rightDerivedFunctorPlusSingleHomology 0 := by
  exact Functor.associator _ _ _ ≪≫
    DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq
      F.rightDerivedFunctorPlus 0 n n (zero_add n) ≪≫
        (Functor.associator _ _ _).symm

/-- The degree-`n` single-object comparison respects every coefficient morphism. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleHomologyIsoZero_naturality (n : ℤ)
    {A B : C} (f : A ⟶ B) :
    (F.rightDerivedFunctorPlusSingleHomology n).map f ≫
        (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app B =
      (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.app A ≫
        (F.rightDerivedFunctorPlusSingleHomology 0).map f :=
  (F.rightDerivedFunctorPlusSingleHomologyIsoZero n).hom.naturality f

/-- If a degree-`n` object maps to an object concentrated in degrees at least `n` and
induces an isomorphism in degree `n`, its actual right-derived map does so too. The cone
lies in degrees at least `n + 1`, and the right derived functor preserves that bound. -/
theorem rightDerivedFunctorPlus_isIso_homologyMap_from_single
    (n : ℤ) {X Y : DerivedCategory.Plus C} [X.IsGE n] [X.IsLE n] [Y.IsGE n]
    (f : X ⟶ Y) [IsIso ((DerivedCategory.Plus.homologyFunctor C n).map f)] :
    IsIso ((DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f)) := by
  obtain ⟨Z, g, h, hT⟩ := Pretriangulated.distinguished_cocone_triangle f
  let T := Pretriangulated.Triangle.mk f g h
  let TC := (DerivedCategory.Plus.ι (C := C)).mapTriangle.obj T
  have hTC : TC ∈ distTriang (DerivedCategory C) :=
    (DerivedCategory.Plus.ι (C := C)).map_distinguished T hT
  have hZ : (DerivedCategory.Plus.ι.obj Z).IsGE (n + 1) := by
    rw [DerivedCategory.isGE_iff]
    intro i hi
    have he := DerivedCategory.HomologySequence.exact₃ TC hTC i (i + 1) rfl
    apply he.isZero_X₂
    · by_cases hin : i < n
      · exact (DerivedCategory.Plus.ι.obj Y).isZero_of_isGE n i hin |>.eq_of_src _ _
      · have hie : i = n := by omega
        subst i
        letI : IsIso ((DerivedCategory.homologyFunctor C n).map TC.mor₁) := by
          change IsIso ((DerivedCategory.Plus.homologyFunctor C n).map f)
          infer_instance
        apply (cancel_epi ((DerivedCategory.homologyFunctor C n).map TC.mor₁)).1
        simpa only [← Functor.map_comp, Pretriangulated.comp_distTriang_mor_zero₁₂ TC hTC,
          Functor.map_zero, comp_zero]
    · by_cases hi₁ : i + 1 = n
      · let P (q : ℤ) := IsIso ((DerivedCategory.homologyFunctor C q).map TC.mor₁)
        have hP : P n := by
          change IsIso ((DerivedCategory.Plus.homologyFunctor C n).map f)
          infer_instance
        letI : IsIso ((DerivedCategory.homologyFunctor C (i + 1)).map TC.mor₁) :=
          Eq.mpr (congrArg P hi₁) hP
        apply (cancel_mono ((DerivedCategory.homologyFunctor C (i + 1)).map TC.mor₁)).1
        simpa only [zero_comp] using
          DerivedCategory.HomologySequence.δ_comp TC hTC i (i + 1) rfl
      · by_cases hin : i + 1 < n
        · exact (DerivedCategory.Plus.ι.obj X).isZero_of_isGE n (i + 1) hin |>.eq_of_tgt _ _
        · have hni : n < i + 1 := by omega
          exact (DerivedCategory.Plus.ι.obj X).isZero_of_isLE n (i + 1) hni |>.eq_of_tgt _ _
  have hZPlus : Z.IsGE (n + 1) := (DerivedCategory.Plus.isGE_ι_obj_iff Z (n + 1)).1 hZ
  letI := hZPlus
  have hRZ := F.rightDerivedFunctorPlus_obj_isGE Z (n + 1)
  letI := hRZ
  let R := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
  let TD := R.mapTriangle.obj T
  have hTD : TD ∈ distTriang (DerivedCategory D) := R.map_distinguished T hT
  have hZero : IsZero ((DerivedCategory.homologyFunctor D n).obj TD.obj₃) :=
    (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj Z)).isZero_of_isGE
      (n + 1) n (by omega)
  have hZeroPrev : IsZero ((DerivedCategory.homologyFunctor D (n - 1)).obj TD.obj₃) :=
    (DerivedCategory.Plus.ι.obj (F.rightDerivedFunctorPlus.obj Z)).isZero_of_isGE
      (n + 1) (n - 1) (by omega)
  letI : Epi ((DerivedCategory.homologyFunctor D n).map TD.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff TD hTD n).2
      (hZero.eq_of_tgt _ _)
  letI : Mono ((DerivedCategory.homologyFunctor D n).map TD.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff TD hTD (n - 1) n (by omega)).2
      (hZeroPrev.eq_of_src _ _)
  change IsIso ((DerivedCategory.homologyFunctor D n).map TD.mor₁)
  exact isIso_of_mono_of_epi _

/-- The actual degree-`n` comparison from the single cohomology object to the good lower
truncation, after applying the native right derived functor. Its inverse is earned from
the real map and left t-exactness, rather than supplied by the caller. -/
def rightDerivedFunctorPlusSingleToTruncGEHomologyIso (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.rightDerivedFunctorPlusSingleHomology n).obj
        ((DerivedCategory.Plus.homologyFunctor C n).obj K) ≅
      (DerivedCategory.Plus.homologyFunctor D n).obj
        (F.rightDerivedFunctorPlus.obj
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).obj K)) := by
  let u := (DerivedCategory.Plus.homologyToTruncGE (C := C) n).app K
  haveI : ((DerivedCategory.Plus.homologyFunctor C n ⋙
      DerivedCategory.Plus.singleFunctor C n).obj K).IsGE n := by
    dsimp only [Functor.comp_obj]
    infer_instance
  haveI : ((DerivedCategory.Plus.homologyFunctor C n ⋙
      DerivedCategory.Plus.singleFunctor C n).obj K).IsLE n := by
    dsimp only [Functor.comp_obj]
    infer_instance
  haveI : IsIso ((DerivedCategory.Plus.homologyFunctor C n).map u) :=
    DerivedCategory.Plus.homologyToTruncGE_isIso_homologyMap n K
  haveI : IsIso ((DerivedCategory.Plus.homologyFunctor D n).map
      (F.rightDerivedFunctorPlus.map u)) :=
    F.rightDerivedFunctorPlus_isIso_homologyMap_from_single n u
  exact asIso ((DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map u))

/-- The forward comparison is exactly cohomology of the native derived image of the
canonical single-cohomology inclusion. -/
@[simp]
theorem rightDerivedFunctorPlusSingleToTruncGEHomologyIso_hom
    (n : ℤ) (K : DerivedCategory.Plus C) :
    (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom =
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          ((DerivedCategory.Plus.homologyToTruncGE (C := C) n).app K)) := rfl

/-- The earned degree-`n` comparison is natural in the input derived object. -/
@[reassoc]
theorem rightDerivedFunctorPlusSingleToTruncGEHomologyIso_naturality
    (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (F.rightDerivedFunctorPlusSingleHomology n).map
        ((DerivedCategory.Plus.homologyFunctor C n).map f) ≫
      (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n L).hom =
    (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom ≫
      (DerivedCategory.Plus.homologyFunctor D n).map
        (F.rightDerivedFunctorPlus.map
          (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).map f)) := by
  let P := F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D n
  let S := DerivedCategory.Plus.homologyFunctor C n ⋙ DerivedCategory.Plus.singleFunctor C n
  let t := DerivedCategory.Plus.TStructure.t (C := C)
  change P.map (S.map f) ≫ P.map ((DerivedCategory.Plus.homologyToTruncGE n).app L) =
    P.map ((DerivedCategory.Plus.homologyToTruncGE n).app K) ≫ P.map ((t.truncGE n).map f)
  exact (P.map_comp _ _).symm.trans
    ((P.congr_map ((DerivedCategory.Plus.homologyToTruncGE n).naturality f)).trans
      (P.map_comp _ _))

/-- The vertical truncation construction, before identifying the degree-zero derived
functor with the underived left-exact functor. Its target is the genuine shifted single
cohomology object, and the inverse comparison is the inverse of the actual map above. -/
def rightDerivedFunctorPlusVerticalEdgeToSingle (n : ℤ) (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      (F.rightDerivedFunctorPlusSingleHomology n).obj
        ((DerivedCategory.Plus.homologyFunctor C n).obj K) :=
  (DerivedCategory.Plus.homologyFunctor D n).map
      ((F.rightDerivedFunctorPlusVerticalTruncation n).app K) ≫
    (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).inv

/-- Composing the constructed vertical map with its actual single-to-truncation comparison
recovers cohomology of the original truncation projection. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalEdgeToSingle_comp
    (n : ℤ) (K : DerivedCategory.Plus C) :
    F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).hom =
      (DerivedCategory.Plus.homologyFunctor D n).map
        ((F.rightDerivedFunctorPlusVerticalTruncation n).app K) := by
  simp only [rightDerivedFunctorPlusVerticalEdgeToSingle, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The constructed vertical map, including the inverse of the actual degree-`n`
comparison, respects every input morphism. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalEdgeToSingle_naturality
    (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusVerticalEdgeToSingle n L =
      F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        (F.rightDerivedFunctorPlusSingleHomology n).map
          ((DerivedCategory.Plus.homologyFunctor C n).map f) := by
  let a := (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f)
  let b := (F.rightDerivedFunctorPlusSingleHomology n).map
    ((DerivedCategory.Plus.homologyFunctor C n).map f)
  let c := (DerivedCategory.Plus.homologyFunctor D n).map
    (F.rightDerivedFunctorPlus.map
      (((DerivedCategory.Plus.TStructure.t (C := C)).truncGE n).map f))
  let vK := (DerivedCategory.Plus.homologyFunctor D n).map
    ((F.rightDerivedFunctorPlusVerticalTruncation n).app K)
  let vL := (DerivedCategory.Plus.homologyFunctor D n).map
    ((F.rightDerivedFunctorPlusVerticalTruncation n).app L)
  let eK := F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K
  let eL := F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n L
  have hπ : a ≫ vL = vK ≫ c :=
    (F.rightDerivedFunctorPlusVerticalTruncationHomology n n).naturality f
  have hη : b ≫ eL.hom = eK.hom ≫ c :=
    F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso_naturality n f
  apply (cancel_mono eL.hom).1
  calc
    _ = a ≫ vL := by
      rw [Category.assoc, rightDerivedFunctorPlusVerticalEdgeToSingle_comp]
    _ = vK ≫ c := hπ
    _ = (F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ eK.hom) ≫ c :=
      congrArg (fun q => q ≫ c) (F.rightDerivedFunctorPlusVerticalEdgeToSingle_comp n K).symm
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ (eK.hom ≫ c) :=
      Category.assoc _ _ _
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ (b ≫ eL.hom) :=
      congrArg (fun q => F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ q) hη.symm
    _ = _ := (Category.assoc _ _ _).symm

section LeftExact

variable [PreservesFiniteLimits F]

/-- The single object placed in degree `n` has degree-`n` right-derived cohomology
identified with the underived left-exact functor. The comparison goes through the
unit-normalized ordinary degree-zero right-derived comparison. -/
def rightDerivedFunctorPlusSingleHomologyIsoSelf (n : ℤ) :
    F.rightDerivedFunctorPlusSingleHomology n ≅ F :=
  F.rightDerivedFunctorPlusSingleHomologyIsoZero n ≪≫
    Functor.associator (DerivedCategory.Plus.singleFunctor C 0) F.rightDerivedFunctorPlus
      (DerivedCategory.Plus.homologyFunctor D 0) ≪≫
        F.rightDerivedFunctorPlusSingleZeroIso ≪≫ F.rightDerivedZeroIsoSelf

/-- The actual vertical truncation construction for a left-exact functor:
`H^n(R⁺F(K)) ⟶ F(H^n(K))`. It is built from the actual map `K ⟶ τ≥n K`, the inverse
of the actual degree-`n` single-to-truncation comparison, and the normalized degree-zero
ordinary right-derived identification. -/
def rightDerivedFunctorPlusVerticalEdge (n : ℤ) (K : DerivedCategory.Plus C) :
    (DerivedCategory.Plus.homologyFunctor D n).obj (F.rightDerivedFunctorPlus.obj K) ⟶
      F.obj ((DerivedCategory.Plus.homologyFunctor C n).obj K) :=
  F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
    (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app
      ((DerivedCategory.Plus.homologyFunctor C n).obj K)

/-- The construction uses the image of the original truncation projection followed by
the inverse of the earned single-object comparison and the ordinary degree-zero map. -/
theorem rightDerivedFunctorPlusVerticalEdge_eq (n : ℤ) (K : DerivedCategory.Plus C) :
    F.rightDerivedFunctorPlusVerticalEdge n K =
      (DerivedCategory.Plus.homologyFunctor D n).map
          ((F.rightDerivedFunctorPlusVerticalTruncation n).app K) ≫
        (F.rightDerivedFunctorPlusSingleToTruncGEHomologyIso n K).inv ≫
          (F.rightDerivedFunctorPlusSingleHomologyIsoSelf n).hom.app
            ((DerivedCategory.Plus.homologyFunctor C n).obj K) := by
  unfold rightDerivedFunctorPlusVerticalEdge rightDerivedFunctorPlusVerticalEdgeToSingle
  exact Category.assoc _ _ _

/-- The constructed vertical map is natural in the input derived object, as an equality
of the actual morphisms. -/
@[reassoc]
theorem rightDerivedFunctorPlusVerticalEdge_naturality
    (n : ℤ) {K L : DerivedCategory.Plus C} (f : K ⟶ L) :
    (DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusVerticalEdge n L =
      F.rightDerivedFunctorPlusVerticalEdge n K ≫
        F.map ((DerivedCategory.Plus.homologyFunctor C n).map f) := by
  let e := F.rightDerivedFunctorPlusSingleHomologyIsoSelf n
  have h₁ := F.rightDerivedFunctorPlusVerticalEdgeToSingle_naturality n f
  have h₂ := e.hom.naturality ((DerivedCategory.Plus.homologyFunctor C n).map f)
  unfold rightDerivedFunctorPlusVerticalEdge
  calc
    _ = ((DerivedCategory.Plus.homologyFunctor D n).map (F.rightDerivedFunctorPlus.map f) ≫
        F.rightDerivedFunctorPlusVerticalEdgeToSingle n L) ≫
          e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj L) :=
      (Category.assoc _ _ _).symm
    _ = (F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        (F.rightDerivedFunctorPlusSingleHomology n).map
          ((DerivedCategory.Plus.homologyFunctor C n).map f)) ≫
            e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj L) :=
      congrArg (fun q => q ≫ e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj L)) h₁
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        ((F.rightDerivedFunctorPlusSingleHomology n).map
          ((DerivedCategory.Plus.homologyFunctor C n).map f) ≫
            e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj L)) :=
      Category.assoc _ _ _
    _ = F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫
        (e.hom.app ((DerivedCategory.Plus.homologyFunctor C n).obj K) ≫
          F.map ((DerivedCategory.Plus.homologyFunctor C n).map f)) :=
      congrArg (fun q => F.rightDerivedFunctorPlusVerticalEdgeToSingle n K ≫ q) h₂
    _ = _ := (Category.assoc _ _ _).symm

end LeftExact

end CategoryTheory.Functor
