/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

/-
The zero-degree exactness argument in `rowResolution` is adapted from
Mathlib/CategoryTheory/Abelian/Projective/Resolution.lean.
Copyright (c) 2022 Jujian Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel, Kim Morrison, Jakob von Raumer, Joël Riou
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntAugmentationMaps
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntRowSplitting
public import MathlibExt.Algebra.Homology.Functor
public meta import Mathlib.Tactic

/-!
# Nonzero resolution differentials and the original integer CE maps

The augmented rational resolution has differential `y ↦ (0, y)` and
augmentation `(x, y) ↦ x`. Its exactness and projectivity are earned before
constructing the integer CE data. The original degree is unrestricted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open scoped ZeroObject

namespace MathlibExtTest.CartanEilenbergIntSignedTotalModels

section ShortExactResolution

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private abbrev rowObjects (S : ShortComplex C) : ℕ → C
  | 0 => S.X₂
  | 1 => S.X₁
  | _ + 2 => 0

private abbrev rowDifferential (S : ShortComplex C) :
    ∀ n : ℕ, rowObjects S (n + 1) ⟶ rowObjects S n
  | 0 => S.f
  | _ + 1 => 0

private abbrev rowComplex (S : ShortComplex C) : ChainComplex C ℕ :=
  ChainComplex.of (rowObjects S) (rowDifferential S) (fun n => by
    cases n <;> simp only [rowDifferential, zero_comp, comp_zero])

private theorem rowComplex_d_one_zero (S : ShortComplex C) :
    (rowComplex S).d 1 0 = S.f :=
  ChainComplex.of_d (rowObjects S) (rowDifferential S) 0

private def rowAugmentation (S : ShortComplex C) :
    rowComplex S ⟶ (ChainComplex.single₀ C).obj S.X₃ :=
  (ChainComplex.toSingle₀Equiv (rowComplex S) S.X₃).symm
    ⟨S.g, by rw [rowComplex_d_one_zero]; exact S.zero⟩

private theorem rowAugmentation_f_zero (S : ShortComplex C) :
    (rowAugmentation S).f 0 = S.g :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private theorem rowComplex_exactAt_succ (S : ShortComplex C)
    (hS : S.ShortExact) (n : ℕ) : (rowComplex S).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  cases n with
  | zero =>
      refine (ShortComplex.exact_iff_mono _ ?_).2 ?_
      · exact ChainComplex.of_d (rowObjects S) (rowDifferential S) 1
      · change Mono ((rowComplex S).d 1 0)
        rw [rowComplex_d_one_zero]
        exact hS.mono_f
  | succ n =>
      exact ShortComplex.exact_of_isZero_X₂ _ (Limits.isZero_zero C)

private abbrev rowResolution (S : ShortComplex C) (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₂] : ProjectiveResolution S.X₃ where
  complex := rowComplex S
  projective n := by
    cases n with
    | zero => exact inferInstanceAs (Projective S.X₂)
    | succ n =>
        cases n with
        | zero => exact inferInstanceAs (Projective S.X₁)
        | succ n => exact inferInstanceAs (Projective (0 : C))
  π := rowAugmentation S
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
        rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
        · dsimp
          refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hS.exact, hS.epi_g⟩
          exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by simpa only [Iso.refl_hom, Category.id_comp, Category.comp_id] using
              (rowComplex_d_one_zero S).symm)
            (by
              let g₀ : S.X₂ ⟶ S.X₃ := (rowAugmentation S).f 0
              have hg₀ : g₀ = S.g := rowAugmentation_f_zero S
              change 𝟙 S.X₂ ≫ S.g = g₀ ≫ 𝟙 S.X₃
              exact (Category.id_comp S.g).trans
                (hg₀.symm.trans (Category.comp_id g₀).symm))
        all_goals rfl
    | succ n =>
        rw [quasiIsoAt_iff_exactAt']
        · exact rowComplex_exactAt_succ S hS n
        · exact ChainComplex.exactAt_succ_single_obj _ _⟩

private abbrev rowMapComponents {S T : ShortComplex C} (φ : S ⟶ T) :
    ∀ n : ℕ, rowObjects S n ⟶ rowObjects T n
  | 0 => φ.τ₂
  | 1 => φ.τ₁
  | _ + 2 => 0

private abbrev rowMap {S T : ShortComplex C} (φ : S ⟶ T) :
    rowComplex S ⟶ rowComplex T where
  f := rowMapComponents φ
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    cases j with
    | zero =>
        rw [rowComplex_d_one_zero T, rowComplex_d_one_zero S]
        exact φ.comm₁₂
    | succ j =>
        simp only [rowComplex, ChainComplex.of_d, rowDifferential,
          rowMapComponents, zero_comp, comp_zero]

private theorem rowMap_augmentation {S T : ShortComplex C} (φ : S ⟶ T) :
    rowMap φ ≫ rowAugmentation T =
      rowAugmentation S ≫ (ChainComplex.single₀ C).map φ.τ₃ := by
  apply HomologicalComplex.hom_ext
  intro n
  cases n with
  | zero =>
      change φ.τ₂ ≫ (rowAugmentation T).f 0 =
        (rowAugmentation S).f 0 ≫ ((ChainComplex.single₀ C).map φ.τ₃).f 0
      rw [rowAugmentation_f_zero T, rowAugmentation_f_zero S,
        ChainComplex.single₀_map_f_zero]
      exact φ.comm₂₃
  | succ n =>
      exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
        T.X₃ (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt _ _

end ShortExactResolution

private abbrev M := ModuleCat ℚ
private abbrev V : M := ModuleCat.of ℚ ℚ
private abbrev W : M := ModuleCat.of ℚ (ℚ × ℚ)

private abbrev pairRow (X : M) : ShortComplex M :=
  ShortComplex.moduleCatMk (LinearMap.inr ℚ X X) (LinearMap.fst ℚ X X) (by
    ext x
    rfl)

private theorem pairRow_shortExact (X : M) : (pairRow X).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).2 (by
    intro x y h
    exact congrArg Prod.snd h)
  exact := (ShortComplex.moduleCat_exact_iff _).2 (by
    intro x hx
    refine ⟨x.2, ?_⟩
    change x.1 = 0 at hx
    change (0, x.2) = x
    exact Prod.ext hx.symm rfl)
  epi_g := (ModuleCat.epi_iff_surjective _).2 (fun x => ⟨(x, 0), rfl⟩)

private theorem rational_projective (X : M) : Projective X := by
  letI : Module.Projective ℚ X := Module.Projective.of_free
  exact ModuleCat.projective_of_categoryTheory_projective X

private abbrev rationalResolution : ProjectiveResolution V := by
  letI : Projective (pairRow V).X₁ := rational_projective _
  letI : Projective (pairRow V).X₂ := rational_projective _
  exact rowResolution (pairRow V) (pairRow_shortExact V)

private def pairRowMap {X Y : M} (f : X ⟶ Y) : pairRow X ⟶ pairRow Y where
  τ₁ := f
  τ₂ := ModuleCat.ofHom (LinearMap.prodMap f.hom f.hom)
  τ₃ := f
  comm₁₂ := by
    ext x
    change (0, f.hom x) = (f.hom 0, f.hom x)
    rw [map_zero]
  comm₂₃ := by
    ext x
    rfl

section ActualCEData

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} (R : ProjectiveResolution X)

private abbrev originalOfResolution : ChainComplex C ℤ :=
  (zeroDifferentialFunctor (C := C) (ComplexShape.down ℤ)).obj (fun _ => X)

private abbrev columnOfResolution : ChainComplex C ℤ :=
  R.complex.extend ComplexShape.embeddingDownNatToInt

private abbrev bicomplexOfResolution :
    HomologicalComplex₂ C (ComplexShape.down ℤ) (ComplexShape.down ℤ) :=
  (zeroDifferentialFunctor (C := ChainComplex C ℤ) (ComplexShape.down ℤ)).obj
    (fun _ => columnOfResolution R)

private def augmentationOfResolution :
    (bicomplexOfResolution R).flip.X 0 ⟶ originalOfResolution (X := X) where
  f _ := (R.complex.extendXIso ComplexShape.embeddingDownNatToInt
    (i := 0) (i' := 0) rfl).hom ≫ R.π.f 0
  comm' i j _ := by
    have hOriginal : (originalOfResolution (X := X)).d i j = 0 :=
      zeroDifferentialFunctor_obj_d (c := ComplexShape.down ℤ) (fun _ : ℤ => X) i j
    have hRow : ((bicomplexOfResolution R).flip.X 0).d i j = 0 := by
      rw [HomologicalComplex₂.flip_X_d,
        zeroDifferentialFunctor_obj_d (c := ComplexShape.down ℤ)
          (fun _ : ℤ => columnOfResolution R) i j,
        HomologicalComplex.zero_f]
      rfl
    rw [hOriginal, hRow, comp_zero, zero_comp]

private theorem augmentationOfResolution_vertical_zero :
    (bicomplexOfResolution R).flip.d 1 0 ≫ augmentationOfResolution R = 0 := by
  ext p
  have hπ : R.complex.d 1 0 ≫ R.π.f 0 = 0 := by
    simpa only [HomologicalComplex.single_obj_d, comp_zero] using (R.π.comm 1 0).symm
  change (columnOfResolution R).d 1 0 ≫
    ((R.complex.extendXIso ComplexShape.embeddingDownNatToInt
      (i := 0) (i' := 0) rfl).hom ≫ R.π.f 0) = 0
  rw [R.complex.extend_d_eq ComplexShape.embeddingDownNatToInt
    (i := 1) (i' := 1) (j := 0) (j' := 0) rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hπ, comp_zero]

private def boundaryAugmentationOfResolution (p : ℤ) :
    hBoundaries (bicomplexOfResolution R) p ⟶
      (ChainComplex.single₀ C).obj ((originalOfResolution (X := X)).boundaries p) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨boundariesMap (augmentationOfResolution R) p, by
      have hD : (hBoundaries (bicomplexOfResolution R) p).d 1 0 =
          boundariesMap ((bicomplexOfResolution R).flip.d 1 0) p :=
        ChainComplex.of_d
          (fun q : ℕ => ((bicomplexOfResolution R).flip.X (q : ℤ)).boundaries p)
          (fun q : ℕ => boundariesMap
            ((bicomplexOfResolution R).flip.d ((q + 1 : ℕ) : ℤ) (q : ℤ)) p) 0
      rw [hD]
      exact (boundariesMap_comp ((bicomplexOfResolution R).flip.d 1 0)
        (augmentationOfResolution R) p).symm.trans
          ((congrArg (fun f => boundariesMap f p)
            (augmentationOfResolution_vertical_zero R)).trans
              (boundariesMap_zero _ _ p))⟩

private def homologyAugmentationOfResolution (p : ℤ) :
    hHomologyCx (bicomplexOfResolution R) p ⟶
      (ChainComplex.single₀ C).obj ((originalOfResolution (X := X)).homology p) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨homologyMap (augmentationOfResolution R) p, by
      change homologyMap ((bicomplexOfResolution R).flip.d 1 0) p ≫
        homologyMap (augmentationOfResolution R) p = 0
      rw [← homologyMap_comp, augmentationOfResolution_vertical_zero,
        homologyMap_zero]⟩

private theorem homologyAugmentationOfResolution_f_zero (p : ℤ) :
    (homologyAugmentationOfResolution R p).f 0 = homologyMap (augmentationOfResolution R) p :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

private def zeroHomologyIso (K : ChainComplex C ℤ) (p : ℤ)
    (hf : (K.sc p).f = 0) (hg : (K.sc p).g = 0) : K.homology p ≅ K.X p :=
  (ShortComplex.HomologyData.ofZeros (K.sc p) hf hg).left.homologyIso

private theorem zeroHomology_map {K L : ChainComplex C ℤ} (f : K ⟶ L) (p : ℤ)
    (hfK : (K.sc p).f = 0) (hgK : (K.sc p).g = 0)
    (hfL : (L.sc p).f = 0) (hgL : (L.sc p).g = 0) :
    homologyMap f p = (zeroHomologyIso K p hfK hgK).hom ≫ f.f p ≫
      (zeroHomologyIso L p hfL hgL).inv :=
  (ShortComplex.HomologyMapData.ofZeros
    ((shortComplexFunctor C (ComplexShape.down ℤ) p).map f)
      hfK hgK hfL hgL).left.homologyMap_eq

private theorem zeroBoundaries (K : ChainComplex C ℤ) (p : ℤ)
    (hf : (K.sc p).f = 0) : IsZero (K.boundaries p) := by
  letI : IsIso (K.homologyπ p) := (K.sc p).isIso_homologyπ hf
  rw [IsZero.iff_id_eq_zero]
  apply (cancel_mono (kernel.ι (K.homologyπ p))).1
  apply (cancel_mono (K.homologyπ p)).1
  simp only [Category.assoc, kernel.condition, comp_zero, zero_comp]

private abbrev rowHomologyIsoOfResolution (q p : ℤ) :
    ((bicomplexOfResolution R).flip.X q).homology p ≅ (columnOfResolution R).X q :=
  zeroHomologyIso _ p rfl rfl

private def homologyIntIsoOfResolution (p : ℤ) :
    (bicomplexOfResolution R).flip.verticalHomologyComplexOfShapes p ≅
      columnOfResolution R :=
  HomologicalComplex.Hom.isoOfComponents (fun q => rowHomologyIsoOfResolution R q p) (by
    intro i j _
    change (rowHomologyIsoOfResolution R i p).hom ≫ (columnOfResolution R).d i j =
      homologyMap ((bicomplexOfResolution R).flip.d i j) p ≫
        (rowHomologyIsoOfResolution R j p).hom
    let eᵢ := rowHomologyIsoOfResolution R i p
    let eⱼ := rowHomologyIsoOfResolution R j p
    let f := (bicomplexOfResolution R).flip.d i j
    have hd : homologyMap f p = (eᵢ.hom ≫ f.f p) ≫ eⱼ.inv :=
      (zeroHomology_map f p rfl rfl rfl rfl).trans
        (Category.assoc eᵢ.hom (f.f p) eⱼ.inv).symm
    change eᵢ.hom ≫ f.f p = homologyMap f p ≫ eⱼ.hom
    exact ((Iso.eq_comp_inv eⱼ).1 hd).symm)

private def restrictionColumnIsoOfResolution :
    (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).obj
      (columnOfResolution R) ≅ R.complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => R.complex.extendXIso ComplexShape.embeddingDownNatToInt
      (i := n) (i' := (n : ℤ)) rfl) (by
      intro i j _
      change (R.complex.extendXIso ComplexShape.embeddingDownNatToInt
          (i := i) (i' := (i : ℤ)) rfl).hom ≫
          R.complex.d i j = (columnOfResolution R).d (i : ℤ) (j : ℤ) ≫
            (R.complex.extendXIso ComplexShape.embeddingDownNatToInt
              (i := j) (i' := (j : ℤ)) rfl).hom
      have hd := R.complex.extend_d_eq ComplexShape.embeddingDownNatToInt
        (i := i) (i' := (i : ℤ)) (j := j) (j' := (j : ℤ)) rfl rfl
      have hd' := hd.trans (Category.assoc
        (R.complex.extendXIso ComplexShape.embeddingDownNatToInt
          (i := i) (i' := (i : ℤ)) rfl).hom (R.complex.d i j)
        (R.complex.extendXIso ComplexShape.embeddingDownNatToInt
          (i := j) (i' := (j : ℤ)) rfl).inv).symm
      exact ((Iso.eq_comp_inv (R.complex.extendXIso ComplexShape.embeddingDownNatToInt
        (i := j) (i' := (j : ℤ)) rfl)).1 hd').symm)

private def homologyNatIsoOfResolution (p : ℤ) :
    hHomologyCx (bicomplexOfResolution R) p ≅ R.complex :=
  (ComplexShape.embeddingDownNatToInt.restrictionFunctor C).mapIso
      (homologyIntIsoOfResolution R p) ≪≫ restrictionColumnIsoOfResolution R

private def originalHomologyIsoOfResolution (p : ℤ) :
    (originalOfResolution (X := X)).homology p ≅ X :=
  zeroHomologyIso _ p rfl rfl

private theorem homologyAugmentationOfResolution_eq (p : ℤ) :
    homologyAugmentationOfResolution R p =
      (homologyNatIsoOfResolution R p).hom ≫ R.π ≫
        (ChainComplex.single₀ C).map (originalHomologyIsoOfResolution (X := X) p).inv := by
  apply (ChainComplex.toSingle₀Equiv _ _).injective
  apply Subtype.ext
  simp only [ChainComplex.toSingle₀Equiv_apply_coe, HomologicalComplex.comp_f]
  rw [homologyAugmentationOfResolution_f_zero, ChainComplex.single₀_map_f_zero]
  change homologyMap (augmentationOfResolution R) p =
    (homologyNatIsoOfResolution R p).hom.f 0 ≫ R.π.f 0 ≫
      (originalHomologyIsoOfResolution (X := X) p).inv
  rw [zeroHomology_map _ p rfl rfl rfl rfl]
  let a := rowHomologyIsoOfResolution R 0 p
  let e : (columnOfResolution R).X 0 ≅ R.complex.X 0 :=
    R.complex.extendXIso ComplexShape.embeddingDownNatToInt
      (i := 0) (i' := (0 : ℤ)) rfl
  let π₀ : R.complex.X 0 ⟶ X := R.π.f 0
  let b := originalHomologyIsoOfResolution (X := X) p
  change a.hom ≫ ((e.hom ≫ π₀) ≫ b.inv) = (a.hom ≫ e.hom) ≫ π₀ ≫ b.inv
  exact (congrArg (fun f => a.hom ≫ f) (Category.assoc e.hom π₀ b.inv)).trans
    (Category.assoc a.hom e.hom (π₀ ≫ b.inv)).symm

private theorem homologyAugmentationOfResolution_quasiIso (p : ℤ) :
    QuasiIso (homologyAugmentationOfResolution R p) := by
  letI : QuasiIso R.π := R.quasiIso
  rw [homologyAugmentationOfResolution_eq]
  infer_instance

private def boundaryResolutionOfResolution (hP : ∀ Y : C, Projective Y) (p : ℤ) :
    ProjectiveResolution ((originalOfResolution (X := X)).boundaries p) where
  complex := hBoundaries (bicomplexOfResolution R) p
  projective n := hP _
  π := boundaryAugmentationOfResolution R p
  quasiIso := by
    letI : ∀ n : ℕ, IsIso ((boundaryAugmentationOfResolution R p).f n) := fun n => by
      have hs : IsZero ((hBoundaries (bicomplexOfResolution R) p).X n) :=
        zeroBoundaries ((bicomplexOfResolution R).flip.X (n : ℤ)) p rfl
      have ht : IsZero (((ChainComplex.single₀ C).obj
          ((originalOfResolution (X := X)).boundaries p)).X n) :=
        (HomologicalComplex.eval C (ComplexShape.down ℕ) n).map_isZero
          ((ChainComplex.single₀ C).map_isZero
            (zeroBoundaries (originalOfResolution (X := X)) p rfl))
      exact hs.isIso ht _
    letI : IsIso (boundaryAugmentationOfResolution R p) :=
      HomologicalComplex.Hom.isIso_of_components _
    exact quasiIso_of_isIso _

private def homologyResolutionOfResolution (hP : ∀ Y : C, Projective Y) (p : ℤ) :
    ProjectiveResolution ((originalOfResolution (X := X)).homology p) where
  complex := hHomologyCx (bicomplexOfResolution R) p
  projective n := hP _
  π := homologyAugmentationOfResolution R p
  quasiIso := homologyAugmentationOfResolution_quasiIso R p

private abbrev modelOfResolution (hP : ∀ Y : C, Projective Y) (hX : ¬ IsZero X) :
    CartanEilenbergResolutionInt (originalOfResolution (X := X)) where
  bicomplex := bicomplexOfResolution R
  vanishes p q hq := R.complex.isZero_extend_X ComplexShape.embeddingDownNatToInt q
    ((ComplexShape.notMem_range_embeddingDownNatToInt_iff q).2 hq)
  col_zero p hp q := False.elim (hX hp)
  projective p q := hP _
  aug := augmentationOfResolution R
  aug_vertical_zero p := HomologicalComplex.congr_hom
    (augmentationOfResolution_vertical_zero R) p
  boundariesAug := boundaryAugmentationOfResolution R
  homologyAug := homologyAugmentationOfResolution R
  boundaries_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  homology_aug_zero p := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  boundaries_resolution p := ⟨boundaryResolutionOfResolution R hP p, rfl, rfl⟩
  homology_resolution p := ⟨homologyResolutionOfResolution R hP p, rfl, rfl⟩

private theorem homologyNatIsoOfResolution_hom_f (p : ℤ) (n : ℕ) :
    (homologyNatIsoOfResolution R p).hom.f n =
      (rowHomologyIsoOfResolution R (n : ℤ) p).hom ≫
        (R.complex.extendXIso ComplexShape.embeddingDownNatToInt
          (i := n) (i' := (n : ℤ)) rfl).hom := rfl

private abbrev selectedResolutionIsoOfModel
    (hP : ∀ Y : C, Projective Y) (hX : ¬ IsZero X) (p : ℤ) :
    ((modelOfResolution R hP hX).homologyResolution p).complex ≅ R.complex :=
  eqToIso ((modelOfResolution R hP hX).homologyResolution_complex p) ≪≫
    homologyNatIsoOfResolution R p

private def originalMapOfResolution {Y : C} (f : X ⟶ Y) :
    originalOfResolution (X := X) ⟶ originalOfResolution (X := Y) where
  f _ := f
  comm' i j _ := by
    simp [originalOfResolution, zeroDifferentialFunctor]

private def bicomplexMapOfResolution {Y : C} (S : ProjectiveResolution Y)
    (φ : R.complex ⟶ S.complex) : bicomplexOfResolution R ⟶ bicomplexOfResolution S where
  f _ := HomologicalComplex.extendMap φ ComplexShape.embeddingDownNatToInt
  comm' i j _ := by
    simp [bicomplexOfResolution, zeroDifferentialFunctor]

private theorem mapOfResolution_augmentation_square {Y : C}
    (S : ProjectiveResolution Y) (φ : R.complex ⟶ S.complex) (f : X ⟶ Y)
    (hφ : φ ≫ S.π = R.π ≫ (ChainComplex.single₀ C).map f) :
    colZeroMap (bicomplexMapOfResolution R S φ) ≫ augmentationOfResolution S =
      augmentationOfResolution R ≫ originalMapOfResolution f := by
  apply HomologicalComplex.hom_ext
  intro p
  have h0 : φ.f 0 ≫ S.π.f 0 = R.π.f 0 ≫ f := by
    have h := HomologicalComplex.congr_hom hφ 0
    change φ.f 0 ≫ S.π.f 0 = R.π.f 0 ≫ ((ChainComplex.single₀ C).map f).f 0 at h
    rw [ChainComplex.single₀_map_f_zero] at h
    exact h
  change (HomologicalComplex.extendMap φ ComplexShape.embeddingDownNatToInt).f 0 ≫
      ((S.complex.extendXIso ComplexShape.embeddingDownNatToInt
        (i := 0) (i' := (0 : ℤ)) rfl).hom ≫ S.π.f 0) =
    ((R.complex.extendXIso ComplexShape.embeddingDownNatToInt
      (i := 0) (i' := (0 : ℤ)) rfl).hom ≫ R.π.f 0) ≫ f
  rw [HomologicalComplex.extendMap_f φ ComplexShape.embeddingDownNatToInt
    (i := 0) (i' := (0 : ℤ)) rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [h0]
  exact (Category.assoc (R.complex.extendXIso ComplexShape.embeddingDownNatToInt
    (i := 0) (i' := (0 : ℤ)) rfl).hom (R.π.f 0) f).symm

private theorem homologyNatIsoOfResolution_naturality {Y : C}
    (S : ProjectiveResolution Y) (φ : R.complex ⟶ S.complex)
    (hP : ∀ Z : C, Projective Z) (hX : ¬ IsZero X) (hY : ¬ IsZero Y) (p : ℤ) :
    (modelOfResolution R hP hX).homologyComplexMap (modelOfResolution S hP hY)
        (bicomplexMapOfResolution R S φ) p ≫ (homologyNatIsoOfResolution S p).hom =
      (homologyNatIsoOfResolution R p).hom ≫ φ := by
  apply HomologicalComplex.hom_ext
  intro n
  simp only [HomologicalComplex.comp_f,
    homologyNatIsoOfResolution_hom_f, homologyNatIsoOfResolution_hom_f]
  let ψ : (bicomplexOfResolution R).flip ⟶ (bicomplexOfResolution S).flip :=
    (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℤ)
      (ComplexShape.down ℤ)).map (bicomplexMapOfResolution R S φ)
  change homologyMap (ψ.f (n : ℤ)) p ≫
      ((rowHomologyIsoOfResolution S (n : ℤ) p).hom ≫
        (S.complex.extendXIso ComplexShape.embeddingDownNatToInt
          (i := n) (i' := (n : ℤ)) rfl).hom) =
    ((rowHomologyIsoOfResolution R (n : ℤ) p).hom ≫
      (R.complex.extendXIso ComplexShape.embeddingDownNatToInt
        (i := n) (i' := (n : ℤ)) rfl).hom) ≫ φ.f n
  let eR := rowHomologyIsoOfResolution R (n : ℤ) p
  let eS := rowHomologyIsoOfResolution S (n : ℤ) p
  let u := R.complex.extendXIso ComplexShape.embeddingDownNatToInt
    (i := n) (i' := (n : ℤ)) rfl
  let v := S.complex.extendXIso ComplexShape.embeddingDownNatToInt
    (i := n) (i' := (n : ℤ)) rfl
  have hd : homologyMap (ψ.f (n : ℤ)) p =
      (eR.hom ≫ (ψ.f (n : ℤ)).f p) ≫ eS.inv :=
    (zeroHomology_map (ψ.f (n : ℤ)) p rfl rfl rfl rfl).trans
      (Category.assoc eR.hom ((ψ.f (n : ℤ)).f p) eS.inv).symm
  have hn := (Iso.eq_comp_inv eS).1 hd
  have hφn : (ψ.f (n : ℤ)).f p ≫ v.hom = u.hom ≫ φ.f n := by
    have hm : (ψ.f (n : ℤ)).f p = (u.hom ≫ φ.f n) ≫ v.inv :=
      (HomologicalComplex.extendMap_f φ ComplexShape.embeddingDownNatToInt
        (i := n) (i' := (n : ℤ)) rfl).trans
          (Category.assoc u.hom (φ.f n) v.inv).symm
    exact (Iso.eq_comp_inv v).1 hm
  change homologyMap (ψ.f (n : ℤ)) p ≫ (eS.hom ≫ v.hom) =
    (eR.hom ≫ u.hom) ≫ φ.f n
  calc
    _ = (homologyMap (ψ.f (n : ℤ)) p ≫ eS.hom) ≫ v.hom :=
      (Category.assoc _ _ _).symm
    _ = (eR.hom ≫ (ψ.f (n : ℤ)).f p) ≫ v.hom :=
      congrArg (fun f => f ≫ v.hom) hn
    _ = eR.hom ≫ ((ψ.f (n : ℤ)).f p ≫ v.hom) := Category.assoc _ _ _
    _ = eR.hom ≫ (u.hom ≫ φ.f n) := congrArg (fun f => eR.hom ≫ f) hφn
    _ = (eR.hom ≫ u.hom) ≫ φ.f n := (Category.assoc _ _ _).symm

private theorem selectedResolutionMap_decode {Y : C}
    (S : ProjectiveResolution Y) (φ : R.complex ⟶ S.complex)
    (hP : ∀ Z : C, Projective Z) (hX : ¬ IsZero X) (hY : ¬ IsZero Y) (p : ℤ) :
    (selectedResolutionIsoOfModel R hP hX p).inv ≫
        (modelOfResolution R hP hX).homologyResolutionMap (modelOfResolution S hP hY)
          (bicomplexMapOfResolution R S φ) p ≫
        (selectedResolutionIsoOfModel S hP hY p).hom = φ := by
  let a := eqToIso ((modelOfResolution R hP hX).homologyResolution_complex p)
  let b := eqToIso ((modelOfResolution S hP hY).homologyResolution_complex p)
  let g := (modelOfResolution R hP hX).homologyComplexMap (modelOfResolution S hP hY)
    (bicomplexMapOfResolution R S φ) p
  change ((homologyNatIsoOfResolution R p).inv ≫ a.inv) ≫
      (a.hom ≫ g ≫ b.inv) ≫ (b.hom ≫ (homologyNatIsoOfResolution S p).hom) = φ
  simpa only [g, Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun k => (homologyNatIsoOfResolution R p).inv ≫ k)
      (homologyNatIsoOfResolution_naturality R S φ hP hX hY p)

end ActualCEData

private theorem rational_not_isZero : ¬ IsZero V := by
  intro h
  have h1 := congrArg (fun f : V ⟶ V => f.hom (1 : ℚ)) (h.eq_of_src (𝟙 V) 0)
  norm_num at h1

private theorem rationalPair_not_isZero : ¬ IsZero W := by
  intro h
  have h1 := congrArg (fun f : W ⟶ W => (f.hom (1, 0)).1) (h.eq_of_src (𝟙 W) 0)
  norm_num at h1

private abbrev rationalModel : CartanEilenbergResolutionInt (originalOfResolution (X := V)) :=
  modelOfResolution rationalResolution rational_projective rational_not_isZero

private def rationalCellIso (p : ℤ) (n : ℕ) :
    ((rationalModel.bicomplex.X p).X (n : ℤ)) ≅ rationalResolution.complex.X n :=
  rationalResolution.complex.extendXIso ComplexShape.embeddingDownNatToInt rfl

private def rationalRawRowIso (p : ℤ) (n : ℕ) :
    (rationalModel.bicomplex.flip.verticalHomologyComplexOfShapes p).X (n : ℤ) ≅
      rationalResolution.complex.X n :=
  rowHomologyIsoOfResolution rationalResolution (n : ℤ) p ≪≫ rationalCellIso p n

private abbrev rationalSignedRow := signedVerticalHomologyComplex
  (((((𝟭 M).mapHomologicalComplex (ComplexShape.down ℤ)).mapHomologicalComplex
    (ComplexShape.down ℤ))).obj rationalModel.bicomplex.flip) (-7)

private def rationalSignedComparison :=
  rationalModel.signedRowHomologyComplexIsoInt (𝟭 M) (-7)

private theorem identity_mapHomologyIso_hom (S : ShortComplex M) :
    (S.mapHomologyIso (𝟭 M)).hom = 𝟙 S.homology := by
  have hc : (S.mapCyclesIso (𝟭 M)).hom = 𝟙 S.cycles := by
    apply (cancel_mono S.iCycles).1
    simpa only [ShortComplex.map_id, Functor.id_map, Category.id_comp] using
      S.mapCyclesIso_hom_iCycles (𝟭 M)
  apply (cancel_epi S.homologyπ).1
  simpa only [ShortComplex.map_id, hc, Functor.id_map, Category.id_comp, Category.comp_id] using
    S.homologyπ_comp_mapHomologyIso_hom (𝟭 M)

private theorem rationalUnsignedDifferential_decode (p : ℤ) :
    (rationalRawRowIso p 1).inv ≫
        (rationalModel.bicomplex.flip.verticalHomologyComplexOfShapes p).d 1 0 ≫
        (rationalRawRowIso p 0).hom = (pairRow V).f := by
  have h := (homologyNatIsoOfResolution rationalResolution p).hom.comm 1 0
  change (rationalRawRowIso p 1).hom ≫ rationalResolution.complex.d 1 0 =
    (rationalModel.bicomplex.flip.verticalHomologyComplexOfShapes p).d 1 0 ≫
      (rationalRawRowIso p 0).hom at h
  rw [← h, Iso.inv_hom_id_assoc]
  exact rowComplex_d_one_zero (pairRow V)

private theorem rationalSignedDifferential_decode :
    (rationalRawRowIso (-7) 1).inv ≫ rationalSignedRow.d 1 0 ≫
        (rationalRawRowIso (-7) 0).hom = (-1 : ℤˣ) • (pairRow V).f := by
  change (rationalRawRowIso (-7) 1).inv ≫
      ((-7 : ℤ).negOnePow •
        (rationalModel.bicomplex.flip.verticalHomologyComplexOfShapes (-7)).d 1 0) ≫
      (rationalRawRowIso (-7) 0).hom = (-1 : ℤˣ) • (pairRow V).f
  have hs : (-7 : ℤ).negOnePow = (-1 : ℤˣ) := by norm_num [Int.negOnePow_def]
  rw [hs, Linear.units_smul_comp, Linear.comp_units_smul]
  rw [rationalUnsignedDifferential_decode]

private theorem rationalSignedComparison_decode :
    (rationalRawRowIso (-7) 1).inv ≫ rationalSignedComparison.hom.f 1 ≫
        (rationalRawRowIso (-7) 1).hom = (-1 : ℤˣ) • 𝟙 V := by
  change (rationalRawRowIso (-7) 1).inv ≫
      (signedVerticalHomologyComplexIso rationalModel.bicomplex.flip (-7) ≪≫
        verticalHomologyComplexMapFunctorIso rationalModel.bicomplex.flip (-7)
          rationalModel.rowSplitting (𝟭 M)).hom.f 1 ≫
      (rationalRawRowIso (-7) 1).hom = (-1 : ℤˣ) • 𝟙 V
  rw [Iso.trans_hom, HomologicalComplex.comp_f,
    signedVerticalHomologyComplexIso_hom_f, verticalHomologyComplexMapFunctorIso_hom_f]
  have hm : ((rationalModel.rowSplitting 1).mapHomologyIso (𝟭 M) (-7)).hom =
      𝟙 ((rationalModel.bicomplex.flip.X 1).homology (-7)) := by
    change (((rationalModel.bicomplex.flip.X 1).sc (-7)).mapHomologyIso (𝟭 M)).hom = _
    exact identity_mapHomologyIso_hom _
  rw [hm]
  have hs : ((1 : ℤ) * (-7)).negOnePow = (-1 : ℤˣ) := by
    norm_num [Int.negOnePow_def]
  rw [hs]
  let H := (rationalModel.bicomplex.flip.X 1).homology (-7)
  let e : H ≅ V := rationalRawRowIso (-7) 1
  let s : ℤˣ := -1
  change e.inv ≫ ((s • 𝟙 H) ≫ 𝟙 H) ≫ e.hom = s • 𝟙 V
  rw [show (s • 𝟙 H) ≫ 𝟙 H = s • 𝟙 H from Category.comp_id _]
  calc
    _ = e.inv ≫ (s • (𝟙 H ≫ e.hom)) :=
      congrArg (fun f => e.inv ≫ f) (Linear.units_smul_comp s (𝟙 H) e.hom)
    _ = e.inv ≫ (s • e.hom) :=
      congrArg (fun f => e.inv ≫ (s • f)) (Category.id_comp e.hom)
    _ = s • (e.inv ≫ e.hom) := Linear.comp_units_smul e.inv s e.hom
    _ = s • 𝟙 V := congrArg (fun f => s • f) e.inv_hom_id

example : ((rationalRawRowIso (-7) 1).inv ≫ rationalSignedRow.d 1 0 ≫
    (rationalRawRowIso (-7) 0).hom).hom (1 : ℚ) = (0, -1) := by
  rw [rationalSignedDifferential_decode]
  rw [Units.smul_def]
  change ((-1 : ℤ) • (pairRow V).f).hom (1 : ℚ) = (0, -1)
  rw [neg_one_zsmul, ModuleCat.hom_neg]
  rfl

example : ((rationalRawRowIso (-7) 1).inv ≫ rationalSignedComparison.hom.f 1 ≫
    (rationalRawRowIso (-7) 1).hom).hom (1 : ℚ) = (-1 : ℚ) := by
  rw [rationalSignedComparison_decode]
  rw [Units.smul_def]
  change ((-1 : ℤ) • (𝟙 V)).hom (1 : ℚ) = (-1 : ℚ)
  rw [neg_one_zsmul, ModuleCat.hom_neg, ModuleCat.hom_id]
  rfl

private def rationalSumInputOne : V ⟶ rationalModel.totalComplex.X (-6) :=
  (rationalCellIso (-7) 1).inv ≫
    rationalModel.bicomplex.ιTotal (ComplexShape.down ℤ) (-7) 1 (-6) (by norm_num)

private def rationalSumInputZero : W ⟶ rationalModel.totalComplex.X (-7) :=
  (rationalCellIso (-7) 0).inv ≫
    rationalModel.bicomplex.ιTotal (ComplexShape.down ℤ) (-7) 0 (-7) (by simp)

private def rationalCellOneIso : ((rationalModel.bicomplex.X (-7)).X (1 : ℤ)) ≅ V :=
  rationalCellIso (-7) 1

private def rationalSumDetectorOne : rationalModel.totalComplex.X (-6) ⟶ V :=
  rationalModel.bicomplex.totalDesc (A := V) (c₁₂ := ComplexShape.down ℤ) (fun p q _ =>
    if hp : p = -7 then if hq : q = 1 then
      (rationalModel.bicomplex.XXIsoOfEq _ _ _ hp hq).hom ≫
        rationalCellOneIso.hom
    else 0 else 0)

private theorem rationalSumInputOne_detector :
    rationalSumInputOne ≫ rationalSumDetectorOne = 𝟙 V := by
  have hd : rationalModel.bicomplex.ιTotal (ComplexShape.down ℤ)
        (-7) 1 (-6) (by norm_num) ≫ rationalSumDetectorOne =
      rationalCellOneIso.hom := by
    unfold rationalSumDetectorOne
    have h := rationalModel.bicomplex.ι_totalDesc (A := V)
        (c₁₂ := ComplexShape.down ℤ) (i₁₂ := -6)
        (fun p q _ => if hp : p = -7 then if hq : q = 1 then
          (rationalModel.bicomplex.XXIsoOfEq _ _ _ hp hq).hom ≫
            rationalCellOneIso.hom else 0 else 0)
        (-7) 1 (by norm_num)
    exact h.trans (by
      rw [dite_eq_left rfl, dite_eq_left rfl, HomologicalComplex₂.XXIsoOfEq_rfl, Iso.refl_hom]
      exact Category.id_comp _)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun f => rationalCellOneIso.inv ≫ f) hd).trans
      rationalCellOneIso.inv_hom_id)

example : rationalSumInputOne ≠ 0 := by
  intro h
  have hi := rationalSumInputOne_detector
  rw [h, zero_comp] at hi
  have h1 := congrArg (fun f : V ⟶ V => f.hom (1 : ℚ)) hi
  norm_num at h1

example : (rationalSumInputOne ≫ rationalModel.totalAugmentation.f (-6)).hom
    (1 : ℚ) = (0 : ℚ) := by
  have h : rationalSumInputOne ≫ rationalModel.totalAugmentation.f (-6) = 0 :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun f => (rationalCellIso (-7) 1).inv ≫ f)
        (rationalModel.ιTotal_totalAugmentation_ne_zero (-7) 1 (by norm_num))).trans
          (comp_zero : (rationalCellIso (-7) 1).inv ≫ 0 = 0))
  rw [h]
  rfl

example : (rationalSumInputZero ≫ rationalModel.totalAugmentation.f (-7)).hom
    (1, 0) = (1 : ℚ) := by
  have h : rationalSumInputZero ≫ rationalModel.totalAugmentation.f (-7) =
      rationalResolution.π.f 0 :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun f => (rationalCellIso (-7) 0).inv ≫ f)
        (rationalModel.ιTotal_totalAugmentation_zero (-7))).trans
          (Iso.inv_hom_id_assoc _ _))
  rw [h, rowAugmentation_f_zero]
  rfl

private abbrev D := Mᵒᵖᵒᵖ

private theorem opposite_projective (Y : D) : Projective Y :=
  (CategoryTheory.Injective.injective_iff_projective_op (J := Y.unop)).1
    ((CategoryTheory.Injective.projective_iff_injective_op (P := Y.unop.unop)).1
      (rational_projective Y.unop.unop))

private abbrev oppositeRationalResolution : ProjectiveResolution (pairRow V).op.op.X₃ := by
  letI : Projective (pairRow V).op.op.X₁ := opposite_projective _
  letI : Projective (pairRow V).op.op.X₂ := opposite_projective _
  exact rowResolution (pairRow V).op.op (pairRow_shortExact V).op.op

private abbrev oppositePairResolution : ProjectiveResolution (pairRow W).op.op.X₃ := by
  letI : Projective (pairRow W).op.op.X₁ := opposite_projective _
  letI : Projective (pairRow W).op.op.X₂ := opposite_projective _
  exact rowResolution (pairRow W).op.op (pairRow_shortExact W).op.op

private abbrev oppositeRationalModel :
    CartanEilenbergResolutionInt (originalOfResolution (X := (pairRow V).op.op.X₃)) :=
  modelOfResolution oppositeRationalResolution
    opposite_projective
    (by intro h; exact rational_not_isZero h.unop.unop)

private abbrev oppositePairModel :
    CartanEilenbergResolutionInt (originalOfResolution (X := (pairRow W).op.op.X₃)) :=
  modelOfResolution oppositePairResolution
    opposite_projective
    (by intro h; exact rationalPair_not_isZero h.unop.unop)

private abbrev oppositeOriginal : CochainComplex Mᵒᵖ ℤ :=
  (originalOfResolution (X := (pairRow V).op.op.X₃)).unop

private abbrev actualInjectiveModel :
    CochainComplex.InjectiveCartanEilenbergResolutionInt oppositeOriginal :=
  oppositeRationalModel

private abbrev oppositeCellIso (p : ℤ) (n : ℕ) :
    ((oppositeRationalModel.bicomplex.X p).X (n : ℤ)) ≅
      oppositeRationalResolution.complex.X n :=
  oppositeRationalResolution.complex.extendXIso ComplexShape.embeddingDownNatToInt rfl

private def productProjectionZeroDecode : W ⟶ V :=
  (oppositeCellIso (-7) 0).inv.unop.unop ≫
    (actualInjectiveModel.productTotalAugmentation.f (-7) ≫
      actualInjectiveModel.πTotal (-7) 0 (-7) (by simp)).unop

private def productProjectionOneDecode : V ⟶ V :=
  (oppositeCellIso (-7) 1).inv.unop.unop ≫
    (actualInjectiveModel.productTotalAugmentation.f (-6) ≫
      actualInjectiveModel.πTotal (-7) 1 (-6) (by norm_num)).unop

private theorem productProjectionZero_decode : productProjectionZeroDecode = (pairRow V).g := by
  unfold productProjectionZeroDecode
  rw [actualInjectiveModel.productTotalAugmentation_πTotal_zero]
  have h : (oppositeCellIso (-7) 0).inv ≫ oppositeRationalModel.aug.f (-7) =
      oppositeRationalResolution.π.f 0 := by
    change (oppositeCellIso (-7) 0).inv ≫
      ((oppositeCellIso (-7) 0).hom ≫ oppositeRationalResolution.π.f 0) = _
    exact Iso.inv_hom_id_assoc _ _
  have hπ : oppositeRationalResolution.π.f 0 = (pairRow V).op.op.g :=
    rowAugmentation_f_zero (pairRow V).op.op
  have hu := congrArg
    (fun f : Opposite.op (Opposite.op W) ⟶ Opposite.op (Opposite.op V) => f.unop.unop)
    (h.trans hπ)
  change (oppositeCellIso (-7) 0).inv.unop.unop ≫
    (oppositeRationalModel.aug.f (-7)).unop.unop = (pairRow V).g at hu
  exact hu

private theorem productProjectionOne_decode : productProjectionOneDecode = 0 := by
  unfold productProjectionOneDecode
  have h : actualInjectiveModel.productTotalAugmentation.f (-6) ≫
      actualInjectiveModel.πTotal (-7) 1 (-6) (by norm_num) = 0 :=
    actualInjectiveModel.productTotalAugmentation_πTotal_ne_zero (-7) 1 (by norm_num)
  rw [h]
  rw [CategoryTheory.Limits.unop_zero]
  exact CategoryTheory.Limits.comp_zero

example : productProjectionZeroDecode.hom (1, 0) = (1 : ℚ) := by
  rw [productProjectionZero_decode]
  rfl

example : productProjectionOneDecode.hom (1 : ℚ) = (0 : ℚ) := by
  rw [productProjectionOne_decode]
  rfl

private def coefficientInclusion : V ⟶ W :=
  ModuleCat.ofHom (LinearMap.inl ℚ ℚ ℚ)

private def oppositeCoefficientRowMap : (pairRow V).op.op ⟶ (pairRow W).op.op :=
  ShortComplex.opMap (ShortComplex.opMap (pairRowMap coefficientInclusion))

private def oppositeResolutionMap :
    oppositeRationalResolution.complex ⟶ oppositePairResolution.complex :=
  rowMap oppositeCoefficientRowMap

private def oppositeOriginalMap :
    originalOfResolution (X := (pairRow V).op.op.X₃) ⟶
      originalOfResolution (X := (pairRow W).op.op.X₃) :=
  originalMapOfResolution oppositeCoefficientRowMap.τ₃

private def oppositeBicomplexMap :
    oppositeRationalModel.bicomplex ⟶ oppositePairModel.bicomplex :=
  bicomplexMapOfResolution oppositeRationalResolution oppositePairResolution oppositeResolutionMap

private theorem oppositeAugmentation_square :
    colZeroMap oppositeBicomplexMap ≫ oppositePairModel.aug =
      oppositeRationalModel.aug ≫ oppositeOriginalMap :=
  mapOfResolution_augmentation_square oppositeRationalResolution oppositePairResolution
    oppositeResolutionMap oppositeCoefficientRowMap.τ₃
      (rowMap_augmentation oppositeCoefficientRowMap)

/-- The actual native injective map reverses the two distinct coefficient resolutions. -/
private abbrev actualInjectiveResolutionHom :
    InjectiveResolution.Hom (oppositePairModel.homologyInjectiveResolution (-7))
      (oppositeRationalModel.homologyInjectiveResolution (-7))
      (homologyMap oppositeOriginalMap (-7)).unop :=
  oppositeRationalModel.homologyInjectiveResolutionHom oppositePairModel
    oppositeOriginalMap oppositeBicomplexMap oppositeAugmentation_square (-7)

private abbrev oppositeSelectedSourceZeroIso :
    (oppositeRationalModel.homologyResolution (-7)).complex.X 0 ≅
      oppositeRationalResolution.complex.X 0 :=
  (HomologicalComplex.eval D (ComplexShape.down ℕ) 0).mapIso
    (selectedResolutionIsoOfModel oppositeRationalResolution
      opposite_projective
      (by intro h; exact rational_not_isZero h.unop.unop) (-7))

private abbrev oppositeSelectedTargetZeroIso :
    (oppositePairModel.homologyResolution (-7)).complex.X 0 ≅
      oppositePairResolution.complex.X 0 :=
  (HomologicalComplex.eval D (ComplexShape.down ℕ) 0).mapIso
    (selectedResolutionIsoOfModel oppositePairResolution
      opposite_projective
      (by intro h; exact rationalPair_not_isZero h.unop.unop) (-7))

private abbrev actualInjectiveHomDecode : W ⟶ ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ)) :=
  oppositeSelectedSourceZeroIso.inv.unop.unop ≫ (actualInjectiveResolutionHom.hom.f 0).unop ≫
    oppositeSelectedTargetZeroIso.hom.unop.unop

private theorem actualInjectiveHom_decode :
    actualInjectiveHomDecode = (pairRowMap coefficientInclusion).τ₂ := by
  have h := selectedResolutionMap_decode oppositeRationalResolution oppositePairResolution
    oppositeResolutionMap
    opposite_projective
    (by intro hz; exact rational_not_isZero hz.unop.unop)
    (by intro hz; exact rationalPair_not_isZero hz.unop.unop) (-7)
  have h0 := HomologicalComplex.congr_hom h 0
  have hu := congrArg
    (fun f : Opposite.op (Opposite.op W) ⟶
        Opposite.op (Opposite.op (ModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ)))) =>
      f.unop.unop) h0
  change actualInjectiveHomDecode = (pairRowMap coefficientInclusion).τ₂ at hu
  exact hu

example : actualInjectiveHomDecode.hom (1, 0) = ((1, 0), (0, 0)) := by
  rw [actualInjectiveHom_decode]
  rfl

#print axioms rationalSignedComparison_decode
#print axioms rationalSignedDifferential_decode
#print axioms rationalSumInputOne_detector
#print axioms productProjectionZero_decode
#print axioms actualInjectiveHom_decode

end MathlibExtTest.CartanEilenbergIntSignedTotalModels
