/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.Comparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyResolution
public import MathlibExt.Algebra.Homology.CartanEilenberg.ColumnZeroAugmentation

/-!
# Naturality of Cartan–Eilenberg row-homology coordinates

The strict comparison of cycle horseshoes induces the cycles map of an
original-direction row. Its homology endpoint is the induced homology
map. The represented left-homology data therefore compare the row map
with the prescribed map of homology resolutions.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.CartanEilenbergResolution

variable {C : Type u} [Category.{v} C] [Abelian C]
  {L L' : ChainComplex C ℕ} {P : CartanEilenbergResolution L}
  {Q : CartanEilenbergResolution L'} {g : L ⟶ L'}

/-- The positive row-homology coordinate preserves a strict comparison of models. -/
@[reassoc]
lemma Hom.rowHomologySuccIso_naturality (φ : Hom P Q g) (a q : ℕ) :
    HomologicalComplex.homologyMap (φ.bicomplexHom.f a) (q + 1) ≫
        (Q.cartanEilenbergRowHomologySuccIso a q).hom =
      (P.cartanEilenbergRowHomologySuccIso a q).hom ≫
        (φ.homologyHom (q + 1)).hom.f a := by
  let f := φ.bicomplexHom.f a
  let ψ := (HomologicalComplex.shortComplexFunctor' C (.down ℕ)
    (q + 2) (q + 1) q).map f
  let hSrc := P.cartanEilenbergRowHomologySuccLeftData a q
  let hTgt := Q.cartanEilenbergRowHomologySuccLeftData a q
  let γ := ShortComplex.leftHomologyMapData ψ hSrc hTgt
  have hK : γ.φK = (φ.cyclesHom (q + 1)).hom.f a := by
    apply (cancel_mono hTgt.i).1
    rw [γ.commi]
    change (P.termHorseshoe (q + 1)).i.f a ≫ (φ.termHom (q + 1)).hom.f a =
      (φ.cyclesHom (q + 1)).hom.f a ≫ (Q.termHorseshoe (q + 1)).i.f a
    exact HomologicalComplex.congr_hom ((φ.termHom (q + 1)).comm_i) a
  have hH : γ.φH = (φ.homologyHom (q + 1)).hom.f a := by
    apply (cancel_epi hSrc.π).1
    rw [γ.commπ, hK]
    change (φ.cyclesHom (q + 1)).hom.f a ≫ (Q.cyclesHorseshoe (q + 1)).p.f a =
      (P.cyclesHorseshoe (q + 1)).p.f a ≫ (φ.homologyHom (q + 1)).hom.f a
    exact HomologicalComplex.congr_hom ((φ.cyclesHom (q + 1)).comm_p) a
  dsimp only [cartanEilenbergRowHomologySuccIso]
  simp only [Iso.trans_hom, Category.assoc]
  rw [HomologicalComplex.homologyIsoSc'_hom_naturality_assoc
    f (q + 2) (q + 1) q (by simp) (by simp), γ.homologyMap_comm, hH]

/-- The comparison on positive row-homology complexes is the prescribed
homology-resolution comparison. -/
@[reassoc]
lemma Hom.rowHomologySuccComplexIso_naturality (φ : Hom P Q g) (q : ℕ) :
    HomologicalComplex₂.verticalHomologyComplexMapOfShapes φ.bicomplexHom (q + 1) ≫
        (Q.cartanEilenbergVerticalHomologySuccComplexIso q).hom =
      (P.cartanEilenbergVerticalHomologySuccComplexIso q).hom ≫
        (φ.homologyHom (q + 1)).hom := by
  ext a
  exact φ.rowHomologySuccIso_naturality a q

/-- The assembled term-column augmentation preserves a strict comparison. -/
@[reassoc]
lemma Hom.termColumnZeroAugmentation_naturality (φ : Hom P Q g) :
    φ.bicomplexHom.f 0 ≫ Q.termColumnZeroAugmentation =
      P.termColumnZeroAugmentation ≫ g := by
  ext j
  change (φ.termHom j).hom.f 0 ≫ (Q.termResolution j).π.f 0 =
    (P.termResolution j).π.f 0 ≫ g.f j
  simpa only [ChainComplex.single₀_map_f_zero] using
    (φ.termHom j).toProjectiveResolutionHom.hom_f_zero_comp_π_f_zero

/-- Taking row homology preserves the strict augmentation, including degree zero. -/
@[reassoc]
lemma Hom.rowHomologyAugmentation_naturality (φ : Hom P Q g) (q : ℕ) :
    HomologicalComplex₂.verticalHomologyComplexMapOfShapes φ.bicomplexHom q ≫
        Q.rowHomologyAugmentation q =
      P.rowHomologyAugmentation q ≫
        (ChainComplex.single₀ C).map (HomologicalComplex.homologyMap g q) := by
  ext a
  cases a with
  | zero =>
      simp only [HomologicalComplex.comp_f, rowHomologyAugmentation_f_zero,
        ChainComplex.single₀_map_f_zero]
      change HomologicalComplex.homologyMap (φ.bicomplexHom.f 0) q ≫
          HomologicalComplex.homologyMap Q.termColumnZeroAugmentation q =
        HomologicalComplex.homologyMap P.termColumnZeroAugmentation q ≫
          HomologicalComplex.homologyMap g q
      rw [← HomologicalComplex.homologyMap_comp,
        φ.termColumnZeroAugmentation_naturality,
        HomologicalComplex.homologyMap_comp]
  | succ a =>
      exact (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0
        (L'.homology q) (a + 1) (Nat.succ_ne_zero a)).eq_of_tgt _ _

/-- The actual row-homology resolutions preserve the prescribed endpoint map. -/
@[reassoc]
lemma Hom.verticalHomologyResolution_augmentation_naturality (φ : Hom P Q g) (q : ℕ) :
    HomologicalComplex₂.verticalHomologyComplexMapOfShapes φ.bicomplexHom q ≫
        (Q.cartanEilenbergVerticalHomologyResolution q).π =
      (P.cartanEilenbergVerticalHomologyResolution q).π ≫
        (ChainComplex.single₀ C).map (HomologicalComplex.homologyMap g q) := by
  cases q with
  | zero => exact φ.rowHomologyAugmentation_naturality 0
  | succ q =>
      simp only [cartanEilenbergVerticalHomologyResolution_π_succ,
        cartanEilenbergVerticalHomologySuccResolution_π, ← Category.assoc]
      rw [φ.rowHomologySuccComplexIso_naturality]
      simp only [Category.assoc]
      rw [(φ.homologyHom (q + 1)).hom_comp_π]

/-- The row map is a comparison of the actual projective resolutions of homology. -/
def Hom.verticalHomologyResolutionHom (φ : Hom P Q g) (q : ℕ) :
    ProjectiveResolution.Hom (P.cartanEilenbergVerticalHomologyResolution q)
      (Q.cartanEilenbergVerticalHomologyResolution q)
      (HomologicalComplex.homologyMap g q) where
  hom := HomologicalComplex₂.verticalHomologyComplexMapOfShapes φ.bicomplexHom q
  hom_f_zero_comp_π_f_zero := by
    simpa only [HomologicalComplex.comp_f] using
      HomologicalComplex.congr_hom
        (φ.verticalHomologyResolution_augmentation_naturality q) 0

@[simp]
lemma Hom.verticalHomologyResolutionHom_hom (φ : Hom P Q g) (q : ℕ) :
    (φ.verticalHomologyResolutionHom q).hom =
      HomologicalComplex₂.verticalHomologyComplexMapOfShapes φ.bicomplexHom q := rfl

end HomologicalComplex.CartanEilenbergResolution
