/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalSecondPageNaturality
public import MathlibExt.Algebra.Homology.BicomplexTotalAugmentation

/-!
# The actual horizontal projection of a nonnegative total

Each original-direction row maps canonically to its degree-zero homology
complex. The row maps commute with the horizontal differential, so they
form an augmentation of the bicomplex to the horizontal complex of
degree-zero row homology. Native total augmentation gives the actual chain
projection from the full total to this complex.

This supplies the actual complex morphism for the horizontal-edge comparison.
Its maps retain the original row quotient and are natural in the bicomplex.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The native quotient to degree-zero homology of a nonnegative chain complex. -/
def zeroHomologyProjection (K : ChainComplex C ℕ) : K.X 0 ⟶ K.homology 0 :=
  K.pOpcycles 0 ≫ (ChainComplex.isoHomologyι₀ K).inv

/-- The original incoming differential is killed by the native quotient. -/
@[reassoc]
lemma d_comp_zeroHomologyProjection (K : ChainComplex C ℕ) :
    K.d 1 0 ≫ zeroHomologyProjection K = 0 := by
  simp only [zeroHomologyProjection, ← Category.assoc, HomologicalComplex.d_pOpcycles,
    zero_comp]

/-- The quotient preserves the original complex map before taking homology. -/
@[reassoc]
lemma zeroHomologyProjection_naturality {K L : ChainComplex C ℕ} (f : K ⟶ L) :
    f.f 0 ≫ zeroHomologyProjection L =
      zeroHomologyProjection K ≫ HomologicalComplex.homologyMap f 0 := by
  simp only [zeroHomologyProjection, Category.assoc]
  rw [← HomologicalComplex.p_opcyclesMap_assoc,
    ← ChainComplex.isoHomologyι₀_inv_naturality]
  simp only [Category.assoc]

/-- The canonical chain map to the actual homology object concentrated in degree zero. -/
def zeroHomologyAugmentation (K : ChainComplex C ℕ) :
    K ⟶ (ChainComplex.single₀ C).obj (K.homology 0) :=
  (ChainComplex.toSingle₀Equiv K (K.homology 0)).symm
    ⟨zeroHomologyProjection K, d_comp_zeroHomologyProjection K⟩

@[simp]
lemma zeroHomologyAugmentation_f_zero (K : ChainComplex C ℕ) :
    (zeroHomologyAugmentation K).f 0 = zeroHomologyProjection K :=
  ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _

@[simp]
lemma zeroHomologyAugmentation_f_succ (K : ChainComplex C ℕ) (q : ℕ) :
    (zeroHomologyAugmentation K).f (q + 1) = 0 :=
  (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0 (K.homology 0)
    (q + 1) (Nat.succ_ne_zero q)).eq_of_tgt _ _

variable (B : HomologicalComplex₂ C (.down ℕ) (.down ℕ))

/-- The native row quotients form the actual horizontal homology-zero bicomplex augmentation. -/
def zeroRowAugmentation : B ⟶ singleMapBicomplexFunctorDownNat.obj (B.verticalHomologyComplex 0) where
  f p := zeroHomologyAugmentation (B.X p)
  comm' p p' _ := by
    ext q
    cases q with
    | zero =>
        simp only [HomologicalComplex.comp_f, zeroHomologyAugmentation_f_zero,
          ChainComplex.single₀_map_f_zero]
        exact (zeroHomologyProjection_naturality (B.d p p')).symm
    | succ q =>
        exact (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0
          ((B.X p').homology 0) (q + 1) (Nat.succ_ne_zero q)).eq_of_tgt _ _

/-- Native totalization of the actual row quotient gives the horizontal chain projection. -/
def horizontalProjection : B.total (.down ℕ) ⟶ B.verticalHomologyComplex 0 :=
  totalAugmentationDownNat B.zeroRowAugmentation

/-- On the original degree-zero row, the total projection is exactly the native row quotient. -/
@[reassoc]
lemma horizontalProjection_on_zero_row (p : ℕ) :
    B.ιTotal (.down ℕ) p 0 p (Nat.add_zero p) ≫ (B.horizontalProjection).f p =
      zeroHomologyProjection (B.X p) := by
  simpa only [horizontalProjection, zeroRowAugmentation, zeroHomologyAugmentation_f_zero,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Category.comp_id] using
      ιTotal_comp_totalAugmentationDownNat_zero B.zeroRowAugmentation p

/-- Every positive original-degree summand is killed by the actual total projection. -/
@[reassoc]
lemma horizontalProjection_on_positive_row (p q n : ℕ) (h : p + (q + 1) = n) :
    B.ιTotal (.down ℕ) p (q + 1) n h ≫ (B.horizontalProjection).f n = 0 := by
  rw [horizontalProjection, ιTotal_comp_totalAugmentationDownNat]
  simp only [zeroRowAugmentation, zeroHomologyAugmentation_f_succ, zero_comp]

variable {B} {B' : HomologicalComplex₂ C (.down ℕ) (.down ℕ)}

/-- The actual row augmentation preserves a bicomplex map. -/
@[reassoc]
lemma zeroRowAugmentation_naturality (φ : B ⟶ B') :
    φ ≫ B'.zeroRowAugmentation = B.zeroRowAugmentation ≫
      singleMapBicomplexFunctorDownNat.map (verticalHomologyComplexMap φ 0) := by
  ext p q
  cases q with
  | zero =>
      simp only [HomologicalComplex.comp_f, zeroHomologyAugmentation_f_zero,
        ChainComplex.single₀_map_f_zero]
      exact zeroHomologyProjection_naturality (φ.f p)
  | succ q =>
      exact (HomologicalComplex.isZero_single_obj_X (.down ℕ) 0
        ((B'.X p).homology 0) (q + 1) (Nat.succ_ne_zero q)).eq_of_tgt _ _

/-- The same native horizontal chain projection preserves the full-total map. -/
@[reassoc]
lemma horizontalProjection_naturality (φ : B ⟶ B') :
    total.map φ (.down ℕ) ≫ B'.horizontalProjection =
      B.horizontalProjection ≫ verticalHomologyComplexMap φ 0 :=
  totalAugmentationDownNat_naturality φ (verticalHomologyComplexMap φ 0)
    B.zeroRowAugmentation B'.zeroRowAugmentation (zeroRowAugmentation_naturality φ)

end HomologicalComplex₂
