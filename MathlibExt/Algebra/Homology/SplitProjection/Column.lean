/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.BiproductProjector
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
private import Mathlib.Tactic

/-!
# The split-projector column in an arbitrary abelian category

The original two-term chain complex has A ⊞ B in degrees zero and one and
fst ≫ inl as its differential. The generic projector kernel and cokernel
coordinates provide native homology data with surviving object B. A pair of
arbitrary component maps gives the actual chain map and acts by its second
component on both homology objects. No module, element or ring is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace HomologicalComplex₂.SplitProjection

variable {C : Type u} [Category.{v} C] [Abelian C] (A B : C)
  {A' B' A'' B'' : C}

/-- The actual original B-injection is the native projector kernel fork. -/
def kernelFork : KernelFork (biprod.firstProjector A B) :=
  KernelFork.ofι (biprod.inr : B ⟶ A ⊞ B) (biprod.inr_firstProjector A B)

/-- The limiting property is earned from the generic original projector coordinates. -/
def kernelFork_isLimit : IsLimit (kernelFork A B) :=
  kernel.isoKernel (f := biprod.firstProjector A B) (biprod.inr : B ⟶ A ⊞ B)
    (biprod.kernelFirstProjectorIso A B).symm (biprod.kernelFirstProjectorIso_inv_ι A B)

/-- The actual original B-projection is the native projector cokernel cofork. -/
def cokernelCofork : CokernelCofork (biprod.firstProjector A B) :=
  CokernelCofork.ofπ (biprod.snd : A ⊞ B ⟶ B) (biprod.firstProjector_snd A B)

/-- The colimiting property is earned from the generic original projector coordinates. -/
def cokernelCofork_isColimit : IsColimit (cokernelCofork A B) :=
  cokernel.cokernelIso (f := biprod.firstProjector A B) (biprod.snd : A ⊞ B ⟶ B)
    (biprod.cokernelFirstProjectorIso A B) (biprod.cokernelFirstProjectorIso_π_hom A B)

/-- The two-term object family; all other degrees are the native zero object. -/
def columnX : ℕ → C
  | 0 => (A ⊞ B)
  | 1 => (A ⊞ B)
  | _ + 2 => 0

/-- The sole potentially nonzero differential is the actual first-coordinate projection. -/
def columnD : ∀ n : ℕ, columnX A B (n + 1) ⟶ columnX A B n
  | 0 => biprod.firstProjector A B
  | _ + 1 => 0

/-- The native two-term projection complex. -/
def column : ChainComplex (C) ℕ :=
  ChainComplex.of (columnX A B) (columnD A B) (fun n ↦ by cases n <;> simp [columnD])

theorem column_d_succ (n : ℕ) : (column A B).d (n + 1) n = columnD A B n := by
  simpa only [column] using ChainComplex.of_d (columnX A B) (columnD A B) n

@[simp]
theorem column_d_one_zero : (column A B).d 1 0 = biprod.firstProjector A B := column_d_succ A B 0

@[simp]
theorem column_d_two_one : (column A B).d 2 1 = 0 := column_d_succ A B 1

/-- The actual stored column differential has the original first-summand image coordinate. -/
def columnDifferentialImageIso : image ((column A B).d 1 0) ≅ A :=
  eqToIso (congrArg (fun f : A ⊞ B ⟶ A ⊞ B => image f) (column_d_one_zero A B)) ≪≫
    biprod.imageFirstProjectorIso A B

/-- The original image epimorphism of that stored differential reads as `fst`. -/
@[reassoc]
theorem columnDifferentialImageIso_factor :
    factorThruImage ((column A B).d 1 0) ≫ (columnDifferentialImageIso A B).hom =
      (biprod.fst : A ⊞ B ⟶ A) := by
  simp [columnDifferentialImageIso, column_d_one_zero,
    biprod.factorThruImage_firstProjectorIso_hom]

/-- The native column has no terms outside its two declared degrees. -/
theorem column_X_isZero_of_gt_one (q : ℕ) (hq : 1 < q) : IsZero ((column A B).X q) := by
  cases q with
  | zero => omega
  | succ q =>
      cases q with
      | zero => omega
      | succ q => simpa [column, columnX] using (isZero_zero : IsZero (0 : C))

variable {A B}

/-- The degreewise original product maps, with zero outside degrees zero and one. -/
def columnMapComponent (f : A ⟶ A') (g : B ⟶ B') :
    ∀ n : ℕ, columnX A B n ⟶ columnX A' B' n
  | 0 => biprod.map f g
  | 1 => biprod.map f g
  | _ + 2 => 0

/-- The product coefficient maps give an actual chain map of projection columns. -/
def columnMap (f : A ⟶ A') (g : B ⟶ B') : column A B ⟶ column A' B' where
  f n := columnMapComponent f g n
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [column_d_succ, column_d_succ]
    cases j with
    | zero => exact (biprod.firstProjector_naturality f g).symm
    | succ j => cases j <;> simp [columnD, columnMapComponent]

@[simp]
theorem columnMap_f_zero (f : A ⟶ A') (g : B ⟶ B') :
    (columnMap f g).f 0 = biprod.map f g := rfl

@[simp]
theorem columnMap_f_one (f : A ⟶ A') (g : B ⟶ B') :
    (columnMap f g).f 1 = biprod.map f g := rfl

/-- Zero coefficient maps give the actual zero column map. -/
@[simp]
theorem columnMap_zero : columnMap (0 : A ⟶ A') (0 : B ⟶ B') = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => apply biprod.hom_ext <;> simp [columnMap, columnMapComponent]
  | succ n =>
      cases n with
      | zero => apply biprod.hom_ext <;> simp [columnMap, columnMapComponent]
      | succ n => rfl

@[simp]
theorem columnMap_id : columnMap (𝟙 A) (𝟙 B) = 𝟙 (column A B) := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => apply biprod.hom_ext <;> simp [columnMap, columnMapComponent]
  | succ n =>
      cases n with
      | zero => apply biprod.hom_ext <;> simp [columnMap, columnMapComponent]
      | succ n => exact (isZero_zero (C)).eq_of_src _ _

@[reassoc]
theorem columnMap_comp (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    columnMap f g ≫ columnMap f' g' = columnMap (f ≫ f') (g ≫ g') := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      apply biprod.hom_ext <;> simp [columnMap, columnMapComponent, Category.assoc]
  | succ n =>
      cases n with
      | zero =>
          apply biprod.hom_ext <;> simp [columnMap, columnMapComponent, Category.assoc]
      | succ n => simp [columnMap, columnMapComponent]

variable (A B)

/-- The original short complex computing degree-one column homology. -/
def oneShortComplex : ShortComplex (C) :=
  ShortComplex.mk (0 : (0 : C) ⟶ (A ⊞ B)) (biprod.firstProjector A B) (by simp)

/-- The original short complex computing degree-zero column homology. -/
def zeroShortComplex : ShortComplex (C) :=
  ShortComplex.mk (biprod.firstProjector A B) (0 : (A ⊞ B) ⟶ (A ⊞ B)) (by simp)

def columnOneShortComplexIso : (column A B).sc' 2 1 0 ≅ oneShortComplex A B :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [column_d_two_one]) (by simp [column_d_one_zero])

def columnZeroShortComplexIso : (column A B).sc' 1 0 0 ≅ zeroShortComplex A B :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [column_d_one_zero]) (by
      have h : (column A B).d 0 0 = 0 := (column A B).shape 0 0 (by decide)
      simpa only [Category.id_comp, Category.comp_id] using h.symm)

/-- Native kernel homology data for the original degree-one short complex. -/
def oneHomologyData : (oneShortComplex A B).HomologyData :=
  ShortComplex.HomologyData.ofIsLimitKernelFork (oneShortComplex A B) rfl
    (kernelFork A B) (kernelFork_isLimit A B)

/-- Native cokernel homology data for the original degree-zero short complex. -/
def zeroHomologyData : (zeroShortComplex A B).HomologyData :=
  ShortComplex.HomologyData.ofIsColimitCokernelCofork (zeroShortComplex A B) rfl
    (cokernelCofork A B) (cokernelCofork_isColimit A B)

/-- The actual degree-one homology is the surviving second summand. -/
def columnHomologyOneIso : (column A B).homology 1 ≅ B :=
  (column A B).homologyIsoSc' 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl)) ≪≫
      ShortComplex.homologyMapIso (columnOneShortComplexIso A B) ≪≫
        (oneHomologyData A B).left.homologyIso

/-- The actual degree-zero homology is the surviving second summand. -/
def columnHomologyZeroIso : (column A B).homology 0 ≅ B :=
  (column A B).homologyIsoSc' 1 0 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    ChainComplex.next_nat_zero ≪≫
      ShortComplex.homologyMapIso (columnZeroShortComplexIso A B) ≪≫
        (zeroHomologyData A B).left.homologyIso

variable {A B}

def oneShortComplexMap (f : A ⟶ A') (g : B ⟶ B') :
    oneShortComplex A B ⟶ oneShortComplex A' B' where
  τ₁ := 0
  τ₂ := biprod.map f g
  τ₃ := biprod.map f g
  comm₁₂ := by simp [oneShortComplex]
  comm₂₃ := (biprod.firstProjector_naturality f g).symm

def zeroShortComplexMap (f : A ⟶ A') (g : B ⟶ B') :
    zeroShortComplex A B ⟶ zeroShortComplex A' B' where
  τ₁ := biprod.map f g
  τ₂ := biprod.map f g
  τ₃ := biprod.map f g
  comm₁₂ := (biprod.firstProjector_naturality f g).symm
  comm₂₃ := by simp [zeroShortComplex]

private theorem column_sc_one_iso_naturality (f : A ⟶ A') (g : B ⟶ B') :
    ((HomologicalComplex.shortComplexFunctor' (C) (ComplexShape.down ℕ)
        2 1 0).map (columnMap f g)) ≫ (columnOneShortComplexIso A' B').hom =
      (columnOneShortComplexIso A B).hom ≫ oneShortComplexMap f g := by
  apply ShortComplex.Hom.ext <;>
    simp [columnOneShortComplexIso, oneShortComplexMap, columnMap, columnMapComponent,
      HomologicalComplex.shortComplexFunctor']

private theorem column_sc_zero_iso_naturality (f : A ⟶ A') (g : B ⟶ B') :
    ((HomologicalComplex.shortComplexFunctor' (C) (ComplexShape.down ℕ)
        1 0 0).map (columnMap f g)) ≫ (columnZeroShortComplexIso A' B').hom =
      (columnZeroShortComplexIso A B).hom ≫ zeroShortComplexMap f g := by
  apply ShortComplex.Hom.ext <;>
    simp [columnZeroShortComplexIso, zeroShortComplexMap, columnMap, columnMapComponent,
      HomologicalComplex.shortComplexFunctor']

private theorem homology_sc'_naturality
    {X Y : ChainComplex (C) ℕ} (φ : X ⟶ Y) (i j k : ℕ)
    (hi : (ComplexShape.down ℕ).prev j = i) (hk : (ComplexShape.down ℕ).next j = k) :
    HomologicalComplex.homologyMap φ j ≫ (Y.homologyIsoSc' i j k hi hk).hom =
      (X.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' (C)
            (ComplexShape.down ℕ) i j k).map φ) :=
  (Functor.isoWhiskerRight
    (HomologicalComplex.natIsoSc' (C) (ComplexShape.down ℕ) i j k hi hk)
    (ShortComplex.homologyFunctor (C))).hom.naturality φ

/-- In degree one, the native homology map is the actual second coefficient map. -/
@[reassoc]
theorem columnHomologyOneIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') :
    HomologicalComplex.homologyMap (columnMap f g) 1 ≫ (columnHomologyOneIso A' B').hom =
      (columnHomologyOneIso A B).hom ≫ g := by
  let eK := (column A B).homologyIsoSc' 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
  let eL := (column A' B').homologyIsoSc' 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
  have hSc := homology_sc'_naturality (columnMap f g) 2 1 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 2 1 from rfl))
    ((ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
  have hChart := congrArg (fun φ ↦ ShortComplex.homologyMap φ)
    (column_sc_one_iso_naturality f g)
  simp only [ShortComplex.homologyMap_comp] at hChart
  let γ := ShortComplex.HomologyMapData.ofIsLimitKernelFork (oneShortComplexMap f g)
    rfl (kernelFork A B) (kernelFork_isLimit A B)
    rfl (kernelFork A' B') (kernelFork_isLimit A' B') g (biprod.inr_map f g)
  have hModel := γ.left.homologyMap_comm
  calc
    _ = eK.hom ≫ ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' (C) (ComplexShape.down ℕ)
          2 1 0).map (columnMap f g)) ≫
        (ShortComplex.homologyMapIso (columnOneShortComplexIso A' B')).hom ≫
        (oneHomologyData A' B').left.homologyIso.hom := by
      simpa only [columnHomologyOneIso, Iso.trans_hom, eK, eL, Category.assoc] using
        hSc =≫ ((ShortComplex.homologyMapIso (columnOneShortComplexIso A' B')).hom ≫
          (oneHomologyData A' B').left.homologyIso.hom)
    _ = eK.hom ≫ (ShortComplex.homologyMapIso (columnOneShortComplexIso A B)).hom ≫
        ShortComplex.homologyMap (oneShortComplexMap f g) ≫
        (oneHomologyData A' B').left.homologyIso.hom := by
      simpa only [Category.assoc] using eK.hom ≫=
        (hChart =≫ (oneHomologyData A' B').left.homologyIso.hom)
    _ = _ := by
      simpa only [columnHomologyOneIso, Iso.trans_hom, eK, γ, Category.assoc] using
        (eK.hom ≫ (ShortComplex.homologyMapIso (columnOneShortComplexIso A B)).hom) ≫= hModel

/-- In degree zero, the native homology map is the actual second coefficient map. -/
@[reassoc]
theorem columnHomologyZeroIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') :
    HomologicalComplex.homologyMap (columnMap f g) 0 ≫ (columnHomologyZeroIso A' B').hom =
      (columnHomologyZeroIso A B).hom ≫ g := by
  let eK := (column A B).homologyIsoSc' 1 0 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    ChainComplex.next_nat_zero
  let eL := (column A' B').homologyIsoSc' 1 0 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    ChainComplex.next_nat_zero
  have hSc := homology_sc'_naturality (columnMap f g) 1 0 0
    ((ComplexShape.down ℕ).prev_eq' (show (ComplexShape.down ℕ).Rel 1 0 from rfl))
    ChainComplex.next_nat_zero
  have hChart := congrArg (fun φ ↦ ShortComplex.homologyMap φ)
    (column_sc_zero_iso_naturality f g)
  simp only [ShortComplex.homologyMap_comp] at hChart
  let γ := ShortComplex.HomologyMapData.ofIsColimitCokernelCofork (zeroShortComplexMap f g)
    rfl (cokernelCofork A B) (cokernelCofork_isColimit A B)
    rfl (cokernelCofork A' B') (cokernelCofork_isColimit A' B') g (biprod.map_snd f g)
  have hModel := γ.left.homologyMap_comm
  calc
    _ = eK.hom ≫ ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' (C) (ComplexShape.down ℕ)
          1 0 0).map (columnMap f g)) ≫
        (ShortComplex.homologyMapIso (columnZeroShortComplexIso A' B')).hom ≫
        (zeroHomologyData A' B').left.homologyIso.hom := by
      simpa only [columnHomologyZeroIso, Iso.trans_hom, eK, eL, Category.assoc] using
        hSc =≫ ((ShortComplex.homologyMapIso (columnZeroShortComplexIso A' B')).hom ≫
          (zeroHomologyData A' B').left.homologyIso.hom)
    _ = eK.hom ≫ (ShortComplex.homologyMapIso (columnZeroShortComplexIso A B)).hom ≫
        ShortComplex.homologyMap (zeroShortComplexMap f g) ≫
        (zeroHomologyData A' B').left.homologyIso.hom := by
      simpa only [Category.assoc] using eK.hom ≫=
        (hChart =≫ (zeroHomologyData A' B').left.homologyIso.hom)
    _ = _ := by
      simpa only [columnHomologyZeroIso, Iso.trans_hom, eK, γ, Category.assoc] using
        (eK.hom ≫ (ShortComplex.homologyMapIso (columnZeroShortComplexIso A B)).hom) ≫= hModel

/-- The original projection column endomorphism, not an assumed homology map. -/
def columnProjection : column A B ⟶ column A B := columnMap (𝟙 A) (0 : B ⟶ B)

@[simp]
theorem columnProjection_f_zero :
    (columnProjection (A := A) (B := B)).f 0 = biprod.firstProjector A B := by
  apply biprod.hom_ext <;>
    simp [columnProjection, columnMap, columnMapComponent, biprod.firstProjector, Category.assoc]

@[simp]
theorem columnProjection_f_one :
    (columnProjection (A := A) (B := B)).f 1 = biprod.firstProjector A B := by
  apply biprod.hom_ext <;>
    simp [columnProjection, columnMap, columnMapComponent, biprod.firstProjector, Category.assoc]

/-- The first-coordinate column map induces zero on degree-one homology. -/
theorem columnProjection_homology_one :
    HomologicalComplex.homologyMap (columnProjection (A := A) (B := B)) 1 = 0 := by
  apply (cancel_mono (columnHomologyOneIso A B).hom).1
  simpa only [columnProjection, comp_zero, zero_comp] using
    columnHomologyOneIso_hom_naturality (𝟙 A) (0 : B ⟶ B)

/-- The same actual projection induces zero on degree-zero homology. -/
theorem columnProjection_homology_zero :
    HomologicalComplex.homologyMap (columnProjection (A := A) (B := B)) 0 = 0 := by
  apply (cancel_mono (columnHomologyZeroIso A B).hom).1
  simpa only [columnProjection, comp_zero, zero_comp] using
    columnHomologyZeroIso_hom_naturality (𝟙 A) (0 : B ⟶ B)

end HomologicalComplex₂.SplitProjection
