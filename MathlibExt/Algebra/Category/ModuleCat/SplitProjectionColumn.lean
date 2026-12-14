/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import MathlibExt.CategoryTheory.Abelian.BiproductProjector
public import MathlibExt.Algebra.Homology.SplitProjection.Column
public import Mathlib.LinearAlgebra.Prod
private import Mathlib.Tactic

/-!
# A split-projection column and its actual homology coordinates

For modules `A,B` over any ring, the native two-term chain complex has
`A × B` in degrees zero and one, with differential `(x,y) ↦ (x,0)`.
Its actual degree-one kernel and degree-zero cokernel are both `B`.
The actual product is compared with the native categorical biproduct before
any element is read. The generic abelian first-projector coordinates then
give the original kernel and cokernel forks and the first-summand image.

Maps of the two summands give actual chain maps. In both homology degrees
the induced map is the second-summand map, with no invertibility or flatness
assumption. The same column will be used on each axis of a nonzero 2×2
bicomplex.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace ModuleCat.SplitProjection

variable {R : Type u} [Ring R]
  (A B : ModuleCat.{v} R)

/-- The two actual coordinate summands. -/
abbrev product : ModuleCat.{v} R := ModuleCat.of R (A × B)

/-- Projection onto the first coordinate, included back into the product. -/
def projection : product A B ⟶ product A B :=
  ModuleCat.ofHom ((LinearMap.inl R A B).comp (LinearMap.fst R A B))

/-- Inclusion of the surviving second summand. -/
def inSecond : B ⟶ product A B := ModuleCat.ofHom (LinearMap.inr R A B)

/-- The surviving second-coordinate quotient. -/
def second : product A B ⟶ B := ModuleCat.ofHom (LinearMap.snd R A B)

@[reassoc (attr := simp)]
theorem inSecond_projection : inSecond A B ≫ projection A B = 0 := by
  ext x
  rfl

@[reassoc (attr := simp)]
theorem projection_second : projection A B ≫ second A B = 0 := by
  ext x
  rfl

@[reassoc (attr := simp)]
theorem inSecond_second : inSecond A B ≫ second A B = 𝟙 B := by
  ext x
  rfl

/-- The native categorical biproduct has the actual product module as its coordinate object. -/
abbrev productBiprodIso : (A ⊞ B : ModuleCat.{v} R) ≅ product A B :=
  ModuleCat.biprodIsoProd A B

/-- The original projection agrees with the generic projector through the native product chart. -/
@[reassoc]
theorem projection_productBiprodIso_inv :
    projection A B ≫ (productBiprodIso A B).inv =
      (productBiprodIso A B).inv ≫ biprod.firstProjector A B := by
  apply biprod.hom_ext
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst,
      Category.assoc, biprod.firstProjector_fst, ModuleCat.biprodIsoProd_inv_comp_fst]
    ext x
    rfl
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd,
      Category.assoc, biprod.firstProjector_snd, comp_zero]
    exact projection_second A B

/-- The same projector square in the forward direction of the original product chart. -/
@[reassoc]
theorem productBiprodIso_projection :
    (productBiprodIso A B).hom ≫ projection A B =
      biprod.firstProjector A B ≫ (productBiprodIso A B).hom := by
  apply (cancel_epi (productBiprodIso A B).inv).1
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [← projection_productBiprodIso_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The original second injection is the native second biproduct injection in this chart. -/
@[reassoc]
theorem inSecond_productBiprodIso_inv :
    inSecond A B ≫ (productBiprodIso A B).inv = (biprod.inr : B ⟶ A ⊞ B) := by
  apply biprod.hom_ext
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst, biprod.inr_fst]
    ext x
    rfl
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd, biprod.inr_snd]
    exact inSecond_second A B

/-- The native second projection decodes as the original second-coordinate map. -/
@[reassoc]
theorem productBiprodIso_hom_second :
    (productBiprodIso A B).hom ≫ second A B = (biprod.snd : A ⊞ B ⟶ B) := by
  apply (cancel_epi (productBiprodIso A B).inv).1
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (ModuleCat.biprodIsoProd_inv_comp_snd A B).symm

/-- The original projection image is the first module, through the same generic coordinates. -/
def projectionImageIso : image (projection A B) ≅ A :=
  (im (C := ModuleCat.{v} R)).mapIso
      (Arrow.isoMk' (projection A B) (biprod.firstProjector A B)
        (productBiprodIso A B).symm (productBiprodIso A B).symm
        (projection_productBiprodIso_inv A B).symm) ≪≫
    biprod.imageFirstProjectorIso A B

/-- The actual image epimorphism retains the original first-coordinate decoder. -/
@[reassoc]
theorem projectionImageIso_factor :
    factorThruImage (projection A B) ≫ (projectionImageIso A B).hom =
      ModuleCat.ofHom (LinearMap.fst R A B) := by
  let e := Arrow.isoMk' (projection A B) (biprod.firstProjector A B)
    (productBiprodIso A B).symm (productBiprodIso A B).symm
    (projection_productBiprodIso_inv A B).symm
  have h : factorThruImage (projection A B) ≫ image.map e.hom =
      (productBiprodIso A B).inv ≫ factorThruImage (biprod.firstProjector A B) :=
    image.factor_map e.hom
  dsimp only [projectionImageIso, Iso.trans_hom, Functor.mapIso_hom, im]
  rw [← Category.assoc, h, Category.assoc,
    biprod.factorThruImage_firstProjectorIso_hom, ModuleCat.biprodIsoProd_inv_comp_fst]

/-- Exactness of the actual second-axis kernel inclusion. -/
theorem exact_inSecond_projection :
    Function.Exact (inSecond A B).hom (projection A B).hom := by
  have hK := kernel.isoKernel (f := biprod.firstProjector A B)
    (biprod.inr : B ⟶ A ⊞ B) (biprod.kernelFirstProjectorIso A B).symm
    (biprod.kernelFirstProjectorIso_inv_ι A B)
  have hOriginal : IsLimit (KernelFork.ofι (inSecond A B) (inSecond_projection A B)) := by
    refine IsKernel.ofIso (f := biprod.firstProjector A B) hK
      (KernelFork.ofι (inSecond A B) (inSecond_projection A B))
      (productBiprodIso A B) (productBiprodIso A B) (Iso.refl B)
      (productBiprodIso_projection A B) ?_
    simpa only [Iso.refl_hom, Category.id_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id] using
        inSecond_productBiprodIso_inv A B =≫ (productBiprodIso A B).hom
  let S := ShortComplex.mk (inSecond A B) (projection A B) (inSecond_projection A B)
  have hS : S.Exact := S.exact_of_f_is_kernel hOriginal
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS

/-- Exactness of the actual second-coordinate cokernel projection. -/
theorem exact_projection_second :
    Function.Exact (projection A B).hom (second A B).hom := by
  have hQ := cokernel.cokernelIso (f := biprod.firstProjector A B)
    (biprod.snd : A ⊞ B ⟶ B) (biprod.cokernelFirstProjectorIso A B)
    (biprod.cokernelFirstProjectorIso_π_hom A B)
  have hOriginal : IsColimit (CokernelCofork.ofπ (second A B) (projection_second A B)) := by
    refine IsCokernel.ofIso (f := biprod.firstProjector A B) hQ
      (CokernelCofork.ofπ (second A B) (projection_second A B))
      (productBiprodIso A B) (productBiprodIso A B) (Iso.refl B)
      (productBiprodIso_projection A B) ?_
    simpa only [Iso.refl_hom, Category.comp_id] using productBiprodIso_hom_second A B
  let S := ShortComplex.mk (projection A B) (second A B) (projection_second A B)
  have hS : S.Exact := S.exact_of_g_is_cokernel hOriginal
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS

/-- The actual kernel fork with point `B`, supplied by native module exactness. -/
def kernelFork : KernelFork (projection A B) :=
  KernelFork.ofι (inSecond A B) (inSecond_projection A B)

/-- The second coordinate really is a kernel of the original projection. -/
def kernelFork_isLimit : IsLimit (kernelFork A B) :=
  ModuleCat.isLimitKernelFork (inSecond A B) (projection A B)
    (exact_inSecond_projection A B) LinearMap.inr_injective

/-- The actual cokernel cofork with point `B`. -/
def cokernelCofork : CokernelCofork (projection A B) :=
  CokernelCofork.ofπ (second A B) (projection_second A B)

/-- The second coordinate really is a cokernel of the original projection. -/
def cokernelCofork_isColimit : IsColimit (cokernelCofork A B) :=
  ModuleCat.isColimitCokernelCofork (projection A B) (second A B)
    (exact_projection_second A B) LinearMap.snd_surjective

variable {A B} {A' B' A'' B'' : ModuleCat.{v} R}

/-- The actual product map of two independent coefficient maps. -/
def productMap (f : A ⟶ A') (g : B ⟶ B') : product A B ⟶ product A' B' :=
  ModuleCat.ofHom (LinearMap.prodMap f.hom g.hom)

/-- The actual two-coefficient product map has the native diagonal biproduct coordinates. -/
@[reassoc]
theorem productMap_productBiprodIso_inv (f : A ⟶ A') (g : B ⟶ B') :
    productMap f g ≫ (productBiprodIso A' B').inv =
      (productBiprodIso A B).inv ≫ biprod.map f g := by
  apply biprod.hom_ext
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_fst,
      Category.assoc, biprod.map_fst, ← Category.assoc,
      ModuleCat.biprodIsoProd_inv_comp_fst]
    ext x
    rfl
  · rw [Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd,
      Category.assoc, biprod.map_snd, ← Category.assoc,
      ModuleCat.biprodIsoProd_inv_comp_snd]
    ext x
    rfl

@[reassoc (attr := simp)]
theorem productMap_projection (f : A ⟶ A') (g : B ⟶ B') :
    productMap f g ≫ projection A' B' = projection A B ≫ productMap f g := by
  apply (cancel_mono (productBiprodIso A' B').inv).1
  simp only [Category.assoc, projection_productBiprodIso_inv,
    productMap_productBiprodIso_inv_assoc, productMap_productBiprodIso_inv,
    projection_productBiprodIso_inv_assoc, biprod.firstProjector_naturality]

@[reassoc (attr := simp)]
theorem inSecond_productMap (f : A ⟶ A') (g : B ⟶ B') :
    inSecond A B ≫ productMap f g = g ≫ inSecond A' B' := by
  apply (cancel_mono (productBiprodIso A' B').inv).1
  rw [Category.assoc, productMap_productBiprodIso_inv, ← Category.assoc,
    inSecond_productBiprodIso_inv, biprod.inr_map,
    Category.assoc, inSecond_productBiprodIso_inv]

@[reassoc (attr := simp)]
theorem productMap_second (f : A ⟶ A') (g : B ⟶ B') :
    productMap f g ≫ second A' B' = second A B ≫ g := by
  calc
    _ = productMap f g ≫ (productBiprodIso A' B').inv ≫ biprod.snd := by
      rw [ModuleCat.biprodIsoProd_inv_comp_snd]
    _ = (productBiprodIso A B).inv ≫ biprod.map f g ≫ biprod.snd := by
      rw [productMap_productBiprodIso_inv_assoc]
    _ = _ := by
      rw [biprod.map_snd, ← Category.assoc, ModuleCat.biprodIsoProd_inv_comp_snd]

@[simp]
theorem productMap_id : productMap (𝟙 A) (𝟙 B) = 𝟙 (product A B) := by
  ext x
  rfl

@[reassoc]
theorem productMap_comp (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    productMap f g ≫ productMap f' g' = productMap (f ≫ f') (g ≫ g') := by
  ext x
  rfl

variable (A B)

/-- The two-term object family; all other degrees are the native zero object. -/
def columnX : ℕ → ModuleCat.{v} R
  | 0 => product A B
  | 1 => product A B
  | _ + 2 => 0

/-- The nonzero differential is the actual first-coordinate projection. -/
def columnD : ∀ n : ℕ, columnX A B (n + 1) ⟶ columnX A B n
  | 0 => projection A B
  | _ + 1 => 0

/-- The native two-term projection complex. -/
def column : ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of (columnX A B) (columnD A B) (fun n ↦ by cases n <;> simp [columnD])

theorem column_d_succ (n : ℕ) : (column A B).d (n + 1) n = columnD A B n := by
  simpa only [column] using ChainComplex.of_d (columnX A B) (columnD A B) n

@[simp]
theorem column_d_one_zero : (column A B).d 1 0 = projection A B := column_d_succ A B 0

@[simp]
theorem column_d_two_one : (column A B).d 2 1 = 0 := column_d_succ A B 1

/-- The native column has no terms outside its two declared degrees. -/
theorem column_X_isZero_of_gt_one (q : ℕ) (hq : 1 < q) : IsZero ((column A B).X q) := by
  cases q with
  | zero => omega
  | succ q =>
      cases q with
      | zero => omega
      | succ q => simpa [column, columnX] using (isZero_zero : IsZero (0 : ModuleCat.{v} R))

variable {A B}

/-- The degreewise original product maps, with zero outside degrees zero and one. -/
def columnMapComponent (f : A ⟶ A') (g : B ⟶ B') :
    ∀ n : ℕ, columnX A B n ⟶ columnX A' B' n
  | 0 => productMap f g
  | 1 => productMap f g
  | _ + 2 => 0

/-- The product coefficient maps give an actual chain map of projection columns. -/
def columnMap (f : A ⟶ A') (g : B ⟶ B') : column A B ⟶ column A' B' where
  f n := columnMapComponent f g n
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [column_d_succ, column_d_succ]
    cases j with
    | zero => exact productMap_projection f g
    | succ j => cases j <;> simp [columnD, columnMapComponent]

@[simp]
theorem columnMap_f_zero (f : A ⟶ A') (g : B ⟶ B') :
    (columnMap f g).f 0 = productMap f g := rfl

@[simp]
theorem columnMap_f_one (f : A ⟶ A') (g : B ⟶ B') :
    (columnMap f g).f 1 = productMap f g := rfl

/-- Zero coefficient maps give the actual zero column map. -/
@[simp]
theorem columnMap_zero : columnMap (0 : A ⟶ A') (0 : B ⟶ B') = 0 := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => ext x <;> rfl
  | succ n =>
      cases n with
      | zero => ext x <;> rfl
      | succ n => rfl

@[simp]
theorem columnMap_id : columnMap (𝟙 A) (𝟙 B) = 𝟙 (column A B) := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => exact productMap_id
  | succ n =>
      cases n with
      | zero => exact productMap_id
      | succ n => exact (isZero_zero (ModuleCat.{v} R)).eq_of_src _ _

@[reassoc]
theorem columnMap_comp (f : A ⟶ A') (g : B ⟶ B') (f' : A' ⟶ A'') (g' : B' ⟶ B'') :
    columnMap f g ≫ columnMap f' g' = columnMap (f ≫ f') (g ≫ g') := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero => exact productMap_comp f g f' g'
  | succ n => cases n <;> simp [columnMap, columnMapComponent, productMap_comp]

variable (A B)

/-- The original short complex computing degree-one column homology. -/
def oneShortComplex : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (0 : (0 : ModuleCat.{v} R) ⟶ product A B) (projection A B) (by simp)

/-- The original short complex computing degree-zero column homology. -/
def zeroShortComplex : ShortComplex (ModuleCat.{v} R) :=
  ShortComplex.mk (projection A B) (0 : product A B ⟶ product A B) (by simp)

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

variable {A B}

/-- The original projection column endomorphism, not an assumed homology map. -/
def columnProjection : column A B ⟶ column A B := columnMap (𝟙 A) (0 : B ⟶ B)

@[simp]
theorem columnProjection_f_zero : (columnProjection (A := A) (B := B)).f 0 = projection A B := by
  ext x
  rfl

@[simp]
theorem columnProjection_f_one : (columnProjection (A := A) (B := B)).f 1 = projection A B := by
  ext x
  rfl

variable (A B)

namespace GenericComparison

variable {R : Type u} [Ring R] (A B : ModuleCat.{v} R)

/-- The actual native product chart in each retained column degree. -/
def columnCellIso (n : ℕ) : (HomologicalComplex₂.SplitProjection.column A B).X n ≅
    (ModuleCat.SplitProjection.column A B).X n := by
  cases n with
  | zero => exact ModuleCat.SplitProjection.productBiprodIso A B
  | succ n =>
      cases n with
      | zero => exact ModuleCat.SplitProjection.productBiprodIso A B
      | succ n => exact Iso.refl _

/-- Native component isomorphisms and the original projector square give the actual column Iso. -/
def columnIso : HomologicalComplex₂.SplitProjection.column A B ≅
    ModuleCat.SplitProjection.column A B :=
  HomologicalComplex.Hom.isoOfComponents (columnCellIso A B) (by
    intro i j hij
    obtain rfl : i = j + 1 := hij.symm
    rw [HomologicalComplex₂.SplitProjection.column_d_succ, ModuleCat.SplitProjection.column_d_succ]
    cases j with
    | zero => exact ModuleCat.SplitProjection.productBiprodIso_projection A B
    | succ j => cases j <;> simp [columnCellIso,
        HomologicalComplex₂.SplitProjection.columnD, ModuleCat.SplitProjection.columnD])

@[simp]
theorem columnIso_hom_f_zero :
    (columnIso A B).hom.f 0 = (ModuleCat.SplitProjection.productBiprodIso A B).hom := rfl

@[simp]
theorem columnIso_hom_f_one :
    (columnIso A B).hom.f 1 = (ModuleCat.SplitProjection.productBiprodIso A B).hom := rfl

/-- The same native product chart intertwines the original horizontal projection column maps. -/
@[reassoc]
theorem columnIso_projection :
    (columnIso A B).hom ≫ ModuleCat.SplitProjection.columnProjection =
      HomologicalComplex₂.SplitProjection.columnProjection ≫ (columnIso A B).hom := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      simp only [HomologicalComplex.comp_f, columnIso_hom_f_zero,
        HomologicalComplex₂.SplitProjection.columnProjection_f_zero,
            ModuleCat.SplitProjection.columnProjection_f_zero]
      exact ModuleCat.SplitProjection.productBiprodIso_projection A B
  | succ n =>
      cases n with
      | zero =>
          simp only [HomologicalComplex.comp_f, columnIso_hom_f_one,
            HomologicalComplex₂.SplitProjection.columnProjection_f_one,
                ModuleCat.SplitProjection.columnProjection_f_one]
          exact ModuleCat.SplitProjection.productBiprodIso_projection A B
      | succ n =>
          simp [columnIso, columnCellIso,
              HomologicalComplex₂.SplitProjection.columnProjection,
              HomologicalComplex₂.SplitProjection.columnMap,
              HomologicalComplex₂.SplitProjection.columnMapComponent,
            ModuleCat.SplitProjection.columnProjection, ModuleCat.SplitProjection.columnMap,
            ModuleCat.SplitProjection.columnMapComponent]

/-- The actual product chart retains arbitrary paired coefficient maps. -/
@[reassoc]
theorem productChart_naturality {A' B' : ModuleCat.{v} R} (f : A ⟶ A') (g : B ⟶ B') :
    biprod.map f g ≫ (ModuleCat.SplitProjection.productBiprodIso A' B').hom =
      (ModuleCat.SplitProjection.productBiprodIso A B).hom ≫ productMap f g := by
  apply (cancel_mono (ModuleCat.SplitProjection.productBiprodIso A' B').inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc,
    productMap_productBiprodIso_inv, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

/-- The constructed column comparison commutes with the actual coefficient maps. -/
@[reassoc]
theorem columnIso_hom_naturality {A' B' : ModuleCat.{v} R} (f : A ⟶ A') (g : B ⟶ B') :
    HomologicalComplex₂.SplitProjection.columnMap f g ≫ (columnIso A' B').hom =
      (columnIso A B).hom ≫ ModuleCat.SplitProjection.columnMap f g := by
  apply HomologicalComplex.Hom.ext
  funext n
  cases n with
  | zero =>
      simp only [HomologicalComplex.comp_f, HomologicalComplex₂.SplitProjection.columnMap_f_zero,
        columnMap_f_zero, columnIso_hom_f_zero]
      exact productChart_naturality A B f g
  | succ n =>
      cases n with
      | zero =>
          simp only [HomologicalComplex.comp_f, HomologicalComplex₂.SplitProjection.columnMap_f_one,
            columnMap_f_one, columnIso_hom_f_one]
          exact productChart_naturality A B f g
      | succ n =>
          simp [columnIso, columnCellIso, HomologicalComplex₂.SplitProjection.columnMap,
            HomologicalComplex₂.SplitProjection.columnMapComponent, columnMap, columnMapComponent]

end GenericComparison

/-- The actual degree-one homology is the surviving second summand. -/
def columnHomologyOneIso : (column A B).homology 1 ≅ B :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ) 1).mapIso
    (GenericComparison.columnIso A B)).symm ≪≫
      HomologicalComplex₂.SplitProjection.columnHomologyOneIso A B

/-- The actual degree-zero homology is the surviving second summand. -/
def columnHomologyZeroIso : (column A B).homology 0 ≅ B :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ) 0).mapIso
    (GenericComparison.columnIso A B)).symm ≪≫
      HomologicalComplex₂.SplitProjection.columnHomologyZeroIso A B

variable {A B}

def oneShortComplexMap (f : A ⟶ A') (g : B ⟶ B') :
    oneShortComplex A B ⟶ oneShortComplex A' B' where
  τ₁ := 0
  τ₂ := productMap f g
  τ₃ := productMap f g
  comm₁₂ := by simp [oneShortComplex]
  comm₂₃ := productMap_projection f g

def zeroShortComplexMap (f : A ⟶ A') (g : B ⟶ B') :
    zeroShortComplex A B ⟶ zeroShortComplex A' B' where
  τ₁ := productMap f g
  τ₂ := productMap f g
  τ₃ := productMap f g
  comm₁₂ := productMap_projection f g
  comm₂₃ := by simp [zeroShortComplex]

private theorem column_sc_one_iso_naturality (f : A ⟶ A') (g : B ⟶ B') :
    ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R) (ComplexShape.down ℕ)
        2 1 0).map (columnMap f g)) ≫ (columnOneShortComplexIso A' B').hom =
      (columnOneShortComplexIso A B).hom ≫ oneShortComplexMap f g := by
  apply ShortComplex.Hom.ext <;>
    simp [columnOneShortComplexIso, oneShortComplexMap, columnMap, columnMapComponent,
      HomologicalComplex.shortComplexFunctor']

private theorem column_sc_zero_iso_naturality (f : A ⟶ A') (g : B ⟶ B') :
    ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R) (ComplexShape.down ℕ)
        1 0 0).map (columnMap f g)) ≫ (columnZeroShortComplexIso A' B').hom =
      (columnZeroShortComplexIso A B).hom ≫ zeroShortComplexMap f g := by
  apply ShortComplex.Hom.ext <;>
    simp [columnZeroShortComplexIso, zeroShortComplexMap, columnMap, columnMapComponent,
      HomologicalComplex.shortComplexFunctor']

private theorem homology_sc'_naturality
    {X Y : ChainComplex (ModuleCat.{v} R) ℕ} (φ : X ⟶ Y) (i j k : ℕ)
    (hi : (ComplexShape.down ℕ).prev j = i) (hk : (ComplexShape.down ℕ).next j = k) :
    HomologicalComplex.homologyMap φ j ≫ (Y.homologyIsoSc' i j k hi hk).hom =
      (X.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{v} R)
            (ComplexShape.down ℕ) i j k).map φ) :=
  (Functor.isoWhiskerRight
    (HomologicalComplex.natIsoSc' (ModuleCat.{v} R) (ComplexShape.down ℕ) i j k hi hk)
    (ShortComplex.homologyFunctor (ModuleCat.{v} R))).hom.naturality φ

private theorem columnIso_homology_inv_naturality (f : A ⟶ A') (g : B ⟶ B') (q : ℕ) :
    HomologicalComplex.homologyMap (columnMap f g) q ≫
        ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ) q).mapIso
          (GenericComparison.columnIso A' B')).inv =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ) q).mapIso
        (GenericComparison.columnIso A B)).inv ≫
          HomologicalComplex.homologyMap (HomologicalComplex₂.SplitProjection.columnMap f g) q := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{v} R) (ComplexShape.down ℕ) q
  let eK := H.mapIso (GenericComparison.columnIso A B)
  let eL := H.mapIso (GenericComparison.columnIso A' B')
  have h := congrArg H.map (GenericComparison.columnIso_hom_naturality A B f g)
  simp only [Functor.map_comp] at h
  change H.map (HomologicalComplex₂.SplitProjection.columnMap f g) ≫ eL.hom =
    eK.hom ≫ H.map (columnMap f g) at h
  apply (cancel_mono eL.hom).1
  change (H.map (columnMap f g) ≫ eL.inv) ≫ eL.hom =
    (eK.inv ≫ H.map (HomologicalComplex₂.SplitProjection.columnMap f g)) ≫ eL.hom
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- In degree one, the native homology map is the actual second coefficient map. -/
@[reassoc]
theorem columnHomologyOneIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') :
    HomologicalComplex.homologyMap (columnMap f g) 1 ≫ (columnHomologyOneIso A' B').hom =
      (columnHomologyOneIso A B).hom ≫ g := by
  dsimp only [columnHomologyOneIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, columnIso_homology_inv_naturality, Category.assoc,
    HomologicalComplex₂.SplitProjection.columnHomologyOneIso_hom_naturality]


/-- In degree zero, the native homology map is the actual second coefficient map. -/
@[reassoc]
theorem columnHomologyZeroIso_hom_naturality (f : A ⟶ A') (g : B ⟶ B') :
    HomologicalComplex.homologyMap (columnMap f g) 0 ≫ (columnHomologyZeroIso A' B').hom =
      (columnHomologyZeroIso A B).hom ≫ g := by
  dsimp only [columnHomologyZeroIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, columnIso_homology_inv_naturality, Category.assoc,
    HomologicalComplex₂.SplitProjection.columnHomologyZeroIso_hom_naturality]


/-- The nonzero first-coordinate column map induces zero on degree-one homology. -/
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

end ModuleCat.SplitProjection
