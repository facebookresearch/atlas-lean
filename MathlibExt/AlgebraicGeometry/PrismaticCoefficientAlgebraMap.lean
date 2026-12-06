/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.PrismaticAlgebraBaseChange

/-!
# Change of coefficients in cosimplicial cochain algebras

A coefficient-compatible map of cosimplicial ring diagrams acts on their alternating cochain
complexes after restriction of scalars. In nonnegative degrees its components are the given ring
maps transported along the degree isomorphisms; the components in negative degrees are zero.
Naturality on the two vertex inclusions preserves the Alexander–Whitney cup product.
-/

public noncomputable section
namespace MathlibExt.AlgebraicGeometry.PrismaticAlgebraBaseChange

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open PrismaticCosimplicialAlgebras PrismaticAlgebraHypermodels
open RelativePrismaticSite RelativePrismaticCohomology
open MathlibExt.RingTheory.BoundedPrisms
open MathlibExt.RingTheory.DerivedModuleScalarOperations
open MathlibExt.RingTheory.DerivedAdicCompleteness
open scoped Simplicial TensorProduct

attribute [local instance] HasDerivedCategory.standard

variable {A B : Type} [CommRing A] [CommRing B]
variable (f : A →+* B) (F : AlgebraDiagram A) (G : AlgebraDiagram B)

namespace CoefficientRingMap

variable {f F G} (c : CoefficientRingMap f F G)

/-- The degreewise coefficient maps, linear over the source scalars. -/
private def moduleMap : moduleDiagram F ⟶ moduleDiagram G ⋙ ModuleCat.restrictScalars f where
  app n := by
    let φ : F.obj n →+* G.obj n := (c.map.app n).hom
    apply ModuleCat.ofHom (X := (moduleDiagram F).obj n)
      (Y := (ModuleCat.restrictScalars f).obj ((moduleDiagram G).obj n))
    refine { toFun := φ, map_add' := φ.map_add, map_smul' := ?_ }
    intro a x
    let y : F.obj n := x
    change φ (a • y) = (f a) • φ y
    rw [Algebra.smul_def, Algebra.smul_def]
    exact (φ.map_mul _ _).trans (congrArg (· * φ y) (c.scalar n.len a))
  naturality {n m} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact c.map.naturality_apply g x

/-- Alexander–Whitney products are natural even when the coefficient ring changes. -/
private theorem map_cupRing (i j : ℕ) (x : F.obj ⦋i⦌) (y : F.obj ⦋j⦌) :
    (c.map.app ⦋i + j⦌).hom (cupRing F i j x y) =
      cupRing G i j ((c.map.app ⦋i⦌).hom x) ((c.map.app ⦋j⦌).hom y) := by
  unfold cupRing
  rw [map_mul]
  exact congrArg₂ (· * ·) (c.map.naturality_apply (front i j) x)
    (c.map.naturality_apply (back i j) y)

private abbrev natComplex {S : Type} [CommRing S] (D : AlgebraDiagram S) :=
  (alternatingCofaceMapComplex (ModuleCat.{1} S)).obj (moduleDiagram D)

private theorem restrict_d (i j : ℕ) :
    ((alternatingCofaceMapComplex (ModuleCat.{1} A)).obj
      (moduleDiagram G ⋙ ModuleCat.restrictScalars f)).d i j =
    (ModuleCat.restrictScalars f).map ((natComplex G).d i j) := by
  by_cases h : (ComplexShape.up ℕ).Rel i j
  · have hj : i + 1 = j := h
    subst j
    simp only [natComplex, alternatingCofaceMapComplex, AlternatingCofaceMapComplex.obj,
      CochainComplex.of_d, AlternatingCofaceMapComplex.objD, Functor.map_sum, Functor.map_zsmul]
    rfl
  · rw [HomologicalComplex.shape _ _ _ h, HomologicalComplex.shape _ _ _ h, Functor.map_zero]
    rfl

private theorem module_comm (i j : ℕ) :
    c.moduleMap.app ⦋i⦌ ≫ (ModuleCat.restrictScalars f).map ((natComplex G).d i j) =
      (natComplex F).d i j ≫ c.moduleMap.app ⦋j⦌ := by
  erw [← restrict_d (f := f) (G := G) i j]
  exact ((alternatingCofaceMapComplex (ModuleCat.{1} A)).map c.moduleMap).comm i j

private def component : (i : ℤ) → (complex F).X i ⟶ (restrictedComplex f G).X i
  | .ofNat n => (degreeIso F n).hom ≫ c.moduleMap.app ⦋n⦌ ≫
      ((ModuleCat.restrictScalars f).mapIso (degreeIso G n)).inv
  | .negSucc _ => 0

private theorem complex_d {S : Type} [CommRing S] (D : AlgebraDiagram S) (i j : ℕ) :
    (complex D).d (i : ℤ) (j : ℤ) =
      (degreeIso D i).hom ≫ (natComplex D).d i j ≫ (degreeIso D j).inv :=
  (natComplex D).extend_d_eq ComplexShape.embeddingUpNat (by simp) (by simp)

private theorem isZero_negSucc {S : Type} [CommRing S] (D : AlgebraDiagram S) (i : ℕ) :
    IsZero ((complex D).X (.negSucc i)) :=
  (natComplex D).isZero_extend_X ComplexShape.embeddingUpNat _ (by
    intro n
    change (n : ℤ) ≠ Int.negSucc i
    omega)

private theorem square_conjugate {D : Type*} [Category* D]
    {X₀ X₁ Y₀ Y₁ X₀' X₁' Y₀' Y₁' : D}
    (s₀ : X₀' ≅ X₀) (s₁ : X₁' ≅ X₁) (t₀ : Y₀' ≅ Y₀) (t₁ : Y₁' ≅ Y₁)
    (a₀ : X₀ ⟶ Y₀) (a₁ : X₁ ⟶ Y₁) (u : X₀ ⟶ X₁) (v : Y₀ ⟶ Y₁)
    (h : a₀ ≫ v = u ≫ a₁) :
    (s₀.hom ≫ a₀ ≫ t₀.inv) ≫ (t₀.hom ≫ v ≫ t₁.inv) =
      (s₀.hom ≫ u ≫ s₁.inv) ≫ (s₁.hom ≫ a₁ ≫ t₁.inv) := by
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun w => s₀.hom ≫ w ≫ t₁.inv) h

private theorem component_comm_nat (i j : ℕ) :
    c.component (i : ℤ) ≫ (restrictedComplex f G).d (i : ℤ) (j : ℤ) =
      (complex F).d (i : ℤ) (j : ℤ) ≫ c.component (j : ℤ) := by
  let T := ModuleCat.restrictScalars f
  change c.component (i : ℤ) ≫ T.map ((complex G).d (i : ℤ) (j : ℤ)) = _
  erw [complex_d G i j, complex_d F i j, T.map_comp, T.map_comp]
  exact square_conjugate (degreeIso F i) (degreeIso F j)
    (T.mapIso (degreeIso G i)) (T.mapIso (degreeIso G j)) _ _ _ _ (c.module_comm i j)

/-- Realize the degreewise ring homomorphisms on the native extended alternating complex. -/
private def cochainMap : complex F ⟶ restrictedComplex f G where
  f := c.component
  comm' i j hij := by
    cases i with
    | negSucc i => exact (isZero_negSucc F i).eq_of_src _ _
    | ofNat i =>
      cases j with
      | negSucc j =>
        have h : (i : ℤ) + 1 = Int.negSucc j := hij
        omega
      | ofNat j => exact c.component_comm_nat i j

private theorem hom_inv_apply {S : Type} [CommRing S] (D : AlgebraDiagram S)
    (n : ℕ) (z : D.obj ⦋n⦌) : (degreeIso D n).hom ((degreeIso D n).inv z) = z :=
  congrArg (fun t : ModuleCat.of S (D.obj ⦋n⦌) ⟶ ModuleCat.of S (D.obj ⦋n⦌) => t.hom z)
    (degreeIso D n).inv_hom_id

private theorem cochainMap_apply (n : ℕ) (x : (complex F).X (n : ℤ)) :
    (degreeIso G n).hom ((c.cochainMap.f (n : ℤ)) x) =
      (c.map.app ⦋n⦌).hom ((degreeIso F n).hom x) :=
  hom_inv_apply G n ((c.map.app ⦋n⦌).hom ((degreeIso F n).hom x))

private theorem inv_hom_apply {S : Type} [CommRing S] (D : AlgebraDiagram S) (n : ℕ)
    (x : (complex D).X (n : ℤ)) : (degreeIso D n).inv ((degreeIso D n).hom x) = x :=
  congrArg (fun t : (complex D).X (n : ℤ) ⟶ (complex D).X (n : ℤ) => t.hom x)
    (degreeIso D n).hom_inv_id

private theorem degree_injective {S : Type} [CommRing S] (D : AlgebraDiagram S) (n : ℕ) :
    Function.Injective (degreeIso D n).hom :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

private theorem normalizedProduct {S : Type} [CommRing S] (D : AlgebraDiagram S)
    (M : AlgebraAssembly D) (i j : ℕ) (x : (complex D).X (i : ℤ))
    (y : (complex D).X (j : ℤ)) :
    (degreeIso D (i + j)).hom (multiply M.multiplication (i : ℤ) (j : ℤ)
      ((i + j : ℕ) : ℤ) (by omega) x y) =
    cupRing D i j ((degreeIso D i).hom x) ((degreeIso D j).hom y) := by
  have h := M.product i j ((degreeIso D i).hom x) ((degreeIso D j).hom y)
  erw [inv_hom_apply D i x, inv_hom_apply D j y] at h
  exact h

private theorem product_nat (M : AlgebraAssembly F) (N : AlgebraAssembly G) (i j : ℕ)
    (x : (complex F).X (i : ℤ)) (y : (complex F).X (j : ℤ)) :
    c.cochainMap.f ((i + j : ℕ) : ℤ) (multiply M.multiplication (i : ℤ) (j : ℤ)
      ((i + j : ℕ) : ℤ) (by omega) x y) =
    multiply N.multiplication (i : ℤ) (j : ℤ) ((i + j : ℕ) : ℤ) (by omega)
      (c.cochainMap.f (i : ℤ) x) (c.cochainMap.f (j : ℤ) y) := by
  apply degree_injective G (i + j)
  erw [c.cochainMap_apply, normalizedProduct F M, normalizedProduct G N, c.map_cupRing,
    c.cochainMap_apply, c.cochainMap_apply]

private theorem negative_eq_zero {S : Type} [CommRing S] (D : AlgebraDiagram S) (i : ℕ)
    (x : (complex D).X (.negSucc i)) : x = 0 :=
  (ModuleCat.isZero_iff_subsingleton.mp (isZero_negSucc D i)).elim _ _

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The degreewise coefficient homomorphisms preserve the fixed cochain cup and scalar unit. -/
private def realization (M : AlgebraAssembly F) (N : AlgebraAssembly G) :
    AlgebraMap f F G c M N where
  map := c.cochainMap
  ring_element n x := by rw [c.cochainMap_apply, hom_inv_apply]
  product i j k h x y := by
    cases i with
    | negSucc i =>
      rw [negative_eq_zero F i x]
      have z := (c.cochainMap.f (Int.negSucc i)).hom.map_zero
      erw [z]
      simpa [multiply, tensorGenerator] using (c.cochainMap.f k).hom.map_zero
    | ofNat i =>
      cases j with
      | negSucc j =>
        rw [negative_eq_zero F j y]
        have z := (c.cochainMap.f (Int.negSucc j)).hom.map_zero
        erw [z]
        simpa [multiply, tensorGenerator] using (c.cochainMap.f k).hom.map_zero
      | ofNat j =>
        have hk : ((i + j : ℕ) : ℤ) = k := (Int.natCast_add i j).trans h
        subst k
        exact c.product_nat M N i j x y
  unit a := by
    apply degree_injective G 0
    erw [c.cochainMap_apply 0, M.scalar, N.scalar, c.scalar]

end CoefficientRingMap

/-- A coefficient-compatible map of cosimplicial ring diagrams induces a cochain map into the
scalar-restricted target. It realizes the ring map in each nonnegative degree and preserves the
specified cup products and scalar units of the two algebra assemblies. -/
public def coefficientAlgebraMap
    (A B : Type) [CommRing A] [CommRing B] (f : A →+* B)
    (F : AlgebraDiagram A) (G : AlgebraDiagram B)
    (c : CoefficientRingMap f F G) (M : AlgebraAssembly F) (N : AlgebraAssembly G) :
    AlgebraMap f F G c M N := c.realization M N

end MathlibExt.AlgebraicGeometry.PrismaticAlgebraBaseChange
