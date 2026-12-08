/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalColumnDifference
public import MathlibExt.Algebra.Homology.SequentialLimitHomotopyLimitComparison

/-!
# Negative-cyclic completion along cofinal finite columns

The full negative-cyclic product maps to the homotopy limit of any cofinally
reindexed finite-column tower. Its first shifted-cone coordinate is the
cofinal limit-to-product map and its second coordinate is zero.

The finite-column degree sections make the difference epimorphic, so this
comparison is a quasi-isomorphism. The cofinal projections also make it
injective on every degree module. Neither claim uses stabilization of
the homology tower.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalHomotopyCompletion

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
  (M : NegativeCyclicModel G p) (ι : ℕᵒᵖ ⥤ ℕᵒᵖ) [ι.Initial]

abbrev tower := CofinalColumnLimit.tower M ι

def holim : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.sequentialHomotopyLimit (tower M ι)

def comparison : M.complex ⟶ holim M ι :=
  (CofinalColumnLimit.strictIso M ι).hom ≫
    CochainComplex.sequentialLimitToHomotopyLimit (tower M ι)

instance comparison_quasiIso : QuasiIso (comparison M ι) := by
  haveI := CochainComplex.sequentialLimitToHomotopyLimit_quasiIso
    (tower M ι) (CofinalColumnDifference.difference_epi M ι)
  dsimp only [comparison]
  infer_instance

@[reassoc]
theorem comparison_first (q : ℤ) :
    (comparison M ι).f q ≫
        CochainComplex.sequentialHomotopyLimitFirst (tower M ι) q =
      (CofinalColumnLimit.strictIso M ι).hom.f q ≫
        (sequentialLimitToProduct (tower M ι)).f q := by
  simp only [comparison, HomologicalComplex.comp_f, Category.assoc,
    CochainComplex.sequentialLimitToHomotopyLimit_first]

@[reassoc]
theorem comparison_second (q : ℤ) :
    (comparison M ι).f q ≫
        CochainComplex.sequentialHomotopyLimitSecond (tower M ι) q = 0 := by
  simp only [comparison, HomologicalComplex.comp_f, Category.assoc,
    CochainComplex.sequentialLimitToHomotopyLimit_second, comp_zero]

@[reassoc]
theorem comparison_first_projection (q : ℤ) (k : ℕ) :
    (comparison M ι).f q ≫
        CochainComplex.sequentialHomotopyLimitFirst (tower M ι) q ≫
        (Pi.π (fun n : ℕ => (tower M ι).obj (op n)) k).f q =
      (FiniteColumns.projection M (CofinalColumnLimit.width ι (op k))).f q := by
  rw [← Category.assoc, comparison_first, Category.assoc]
  have h := congrArg (fun f => f.f q) (sequentialLimitToProduct_π (tower M ι) k)
  rw [← HomologicalComplex.comp_f, h, ← HomologicalComplex.comp_f,
    CofinalColumnLimit.strictIso_hom_π]

/-- The cofinal completion comparison is injective in every degree. -/
theorem comparison_injective (q : ℤ) : Function.Injective ((comparison M ι).f q) := by
  intro x y hxy
  have hprojection : ∀ k : ℕᵒᵖ,
      (FiniteColumns.projection M (CofinalColumnLimit.width ι k)).f q x =
        (FiniteColumns.projection M (CofinalColumnLimit.width ι k)).f q y := by
    intro k
    have hx := ConcreteCategory.congr_hom (comparison_first_projection M ι q k.unop) x
    have hy := ConcreteCategory.congr_hom (comparison_first_projection M ι q k.unop) y
    have h := congrArg (fun z =>
      (Pi.π (fun n : ℕ => (tower M ι).obj (op n)) k.unop).f q
        (CochainComplex.sequentialHomotopyLimitFirst (tower M ι) q z)) hxy
    exact hx.symm.trans (h.trans hy)
  let fx : ModuleCat.of R R ⟶ M.complex.X q :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x)
  let fy : ModuleCat.of R R ⟶ M.complex.X q :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R _ y)
  have hmaps : fx = fy := by
    apply CofinalColumnLimit.projection_hom_ext_degree M ι q
    intro k
    apply ModuleCat.hom_ext
    ext r
    change (FiniteColumns.projection M (CofinalColumnLimit.width ι k)).f q (r • x) =
      (FiniteColumns.projection M (CofinalColumnLimit.width ι k)).f q (r • y)
    rw [map_smul, map_smul, hprojection k]
  have h := ConcreteCategory.congr_hom hmaps (1 : R)
  change (1 : R) • x = (1 : R) • y at h
  simpa only [one_smul] using h

def homologyIso (q : ℤ) : M.complex.homology q ≅ (holim M ι).homology q :=
  asIso (homologyMap (comparison M ι) q)

@[simp]
theorem homologyIso_hom (q : ℤ) :
    (homologyIso M ι q).hom = homologyMap (comparison M ι) q := rfl

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
  (f : MixedMap G H) (g : M.complex ⟶ N.complex)
  (hg : IsNegativeCyclicMap f p M N g)

def map : holim M ι ⟶ holim N ι :=
  CochainComplex.sequentialHomotopyLimitMap
    (Functor.whiskerLeft ι (ColumnTower.map M N f g hg))

@[reassoc]
theorem strict_naturality :
    (CofinalColumnLimit.strictIso M ι).hom ≫
        limMap (Functor.whiskerLeft ι (ColumnTower.map M N f g hg)) =
      g ≫ (CofinalColumnLimit.strictIso N ι).hom := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limMap_π, ← Category.assoc,
    CofinalColumnLimit.strictIso_hom_π, Category.assoc,
    CofinalColumnLimit.strictIso_hom_π]
  exact ColumnTower.projection_map M N f g hg (ι.obj k)

@[reassoc]
theorem comparison_naturality :
    comparison M ι ≫ map M ι N f g hg = g ≫ comparison N ι := by
  simp only [comparison, map, Category.assoc]
  rw [CochainComplex.sequentialLimitToHomotopyLimit_naturality,
    ← Category.assoc, strict_naturality, Category.assoc]

@[reassoc]
theorem homologyIso_hom_naturality (q : ℤ) :
    homologyMap g q ≫ (homologyIso N ι q).hom =
      (homologyIso M ι q).hom ≫ homologyMap (map M ι N f g hg) q := by
  simpa only [homologyIso_hom, ← homologyMap_comp] using
    congrArg (fun a => homologyMap a q) (comparison_naturality M ι N f g hg).symm

@[reassoc]
theorem homologyIso_inv_naturality (q : ℤ) :
    homologyMap (map M ι N f g hg) q ≫ (homologyIso N ι q).inv =
      (homologyIso M ι q).inv ≫ homologyMap g q := by
  apply (cancel_epi (homologyIso M ι q).hom).1
  rw [← Category.assoc, ← homologyIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.CofinalHomotopyCompletion
