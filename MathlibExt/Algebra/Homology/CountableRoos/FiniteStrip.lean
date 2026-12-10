/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.CountableRoos.TwoDiagonal
public import MathlibExt.Algebra.Homology.ActualDiagonalProductsTotal
public import MathlibExt.Algebra.Homology.ResolutionProductTailFirstPage
public import MathlibExt.Algebra.Homology.ResolutionProductTailBoundedConvergence
public import MathlibExt.Algebra.Homology.SpectralSequence.FiniteFirstIntervalInfinity
public import Mathlib.Data.ZMod.Basic

/-!
# The finite-strip case of the actual integer two-diagonal model

The native product-tail spectral sequence of the constructed finite
bicomplex has first-coordinate support in `[0,N]`. The support is earned
from its original cells. The actual infinity quotient is computed at the
native finite page, and shifting the original coordinate to offset `N`
earns the endpoint hypotheses identifying the same object with the actual
product-total image-filtration grade at the indicated positions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SpectralSequence

universe u v

namespace HomologicalComplex₂.CountableRoos

section General

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : C) (t : ℤ) (ρ : M ⟶ M) (N : ℕ)
  [(model M t ρ (some N)).HasTotal (.down ℤ)]

abbrev finiteSequence := (model M t ρ (some N)).dualResolutionTailSpectralSequence

/-- Every omitted first-coordinate object is zero for the actual native
sequence; the finite strip is not given as a page hypothesis. -/
theorem finiteSequence_firstIntervalSupported :
    (finiteSequence M t ρ N).FirstIntervalSupported 1 0 (N : ℤ) le_rfl := by
  intro p q hp
  exact (model M t ρ (some N)).dualResolutionTailSpectralSequenceE1_isZero p
    (fun i => finite_model_isZero_outside M t ρ N i p hp) q

/-- The actual two-diagonal cells also earn total-degree support on the
first page; this is used to exclude the incoming maps at a finite corner. -/
theorem finiteSequence_isZero_of_total_ne (p q : ℤ)
    (h₀ : p + q ≠ t) (h₁ : p + q ≠ t + 1) :
    IsZero (((finiteSequence M t ρ N).page 1).X (p, q)) := by
  let K := model M t ρ (some N)
  have hX : IsZero ((K.flip.X p).unop.X q) :=
    (model_isZero_of_total_ne M t ρ (some N) q p (by omega) (by omega)).unop
  have hH : IsZero ((K.flip.X p).unop.homology q) :=
    ShortComplex.isZero_homology_of_isZero_X₂ _ hX
  exact hH.of_iso (K.dualResolutionTailSpectralSequenceE1RowIso p q)

theorem finiteSequence_d_eq_zero (r : ℤ) (hr : 1 ≤ r) (hN : (N : ℤ) < r)
    (i j : ℤ × ℤ) : ((finiteSequence M t ρ N).page r hr).d i j = 0 := by
  exact (finiteSequence M t ρ N).firstInterval_d_eq_zero 0 (N : ℤ)
    (finiteSequence_firstIntervalSupported M t ρ N) r hr (by omega) i j

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

/-- The finite native page computes the actual initial-page infinity
quotient of this constructed model. -/
def finiteInfinityPageIso (p q : ℤ) :
    initialPageInfinity (finiteSequence M t ρ N) (p, q) ≅
      ((finiteSequence M t ρ N).page ((N : ℤ) + 2) (by omega)).X (p, q) :=
  (finiteSequence M t ρ N).firstIntervalInfinityIsoAt 0 (N : ℤ)
    (finiteSequence_firstIntervalSupported M t ρ N) (p, q)
    ((N : ℤ) + 2) (by omega) (by omega)

end General

section Graded

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  (M : C) (ρ : M ⟶ M) (N : ℕ)
  [(model M (N : ℤ) ρ (some N)).HasTotal (.down ℤ)]

/-- Here the actual finite-strip model supplies both endpoint vanishings,
so the infinity object really is the original image-filtration grade. -/
def finiteInfinityGradedIso (p : ℤ) (hp : p ≤ (N : ℤ)) :
    initialPageInfinity (finiteSequence M (N : ℤ) ρ N) (p, 0) ≅
      (model M (N : ℤ) ρ (some N)).dualResolutionTailHomologyGraded p p := by
  refine finiteInfinityPageIso M (N : ℤ) ρ N p 0 ≪≫ ?_
  simpa only [add_zero] using
    (model M (N : ℤ) ρ (some N)).dualResolutionTailFinitePageGradedIso 0
      (fun i j hj => model_isZero_of_inner_negative M (N : ℤ) ρ (some N) i j hj)
      (fun i j hi => finite_model_isZero_of_outer_negative M ρ N i j hi)
      ((N : ℤ) + 2) (by omega) p 0 (by omega) (by omega)

end Graded

section Modules

variable {k : Type u} [CommRing k]
  {V : Type v} [AddCommGroup V] [Module k V]

/-- Actual module-category diagonal products provide the chosen product
total for every finite or infinite model; no total is assumed in the client. -/
instance module_model_hasTotal (t : ℤ) (ρ : V →ₗ[k] V) (b : Option ℕ) :
    (model (ModuleCat.of k V) t (ModuleCat.ofHom ρ) b).HasTotal (.down ℤ) :=
  (model (ModuleCat.of k V) t (ModuleCat.ofHom ρ) b).
    hasTotal_of_actualDiagonalProducts (fun _ => by infer_instance)

end Modules

section OneStrip

variable {C : Type u} [Category.{v} C] [Abelian C]
  [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]
  (M : C) [(model M 1 (0 : M ⟶ M) (some 1)).HasTotal (.down ℤ)]

private theorem oneStrip_row_d_zero (i j : ℤ) :
    ((model M 1 (0 : M ⟶ M) (some 1)).flip.X 1).unop.d i j = 0 := by
  change (horizontal M 1 (0 : M ⟶ M) (some 1) j i 1).unop = 0
  rw [horizontal_zero]
  rfl

/-- The finite corner is the actual original coefficient object on page
one, obtained through the native row chart and zero-differential homology. -/
def oneStripE1CornerIso :
    ((finiteSequence M 1 (0 : M ⟶ M) 1).page 1).X (1, 0) ≅ M := by
  let K := model M 1 (0 : M ⟶ M) (some 1)
  let A := (K.flip.X 1).unop
  have hf : (A.sc 0).f = 0 := by
    change A.dTo 0 = 0
    rw [A.dTo_eq (show (.up ℤ).Rel (-1) 0 by change (-1 : ℤ) + 1 = 0; omega),
      oneStrip_row_d_zero M, comp_zero]
  have hg : (A.sc 0).g = 0 := by
    change A.dFrom 0 = 0
    rw [A.dFrom_eq (show (.up ℤ).Rel 0 1 by change (0 : ℤ) + 1 = 1; omega),
      oneStrip_row_d_zero M, zero_comp]
  have hX : A.X 0 = M := by
    change Opposite.unop (objects M 1 (some 1) (0, 1)) = M
    have hc : Cell 1 (some 1) 0 1 := by simp [Cell]
    simp only [objects, if_pos hc, Opposite.unop_op]
  exact K.dualResolutionTailSpectralSequenceE1RowIso 1 0 ≪≫
    (ShortComplex.LeftHomologyData.ofZeros (A.sc 0) hf hg).homologyIso ≪≫ eqToIso hX

private theorem oneStrip_incoming_zero (r : ℤ) (hr : 1 ≤ r) :
    (((finiteSequence M 1 (0 : M ⟶ M) 1).page r hr).sc (1, 0)).f = 0 := by
  let S := finiteSequence M 1 (0 : M ⟶ M) 1
  let j := (1, 0) - (r, 1 - r)
  have hji : (.up' ((r, 1 - r) : ℤ × ℤ)).Rel j (1, 0) := sub_add_cancel _ _
  have hstart : IsZero ((S.page 1).X j) :=
    finiteSequence_isZero_of_total_ne M 1 (0 : M ⟶ M) 1 j.1 j.2
      (by dsimp [j]; omega) (by dsimp [j]; omega)
  have hz := S.isZero_page_of_isZero_start j hstart r hr
  change (S.page r hr).dTo (1, 0) = 0
  rw [(S.page r hr).dTo_eq hji, hz.eq_of_src _ 0, comp_zero]

/-- The finite corner has no incoming or outgoing native differential at
any page, so its actual infinity object retains the coefficient. -/
def oneStripInfinityCoefficientIso :
    initialPageInfinity (finiteSequence M 1 (0 : M ⟶ M) 1) (1, 0) ≅ M := by
  let S := finiteSequence M 1 (0 : M ⟶ M) 1
  have e : initialPageInfinity S (1, 0) ≅ (S.page 1).X (1, 0) := by
    simpa only [Int.ofNat_zero, add_zero] using
      S.initialPageInfinityIsoAtStableOffset (1, 0) 0
        (fun k _ => oneStrip_incoming_zero M (1 + k) (by omega))
        (fun k _ => S.firstInterval_outgoing_eq_zero 0 1
          (finiteSequence_firstIntervalSupported M 1 (0 : M ⟶ M) 1)
          (1 + k) (by omega) (1, 0) (by omega))
  exact e ≪≫ oneStripE1CornerIso M

/-- Both finite endpoints are earned for this model, so the genuine
product-total image grade at the finite corner is the original coefficient. -/
def oneStripGradedCoefficientIso :
    (model M 1 (0 : M ⟶ M) (some 1)).dualResolutionTailHomologyGraded 1 1 ≅ M :=
  (finiteInfinityGradedIso M (0 : M ⟶ M) 1 1 (by omega)).symm ≪≫
    oneStripInfinityCoefficientIso M

end OneStrip

end HomologicalComplex₂.CountableRoos

namespace ModuleCat.CountableRoos.BinaryFiniteStrip

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev Coefficient := ModuleCat.of (ZMod 2) (ZMod 2)

def bicomplex : HomologicalComplex₂ (ModuleCat (ZMod 2))ᵒᵖ (.down ℤ) (.down ℤ) :=
  HomologicalComplex₂.CountableRoos.model Coefficient 1 (0 : Coefficient ⟶ Coefficient) (some 1)

instance : bicomplex.HasTotal (.down ℤ) := by
  dsimp [bicomplex]
  infer_instance

def spectralSequence := bicomplex.dualResolutionTailSpectralSequence

def infinityCoefficientIso : initialPageInfinity spectralSequence (1, 0) ≅ Coefficient :=
  HomologicalComplex₂.CountableRoos.oneStripInfinityCoefficientIso Coefficient

def gradedCoefficientIso : bicomplex.dualResolutionTailHomologyGraded 1 1 ≅ Coefficient :=
  HomologicalComplex₂.CountableRoos.oneStripGradedCoefficientIso Coefficient

theorem coefficient_not_isZero : ¬ IsZero Coefficient := by
  intro h
  have hid := h.eq_of_src (𝟙 Coefficient) 0
  have h₁ := congrArg (fun f => f (1 : ZMod 2)) hid
  exact one_ne_zero (by simpa using h₁)

/-- This is a nonzero actual native infinity object in a finite strip. -/
theorem infinity_not_isZero : ¬ IsZero (initialPageInfinity spectralSequence (1, 0)) := by
  intro h
  exact coefficient_not_isZero (h.of_iso infinityCoefficientIso.symm)

/-- The finite endpoint comparison is earned for the original product
total, so its actual image-filtration grade is nonzero as well. -/
theorem graded_not_isZero : ¬ IsZero (bicomplex.dualResolutionTailHomologyGraded 1 1) := by
  intro h
  exact coefficient_not_isZero (h.of_iso gradedCoefficientIso.symm)

end ModuleCat.CountableRoos.BinaryFiniteStrip
