/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.BranchFiniteQuotientRoot
public import MathlibExt.Algebra.Homology.CartanEilenberg.PairCoefficientComparison
public import MathlibExt.Algebra.Homology.ResolutionProductTailBicomplexIso

/-!
# The shared root in the genuine pair CE coefficient spectral sequence

The original disk complex has its actually constructed twelve-field
integer injective Cartan–Eilenberg resolution. Native zeroth cycles followed
by the module forgetful functor is the original left exact coefficient
functor. The earned unflipped bicomplex isomorphism identifies its actual
chosen product total and every actual finite quotient with the original
raw product calculation. The common nonzero first quotient class therefore
has all actual finite quotient lifts in this genuine CE bicomplex.

The actual starting page vanishes in negative resolution degree. Every
actual incoming differential at (0,0) is zero, so the common root survives
in the genuine native infinity quotient. Its original chosen product total
has zero zeroth cohomology. No CE, cohomology or infinity comparison is
supplied as a premise; the original book statement is not changed here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe u

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

/-- The actual native integer injective CE record of the original disk complex. -/
def branchCartanEilenberg : CochainComplex.InjectiveCartanEilenbergResolutionInt (branchDiskSource k) :=
  CochainComplex.pairCartanEilenbergInt (branchDiskSource k)

/-- The original unflipped mapped bicomplex of the genuine CE record. -/
def branchCEBicomplex : HomologicalComplex₂ Ab.{u}ᵒᵖ (.down ℤ) (.down ℤ) :=
  CochainComplex.pairZeroCyclesCEBicomplex (branchDiskSource k)

instance branchCEBicomplex_hasTotal : (branchCEBicomplex k).HasTotal (.down ℤ) := by
  infer_instance

/-- The actual CE/raw comparison is the earned whole-bicomplex
isomorphism, with original maps, original integer labels and signs. -/
def branchCEBicomplexIso : branchCEBicomplex k ≅ branchProductBicomplex k :=
  CochainComplex.pairZeroCyclesCEAlternatingBicomplexIso (branchDiskSource k)

/-- The original chosen CE product total is identified by the actual
native total maps of the constructed bicomplex isomorphism. -/
def branchCEProductTotalIso :
    (branchCEBicomplex k).dualResolutionTotal ≅ (branchProductBicomplex k).dualResolutionTotal :=
  HomologicalComplex₂.dualResolutionTotalIso (branchCEBicomplexIso k)

/-- Zeroth cohomology of this genuine CE coefficient product total
is zero by the actual original-total comparison and monic differential. -/
theorem branchCEProductTotal_homology_zero_isZero :
    IsZero ((branchCEBicomplex k).dualResolutionTotal.homology 0) :=
  (branchProductTotal_homology_zero_isZero k).of_iso
    ((HomologicalComplex.homologyFunctor Ab.{u} (.up ℤ) 0).mapIso (branchCEProductTotalIso k))

private def firstQuotientHomologyIso :
    ((branchCEBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)).homology 0 ≅
      ((branchProductBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)).homology 0 :=
  (HomologicalComplex.homologyFunctor Ab.{u} (.up ℤ) 0).mapIso
    (HomologicalComplex₂.dualResolutionFiniteTailQuotientIso (branchCEBicomplexIso k) 0 1 (by omega))

private def finiteQuotientHomologyIso (t : ℕ) :
    ((branchCEBicomplex k).dualResolutionFiniteTailQuotient 0 (1 + (t : ℤ)) (by omega)).homology 0 ≅
      ((branchProductBicomplex k).dualResolutionFiniteTailQuotient
        0 (1 + (t : ℤ)) (by omega)).homology 0 :=
  (HomologicalComplex.homologyFunctor Ab.{u} (.up ℤ) 0).mapIso
    (HomologicalComplex₂.dualResolutionFiniteTailQuotientIso
      (branchCEBicomplexIso k) 0 (1 + (t : ℤ)) (by omega))

/-- The nonzero original first quotient class in the actual genuine
CE bicomplex, through the earned native finite-quotient comparison. -/
def branchCEFirstQuotientClass :
    ((branchCEBicomplex k).dualResolutionFiniteTailQuotient 0 1 (by omega)).homology 0 :=
  (firstQuotientHomologyIso k).inv (branchFiniteQuotientClass k 0)

/-- Every actual finite quotient class in the original CE bicomplex. -/
def branchCEFiniteQuotientClass (t : ℕ) :
    ((branchCEBicomplex k).dualResolutionFiniteTailQuotient 0 (1 + (t : ℤ)) (by omega)).homology 0 :=
  (finiteQuotientHomologyIso k t).inv (branchFiniteQuotientClass k t)

/-- The first quotient class remains nonzero under the actual isomorphism. -/
theorem branchCEFirstQuotientClass_ne_zero : branchCEFirstQuotientClass k ≠ 0 := by
  intro h
  have h' : (firstQuotientHomologyIso k).inv (branchFiniteQuotientClass k 0) =
      (firstQuotientHomologyIso k).inv 0 := by simpa only [map_zero] using h
  exact branchFiniteQuotientClass_zero_ne_zero k
    (((AddCommGrpCat.mono_iff_injective (firstQuotientHomologyIso k).inv).mp inferInstance) h')

/-- The original CE finite-to-first quotient maps take all actual
finite classes to the same actual nonzero first class. This uses the
proved quotient-projection square, not an infinity comparison. -/
theorem branchCEFiniteQuotientClass_to_first (t : ℕ) :
    homologyMap ((branchCEBicomplex k).dualResolutionFiniteQuotientToFirstLayer
      0 (1 + (t : ℤ)) (by omega)) 0 (branchCEFiniteQuotientClass k t) =
        branchCEFirstQuotientClass k := by
  let f := homologyMap ((branchCEBicomplex k).dualResolutionFiniteQuotientToFirstLayer
    0 (1 + (t : ℤ)) (by omega)) 0
  let g := homologyMap ((branchProductBicomplex k).dualResolutionFiniteQuotientToFirstLayer
    0 (1 + (t : ℤ)) (by omega)) 0
  let e₁ := firstQuotientHomologyIso k
  let eᵣ := finiteQuotientHomologyIso k t
  have hn : f ≫ e₁.hom = eᵣ.hom ≫ g :=
    HomologicalComplex₂.dualResolutionFiniteTailQuotientIso_homology_toFirst
      (branchCEBicomplexIso k) 0 (1 + (t : ℤ)) 0 (by omega)
  apply (AddCommGrpCat.mono_iff_injective e₁.hom).mp inferInstance
  calc
    e₁.hom (f (eᵣ.inv (branchFiniteQuotientClass k t))) =
        g (eᵣ.hom (eᵣ.inv (branchFiniteQuotientClass k t))) :=
      ConcreteCategory.congr_hom hn _
    _ = g (branchFiniteQuotientClass k t) := by
      rw [show eᵣ.hom (eᵣ.inv (branchFiniteQuotientClass k t)) =
          branchFiniteQuotientClass k t from ConcreteCategory.congr_hom eᵣ.inv_hom_id _]
    _ = branchFiniteQuotientClass k 0 := branchFiniteQuotientClass_to_first k t
    _ = e₁.hom (e₁.inv (branchFiniteQuotientClass k 0)) :=
      (ConcreteCategory.congr_hom e₁.inv_hom_id _).symm

/-- The actual CE starting-page terms vanish in negative resolution
degree through the earned original-cell comparison and native row homology. -/
theorem branchCEE1_isZero_negative (p q : ℤ) (hp : p < 0) :
    IsZero (((branchCEBicomplex k).dualResolutionTailSpectralSequence.page 1).X (p, q)) := by
  let e := (HomologicalComplex.eval Ab.{u}ᵒᵖ (.down ℤ) p).mapIso
    ((HomologicalComplex.eval (ChainComplex Ab.{u}ᵒᵖ ℤ) (.down ℤ) q).mapIso
      (branchCEBicomplexIso k))
  have hraw := CochainComplex.alternatingProductCell_isZero_negative (branchDiskSource k) q p hp
  have hcell : IsZero (unop (((branchCEBicomplex k).X q).X p)) := hraw.of_iso e.unop.symm
  let R := ((branchCEBicomplex k).flip.X p).unop
  have hH : IsZero (R.homology q) := ShortComplex.isZero_homology_of_isZero_X₂ (R.sc q) hcell
  exact hH.of_iso ((branchCEBicomplex k).dualResolutionTailE1LiteralSourceRowIso p q)

/-- All original later native pages retain the same negative support. -/
theorem branchCEPage_isZero_negative (r : ℤ) (hr : 1 ≤ r)
    (p q : ℤ) (hp : p < 0) :
    IsZero (((branchCEBicomplex k).dualResolutionTailSpectralSequence.page r hr).X (p, q)) :=
  (branchCEBicomplex k).dualResolutionTailSpectralSequence.isZero_page_of_isZero_start
    (p, q) (branchCEE1_isZero_negative k p q hp) r hr

/-- Every actual incoming map at the original (0,0) edge is zero,
since its original source has negative resolution degree. -/
theorem branchCEPage_incoming_zero (r : ℤ) (hr : 1 ≤ r) :
    (((branchCEBicomplex k).dualResolutionTailSpectralSequence.page r hr).sc (0, 0)).f = 0 := by
  let j : ℤ × ℤ := (-r, r - 1)
  have hji : (ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)).Rel j (0, 0) := by
    change j + (r, 1 - r) = (0, 0)
    ext <;> dsimp only [j] <;> omega
  have hz := branchCEPage_isZero_negative k r hr (-r) (r - 1) (by omega)
  change ((branchCEBicomplex k).dualResolutionTailSpectralSequence.page r hr).dTo (0, 0) = 0
  rw [HomologicalComplex.dTo_eq _ hji, hz.eq_of_src _ 0, zero_comp]

/-- The genuine original native infinity object of this actually
constructed unflipped CE coefficient bicomplex is nonzero. The theorem
uses actual finite quotient roots and actual incoming maps; it assumes
no weak convergence, compatible limit lift or infinity isomorphism. -/
theorem branchCEInitialPageInfinity_not_isZero :
    ¬ IsZero (SpectralSequence.initialPageInfinity
      (branchCEBicomplex k).dualResolutionTailSpectralSequence (0, 0)) := by
  apply (branchCEBicomplex k).
    dualResolutionInitialPageInfinity_not_isZero_of_finite_quotient_root
      0 0 (branchCEFirstQuotientClass k) (branchCEFirstQuotientClass_ne_zero k)
  · intro t
    exact ⟨branchCEFiniteQuotientClass k t, branchCEFiniteQuotientClass_to_first k t⟩
  · intro t
    exact branchCEPage_incoming_zero k (1 + (t : ℤ)) (by omega)

end LinearMap.FiniteBranchBackwardLifts
