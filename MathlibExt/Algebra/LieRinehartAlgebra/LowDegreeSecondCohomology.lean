/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.LieRinehartAlgebra.DegreeTwoDifferential

/-!
# Second Lie–Rinehart cohomology

Second cohomology is the homology of the short complex of one-, two- and
three-cochains over the base ring. The homology projection assigns a class to
each closed two-cochain; the class is zero precisely for degree-one coboundaries.
-/

public section

noncomputable section

open CategoryTheory

namespace LieRinehartCohomology

universe uA uL

variable (R : Type*) [CommRing R] {A : Type uA} {L : Type uL} [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieAlgebra R L]
  [LieRinehartAlgebra R A L]

/-- The short complex of forms in degrees one, two and three has arrows `d₁₂` and `d₂₃`. -/
@[expose] def secondCochainShortComplex : ShortComplex (ModuleCat.{max uA uL} R) :=
  ShortComplex.moduleCatMk (d₁₂ R (A := A) (L := L)) (d₂₃ R) (d₂₃_comp_d₁₂ R)

/-- The first arrow evaluates to the degree-one coboundary. -/
@[simp] lemma secondCochainShortComplex_f (α : OneCochain A L) :
    (secondCochainShortComplex R (A := A) (L := L)).f α = d₁₂ R α := by rfl

/-- The second arrow evaluates to the degree-two coboundary. -/
@[simp] lemma secondCochainShortComplex_g (ω : TwoCochain A L) :
    (secondCochainShortComplex R (A := A) (L := L)).g ω = d₂₃ R ω := by rfl

/-- Second Lie–Rinehart cohomology with coefficients in `A`, as a module over `R`. -/
abbrev lowDegreeH2 : ModuleCat.{max uA uL} R :=
  (secondCochainShortComplex R (A := A) (L := L)).homology

variable {R}

local notation "S" => (secondCochainShortComplex R (A := A) (L := L))

/-- The cycle represented by a two-cochain annihilated by `d₂₃`. -/
def ofClosedTwo (ω : TwoCochain A L) (hω : d₂₃ R ω = 0) : (S).cycles :=
  (S).moduleCatCyclesIso.inv ⟨ω, LinearMap.mem_ker.mpr hω⟩

/-- The underlying form of a cycle constructed from a closed form is that same form. -/
@[simp] lemma iCycles_ofClosedTwo (ω : TwoCochain A L) (hω : d₂₃ R ω = 0) :
    (S).iCycles (ofClosedTwo ω hω) = ω := by
  unfold ofClosedTwo
  rw [ShortComplex.moduleCatCyclesIso_inv_iCycles_apply]

/-- The class in second cohomology obtained by applying the native homology projection. -/
@[expose] def h2Class (ω : TwoCochain A L) (hω : d₂₃ R ω = 0) :
    lowDegreeH2 R (A := A) (L := L) :=
  (S).homologyπ (ofClosedTwo ω hω)

/-- In Mathlib's concrete kernel-modulo-image description of homology, a closed form's
class is the quotient projection of that form in the kernel. -/
lemma moduleCatHomologyIso_h2Class (ω : TwoCochain A L) (hω : d₂₃ R ω = 0) :
    (S).moduleCatHomologyIso.hom (h2Class ω hω) =
      (S).moduleCatLeftHomologyData.π ⟨ω, LinearMap.mem_ker.mpr hω⟩ := by
  let z : LinearMap.ker (S).g.hom := ⟨ω, LinearMap.mem_ker.mpr hω⟩
  change (S).moduleCatHomologyIso.hom (((S).moduleCatCyclesIso.inv ≫ (S).homologyπ) z) = _
  rw [ShortComplex.moduleCatCyclesIso_inv_π]
  exact (S).moduleCatHomologyIso.inv_hom_id_apply _

/-- A closed two-cochain represents zero exactly when it is `d₁₂ α` for a one-cochain `α`. -/
lemma h2Class_eq_zero_iff (ω : TwoCochain A L) (hω : d₂₃ R ω = 0) :
    h2Class ω hω = 0 ↔ ∃ α : OneCochain A L, d₁₂ R α = ω := by
  let z : LinearMap.ker (S).g.hom := ⟨ω, LinearMap.mem_ker.mpr hω⟩
  have inj := (ModuleCat.mono_iff_injective (S).moduleCatHomologyIso.hom).1 inferInstance
  rw [← inj.eq_iff, map_zero, moduleCatHomologyIso_h2Class]
  change Submodule.Quotient.mk z = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨α, congrArg Subtype.val hα⟩
  · rintro ⟨α, hα⟩
    exact ⟨α, Subtype.ext hα⟩

/-- Every second cohomology class has a closed two-cochain representative. -/
lemma exists_h2Class (c : lowDegreeH2 R (A := A) (L := L)) :
    ∃ (ω : TwoCochain A L) (hω : d₂₃ R ω = 0), h2Class ω hω = c := by
  obtain ⟨z, hz⟩ := (ModuleCat.epi_iff_surjective (S).homologyπ).1 inferInstance c
  let ω : TwoCochain A L := (S).iCycles z
  have hω : d₂₃ R ω = 0 :=
    congrArg (fun f : (S).cycles ⟶ (S).X₃ ↦ f z) (S).iCycles_g
  have hcycle : ofClosedTwo ω hω = z := by
    apply (ModuleCat.mono_iff_injective (S).iCycles).1 inferInstance
    exact iCycles_ofClosedTwo ω hω
  exact ⟨ω, hω, by rw [h2Class, hcycle]; exact hz⟩

end LieRinehartCohomology
