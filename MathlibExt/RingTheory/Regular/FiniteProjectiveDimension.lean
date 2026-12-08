-- Author: @toskua
/-
Copyright (c) 2026 @junekim623, Muse. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: @junekim623, Muse
-/
module

public import Mathlib.RingTheory.Regular.ProjectiveDimension
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import MathlibExt.RingTheory.LocalRing.ResidueField.FiniteModuleProjectiveDimension
public import MathlibExt.RingTheory.LocalRing.RegularGeneratingSequence

/-!
# Finite projective dimension over regular rings

The local regularity hypothesis is the existing equality between embedding
dimension and Krull dimension. A regular sequence generating the actual maximal
ideal gives the projective dimension of the actual residue field.

The actual regular generating sequence, residue-field criterion and compact
global patching prove finite projective dimension for every original finite
module under the existing regular-ring hypothesis. The bound may depend on
the module. The ring and module universes remain independent under the
existing smallness condition.

Sources: Weibel, *The K-book*, II.Exercise 6.5 and II.7.8; Stacks Project,
Tags 00OC and 00KU. The quotient-by-regular-sequence dimension calculation
is reused from Mathlib.

The residue-field length proof and the dimension-zero maximal-ideal proof
are promoted byte for byte from the original Hartshorne development by
@junekim623 and Muse, in `RegularLocalRing/ResolutionBounds.lean` and
`RegularLocalRing/DimZero.lean`. Their original textbook declarations remain
compatibility wrappers. The other proofs in this module are by @toskua.
-/

@[expose] public section

noncomputable section

open CategoryTheory IsLocalRing RingTheory.Sequence

universe u v

namespace ModuleCat

section ResidueFieldLength

variable {R : Type u} [CommRing R] [Small.{v} R] [IsLocalRing R] [IsNoetherianRing R]

/-- Residue-field form of the regular-sequence length formula, with the
original proof by @junekim623 and Muse preserved from Hartshorne's
`RegularLocalRing/ResolutionBounds.lean`. -/
theorem projectiveDimension_residueField_eq_length (rs : List R)
    (reg : RingTheory.Sequence.IsRegular R rs)
    (hgen : Ideal.ofList rs = IsLocalRing.maximalIdeal R) :
    projectiveDimension (ModuleCat.of R (IsLocalRing.ResidueField R)) = rs.length := by
  have e : Shrink.{v} (R ⧸ Ideal.ofList rs) ≃ₗ[R] IsLocalRing.ResidueField R :=
    (Shrink.linearEquiv R _).trans (Submodule.quotEquivOfEq _ _ hgen)
  calc projectiveDimension (ModuleCat.of R (IsLocalRing.ResidueField R))
      = projectiveDimension (ModuleCat.of R (Shrink.{v} (R ⧸ Ideal.ofList rs))) :=
        ModuleCat.projectiveDimension_eq_of_linearEquiv e.symm
    _ = rs.length := projectiveDimension_quotient_eq_length rs reg

end ResidueFieldLength

/-- A regular sequence generating the maximal ideal computes the projective
dimension of the residue field on its original module carrier. -/
theorem projectiveDimension_residueField_eq_length_of_regular_generators
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (rs : List R) (hreg : IsRegular R rs)
    (hspan : Ideal.ofList rs = maximalIdeal R) :
    projectiveDimension (ModuleCat.of R (ResidueField R)) =
      (rs.length : WithBot ℕ∞) := by
  exact projectiveDimension_residueField_eq_length.{u, u} rs hreg hspan

/-- Actual regular generators of the maximal ideal bound every original
finite module, without a dimension or resolution premise on that module. -/
theorem hasProjectiveDimensionLE_of_regular_generators
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (rs : List R) (hreg : IsRegular R rs)
    (hspan : Ideal.ofList rs = maximalIdeal R)
    (M : ModuleCat.{v} R) [Module.Finite R M] [Small.{v} R] :
    HasProjectiveDimensionLE M rs.length := by
  have hresidue : HasProjectiveDimensionLE
      (ModuleCat.of R (ResidueField R)) rs.length :=
    (projectiveDimension_le_iff _ _).mp
      (le_of_eq (projectiveDimension_residueField_eq_length_of_regular_generators
        R rs hreg hspan))
  exact hasProjectiveDimensionLE_of_residueField_of_small R rs.length hresidue M

/-- For a finite module over a Noetherian ring, a fixed projective-dimension
bound holds on an open set of prime localizations. The proof uses actual
finite free presentations and their kernel dimension shifts. -/
theorem isOpen_projectiveDimensionLE_locus
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (n : ℕ) (M : ModuleCat.{u} R) [Module.Finite R M] :
    IsOpen {p : PrimeSpectrum R |
      HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) n} := by
  induction n generalizing M with
  | zero =>
      let _ : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
      have hlocus : {p : PrimeSpectrum R |
          HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) 0} =
          Module.freeLocus R M := by
        ext p
        let X := M.localizedModule p.asIdeal.primeCompl
        let _ : Module.FinitePresentation (Localization.AtPrime p.asIdeal) X :=
          FinitePresentation.of_isBaseChange
            (M.localizedModuleMkLinearMap p.asIdeal.primeCompl)
            ((isLocalizedModule_iff_isBaseChange p.asIdeal.primeCompl _ _).mp inferInstance)
        have hfree := Module.mem_freeLocus_of_isLocalization
          p (Localization.AtPrime p.asIdeal) X
          (M.localizedModuleMkLinearMap p.asIdeal.primeCompl)
        constructor
        · intro h
          have hproj : Projective X :=
            (projective_iff_hasProjectiveDimensionLE_zero X).mpr h
          let _ : Module.Projective (Localization.AtPrime p.asIdeal) X := by
            rwa [IsProjective.iff_projective]
          exact hfree.mpr (Module.free_of_flat_of_isLocalRing)
        · intro h
          let _ : Module.Free (Localization.AtPrime p.asIdeal) X := hfree.mp h
          have hproj : Projective X := by
            rw [← IsProjective.iff_projective]
            exact Module.Projective.of_free
          exact (projective_iff_hasProjectiveDimensionLE_zero X).mp hproj
      rw [hlocus]
      exact Module.isOpen_freeLocus
  | succ n ih =>
      obtain ⟨P, _, _, _, _, f, hsurj⟩ := Module.exists_finite_presentation R M
      let S := f.shortComplexKer
      have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hsurj
      have hproj : Projective S.X₂ := inferInstance
      let Sp (p : PrimeSpectrum R) :=
        S.map (ModuleCat.localizedModuleFunctor p.asIdeal.primeCompl)
      have hSp (p : PrimeSpectrum R) : (Sp p).ShortExact :=
        hS.map_of_exact (ModuleCat.localizedModuleFunctor p.asIdeal.primeCompl)
      have hprojp (p : PrimeSpectrum R) : Projective (Sp p).X₂ :=
        (ModuleCat.localizedModuleFunctor p.asIdeal.primeCompl).projective_obj_of_projective hproj
      have hlocus : {p : PrimeSpectrum R |
          HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) (n + 1)} =
          {p : PrimeSpectrum R |
            HasProjectiveDimensionLE (S.X₁.localizedModule p.asIdeal.primeCompl) n} := by
        ext p
        change HasProjectiveDimensionLE (Sp p).X₃ (n + 1) ↔
          HasProjectiveDimensionLE (Sp p).X₁ n
        exact (hSp p).hasProjectiveDimensionLT_X₃_iff n (hprojp p)
      rw [hlocus]
      exact ih S.X₁

/-- Pointwise finite projective dimension at every prime localization gives
a finite bound on the original finite module. Compactness supplies a common
bound for this module without assuming one for the ring. -/
theorem exists_hasProjectiveDimensionLE_of_forall_primeSpectrum
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M]
    (hlocal : ∀ p : PrimeSpectrum R, ∃ n : ℕ,
      HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) n) :
    ∃ n : ℕ, HasProjectiveDimensionLE M n := by
  classical
  let U (n : ℕ) : Set (PrimeSpectrum R) :=
    {p | HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) n}
  have hcover : (Set.univ : Set (PrimeSpectrum R)) ⊆ ⋃ n, U n := by
    intro p _
    obtain ⟨n, hn⟩ := hlocal p
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨s, hs⟩ := IsCompact.elim_finite_subcover
    (isCompact_univ : IsCompact (Set.univ : Set (PrimeSpectrum R)))
    U (fun n => isOpen_projectiveDimensionLE_locus R n M) hcover
  refine ⟨s.sup id, (M.hasProjectiveDimensionLE_iff_forall_primeSpectrum (s.sup id)).mpr ?_⟩
  intro p
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ p))
  obtain ⟨hns, hpd⟩ := Set.mem_iUnion.mp hn
  let _ : HasProjectiveDimensionLE (M.localizedModule p.asIdeal.primeCompl) n := hpd
  exact hasProjectiveDimensionLT_of_ge (M.localizedModule p.asIdeal.primeCompl)
    (n + 1) (s.sup id + 1) (Nat.add_le_add_right (Finset.le_sup (f := id) hns) 1)

/-- Varying actual residue-field bounds at all prime localizations yield
a finite bound on an original finite module in any small module universe. -/
theorem exists_hasProjectiveDimensionLE_of_residueFields
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (hresidue : ∀ p : PrimeSpectrum R, ∃ n : ℕ,
      HasProjectiveDimensionLE
        (ModuleCat.of (Localization.AtPrime p.asIdeal)
          (ResidueField (Localization.AtPrime p.asIdeal))) n)
    (M : ModuleCat.{v} R) [Module.Finite R M] [Small.{v} R] :
    ∃ n : ℕ, HasProjectiveDimensionLE M n := by
  let N : ModuleCat.{u} R := ModuleCat.of R (Module.Finite.repr R M)
  let e : N ≃ₗ[R] M := Module.Finite.reprEquiv R M
  let _ : Module.Finite R N := Module.Finite.equiv e.symm
  have hlocal : ∀ p : PrimeSpectrum R, ∃ n : ℕ,
      HasProjectiveDimensionLE (N.localizedModule p.asIdeal.primeCompl) n := by
    intro p
    obtain ⟨n, hn⟩ := hresidue p
    let _ : Module.Finite (Localization.AtPrime p.asIdeal)
        (N.localizedModule p.asIdeal.primeCompl) := by
      change Module.Finite (Localization p.asIdeal.primeCompl)
        (Shrink.{u} (LocalizedModule p.asIdeal.primeCompl N))
      infer_instance
    exact ⟨n, hasProjectiveDimensionLE_of_residueField
      (Localization.AtPrime p.asIdeal) n hn
      (N.localizedModule p.asIdeal.primeCompl)⟩
  obtain ⟨n, hn⟩ := exists_hasProjectiveDimensionLE_of_forall_primeSpectrum R N hlocal
  let _ : HasProjectiveDimensionLE N n := hn
  exact ⟨n, hasProjectiveDimensionLE_of_linearEquiv (M := N) (N := M) e n⟩

/-- Every original finite module over a regular Noetherian commutative ring
has finite projective dimension. The bound may depend on the module. -/
theorem exists_hasProjectiveDimensionLE_of_isRegularRing
    (R : Type u) [CommRing R] [IsRegularRing R]
    (M : ModuleCat.{v} R) [Module.Finite R M] [Small.{v} R] :
    ∃ n : ℕ, HasProjectiveDimensionLE M n := by
  apply exists_hasProjectiveDimensionLE_of_residueFields R ?_ M
  intro p
  obtain ⟨rs, hreg, hspan⟩ :=
    IsRegularLocalRing.exists_isRegular_generators_maximalIdeal
      (Localization.AtPrime p.asIdeal)
  exact ⟨rs.length, (projectiveDimension_le_iff _ _).mp
    (le_of_eq (projectiveDimension_residueField_eq_length_of_regular_generators
      (Localization.AtPrime p.asIdeal) rs hreg hspan))⟩

end ModuleCat

namespace IsRegularLocalRing

/-- The original dimension-zero proof by @junekim623 and Muse, preserved
from Hartshorne's `RegularLocalRing/DimZero.lean`. -/
private theorem maximalIdeal_eq_bot_of_ringKrullDim_eq_zero_aux
    {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (h : ringKrullDim R = 0) :
    IsLocalRing.maximalIdeal R = ⊥ := by
  have hcast : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞)
      = ((0 : ℕ) : WithBot ℕ∞) := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal, h, Nat.cast_zero]
  have hzero : (IsLocalRing.maximalIdeal R).spanFinrank = 0 :=
    Nat.cast_injective hcast
  exact (Submodule.spanFinrank_eq_zero_iff_eq_bot
    (Ideal.fg_of_isNoetherianRing _)).mp hzero

/-- In dimension zero, the defining regular-local equality forces the
actual maximal ideal to vanish. -/
theorem maximalIdeal_eq_bot_of_ringKrullDim_eq_zero
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 0) :
    maximalIdeal R = ⊥ := by
  exact maximalIdeal_eq_bot_of_ringKrullDim_eq_zero_aux hdim

/-- The residue field has projective dimension zero over a dimension-zero
regular local ring, derived from regularity rather than a dimension-bound input. -/
theorem projectiveDimension_residueField_eq_zero_of_ringKrullDim_eq_zero
    (R : Type u) [CommRing R] [IsRegularLocalRing R]
    (hdim : ringKrullDim R = 0) :
    projectiveDimension (ModuleCat.of R (ResidueField R)) = 0 := by
  have hmax := maximalIdeal_eq_bot_of_ringKrullDim_eq_zero R hdim
  simpa only [List.length_nil, Nat.cast_zero] using
    ModuleCat.projectiveDimension_residueField_eq_length_of_regular_generators
      R [] (IsRegular.nil R R) (by simpa only [Ideal.ofList_nil] using hmax.symm)

end IsRegularLocalRing
