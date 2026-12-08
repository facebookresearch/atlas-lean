-- Author: @toskua
module

public import MathlibExt.RingTheory.LocalRing.CotangentBasisFamily
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Minimal cotangent generators of the original maximal ideal

The chosen cotangent-basis family already generates the maximal ideal of a
Noetherian local ring. This file records the coefficient criterion for a
linear combination of those actual ring elements to belong to the square of
the maximal ideal. It also places the same family in a finite list, retaining
its original entries and its exact cotangent dimension.

The coefficient criterion expresses independence modulo the square of the
maximal ideal. It does not assert regularity of the generating list. Under
`IsRegularLocalRing`, the length is the actual Krull dimension by the defining
regular-local equality.

The cotangent lifts and their spanning proof are reused from
`CotangentBasisFamily`; their existing author and source credits are retained.
The mathematical source is Stacks Project tags 00KU and 00NQ.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open IsLocalRing

universe u

namespace IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

local notation "k" => ResidueField R
local notation "V" => CotangentSpace R
local notation "d" => Module.finrank k V
local notation "m" => maximalIdeal R

/-- A linear combination of the chosen cotangent generators is in the
maximal-ideal square exactly when each coefficient is in the maximal ideal. -/
theorem cotangentFamily_linearCombination_mem_square_iff
    (c : Fin d → R) :
    (∑ i, c i * cotangentFamily R i) ∈ m ^ 2 ↔
      ∀ i, c i ∈ m := by
  let b := Module.finBasis k V
  let v : m := ∑ i, c i • cotangentGenerator R i
  have hv : (v : R) = ∑ i, c i * cotangentFamily R i := by
    simp [v, cotangentFamily, smul_eq_mul]
  have hq : toCotangentSpace R v = ∑ i, residue R (c i) • b i := by
    simp only [v, map_sum, map_smulₛₗ, toCotangentSpace_apply,
      cotangentGenerator_spec, b]
  constructor
  · intro h i
    have hzero : toCotangentSpace R v = 0 := by
      rw [toCotangentSpace_apply, Ideal.toCotangent_eq_zero, hv]
      exact h
    have hcoords : (fun i => residue R (c i)) = 0 := by
      apply b.linearIndependent.fintypeLinearCombination_injective
      change (∑ i, residue R (c i) • b i) = ∑ i, (0 : k) • b i
      rw [← hq, hzero]
      simp
    exact (residue_eq_zero_iff (c i)).mp (congrFun hcoords i)
  · intro h
    apply Ideal.sum_mem
    intro i hi
    rw [pow_two]
    exact Ideal.mul_mem_mul (h i) (cotangentGenerator R i).property

/-- Each chosen cotangent generator has a nonzero class modulo the
maximal-ideal square. -/
theorem cotangentFamily_notMem_square (i : Fin d) :
    cotangentFamily R i ∉ m ^ 2 := by
  intro h
  have hzero : (m).toCotangent (cotangentGenerator R i) = 0 :=
    ((m).toCotangent_eq_zero _).mpr h
  rw [cotangentGenerator_spec] at hzero
  exact (Module.finBasis k V).ne_zero i hzero

/-- Each original ring-valued cotangent generator is nonzero. -/
theorem cotangentFamily_ne_zero (i : Fin d) :
    cotangentFamily R i ≠ 0 := by
  intro h
  exact cotangentFamily_notMem_square R i (h ▸ (m ^ 2).zero_mem)

/-- The chosen ring-valued cotangent generators are pairwise distinct. -/
theorem cotangentFamily_injective : Function.Injective (cotangentFamily R) := by
  intro i j hij
  have hsub : cotangentGenerator R i = cotangentGenerator R j :=
    Subtype.ext hij
  have hcot := congrArg (m).toCotangent hsub
  simp only [cotangentGenerator_spec] at hcot
  exact (Module.finBasis k V).injective hcot

/-- The actual cotangent family, in its original index order, as a finite
list of elements of the ring. -/
def cotangentFamilyList : List R := List.ofFn (cotangentFamily R)

/-- The list contains exactly the original cotangent-basis family. -/
@[simp]
theorem mem_cotangentFamilyList (x : R) :
    x ∈ cotangentFamilyList R ↔ x ∈ Set.range (cotangentFamily R) := by
  simp only [cotangentFamilyList, List.mem_ofFn, Set.mem_range]

/-- The list has the cotangent-space dimension as its length. -/
@[simp]
theorem cotangentFamilyList_length : (cotangentFamilyList R).length = d := by
  simp only [cotangentFamilyList, List.length_ofFn]

/-- The literal list of chosen cotangent generators generates the original
maximal ideal. -/
theorem cotangentFamilyList_span :
    Ideal.ofList (cotangentFamilyList R) = m := by
  change Ideal.span {x | x ∈ cotangentFamilyList R} = m
  rw [show {x | x ∈ cotangentFamilyList R} = Set.range (cotangentFamily R) by
    ext x
    exact mem_cotangentFamilyList R x]
  exact cotangentFamily_span R

/-- The chosen generating list has no repeated entries. -/
theorem cotangentFamilyList_nodup : (cotangentFamilyList R).Nodup := by
  exact List.nodup_ofFn.mpr (cotangentFamily_injective R)

/-- Every entry of the original list is in the maximal ideal and has
nonzero cotangent class. -/
theorem cotangentFamilyList_mem_and_notMem_square
    {x : R} (hx : x ∈ cotangentFamilyList R) : x ∈ m ∧ x ∉ m ^ 2 := by
  obtain ⟨i, rfl⟩ := (mem_cotangentFamilyList R x).mp hx
  exact ⟨(cotangentGenerator R i).property, cotangentFamily_notMem_square R i⟩

/-- Quotienting by an actual element of the maximal ideal with nonzero
cotangent class lowers the minimal number of maximal-ideal generators by
one. The quotient ideal is the image of the original maximal ideal. -/
theorem spanFinrank_map_maximalIdeal_quotient_span_singleton_add_one
    {x : R} (hx : x ∈ m) (hxsq : x ∉ m ^ 2) :
    ((m).map (Ideal.Quotient.mk (Ideal.span {x}))).spanFinrank + 1 =
      (m).spanFinrank := by
  let Q := R ⧸ Ideal.span {x}
  let _ : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hx))
  let _ : IsLocalRing Q :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
      Ideal.Quotient.mk_surjective
  let _ : IsLocalHom (algebraMap R Q) :=
    IsLocalHom.of_surjective (algebraMap R Q) Ideal.Quotient.mk_surjective
  let _ : RingHomSurjective (residue R) := ⟨residue_surjective⟩
  have hk : RingHom.ker (algebraMap R Q) = Ideal.span {x} := Ideal.mk_ker
  have hpull :
      Submodule.comap (m).subtype (RingHom.ker (algebraMap R Q)) =
        Submodule.span R ({⟨x, hx⟩} : Set m) := by
    ext y
    rw [Submodule.mem_comap, hk, ← Ideal.submodule_span_eq,
      Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, Subtype.ext ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, congrArg Subtype.val ha⟩
  have himage :
      (Submodule.comap (m).subtype (RingHom.ker (algebraMap R Q))).map
          (toCotangentSpace R) =
        Submodule.span k ({(m).toCotangent ⟨x, hx⟩} : Set V) := by
    rw [hpull, Submodule.map_span, Set.image_singleton,
      toCotangentSpace_apply]
  have hv : (m).toCotangent ⟨x, hx⟩ ≠ 0 := by
    rwa [ne_eq, Ideal.toCotangent_eq_zero]
  have h := spanFinrank_maximalIdeal_add_finrank_eq_of_surjective
    (R := R) (S := Q) (by exact Ideal.Quotient.mk_surjective)
  rw [himage, finrank_span_singleton hv] at h
  rw [map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective]
  exact h

end IsLocalRing

namespace IsRegularLocalRing

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

/-- In a regular local ring, the actual cotangent generating list has the
original ring's Krull dimension as its length. -/
theorem cotangentFamilyList_length_eq_ringKrullDim :
    ((cotangentFamilyList R).length : WithBot ℕ∞) = ringKrullDim R := by
  rw [cotangentFamilyList_length]
  exact (iff_finrank_cotangentSpace R).mp inferInstance

end IsRegularLocalRing
