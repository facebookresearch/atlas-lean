-- Author: @toskua
module

public import MathlibExt.RingTheory.LocalRing.CotangentGenerators
public import MathlibExt.RingTheory.RegularLocalRing.Basic
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Regular generators of the original maximal ideal

A regular local ring in the sense of Mathlib has embedding dimension equal
to Krull dimension. This file derives an actual regular sequence generating
its original maximal ideal from precisely that condition.

The quotient, domain and minimal-generator regularity proofs reuse Nailin
Guan's original Mathlib #29802 backport, now in the canonical
`MathlibExt.RingTheory.RegularLocalRing.Basic` provider. The original
copyright, upstream commit and textbook compatibility readers are retained.
The existing actual cotangent family spans the maximal ideal and has its
Krull dimension as length. The promoted minimal-generator theorem makes
this particular list regular, without a resolution or dimension-bound input.

The wrapper names and preparation credit remain @toskua's. The endpoints
are Stacks Project tags 00NP and 00NQ; the ring, maximal ideal, residue field
and module structures are the original carriers throughout.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open IsLocalRing RingTheory.Sequence
open scoped Pointwise

universe u

namespace IsRegularLocalRing

variable (R : Type u) [CommRing R] [IsRegularLocalRing R]

/-- An element of the actual maximal ideal with nonzero cotangent class
gives a regular principal quotient under the original regular-local
dimension equality. -/
theorem isRegularLocalRing_quotient_span_singleton
    {x : R} (hx : x ∈ maximalIdeal R)
    (hxsq : x ∉ maximalIdeal R ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  exact (_root_.quotient_span_singleton R hx hxsq).1

/-- The actual cotangent dimension decreases by one under a principal
quotient with nonzero cotangent class. -/
theorem finrank_cotangentSpace_quotient_span_singleton_add_one
    {x : R} (hx : x ∈ maximalIdeal R)
    (hxsq : x ∉ maximalIdeal R ^ 2) :
    let _ : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      isRegularLocalRing_quotient_span_singleton R hx hxsq
    Module.finrank (ResidueField (R ⧸ Ideal.span {x}))
        (CotangentSpace (R ⧸ Ideal.span {x})) + 1 =
      Module.finrank (ResidueField R) (CotangentSpace R) := by
  let _ : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
    isRegularLocalRing_quotient_span_singleton R hx hxsq
  have hc := spanFinrank_map_maximalIdeal_quotient_span_singleton_add_one R hx hxsq
  rw [map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.span {x}))
    Ideal.Quotient.mk_surjective,
    spanFinrank_maximalIdeal_eq_finrank_cotangentSpace,
    spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at hc
  exact hc

/-- In positive cotangent dimension, prime avoidance supplies an actual
maximal-ideal element outside its square and every minimal prime. -/
theorem exists_mem_maximalIdeal_notMem_square_notMem_minimalPrimes
    (hpos : 0 < Module.finrank (ResidueField R) (CotangentSpace R)) :
    ∃ x : R, x ∈ maximalIdeal R ∧ x ∉ maximalIdeal R ^ 2 ∧
      ∀ p ∈ minimalPrimes R, x ∉ p := by
  classical
  let m := maximalIdeal R
  let i : Fin (Module.finrank (ResidueField R) (CotangentSpace R)) := ⟨0, hpos⟩
  have hmnotSq : ¬ m ≤ m ^ 2 := by
    intro hle
    exact cotangentFamily_notMem_square R i
      (hle (cotangentGenerator R i).property)
  have hmnotMin : m ∉ minimalPrimes R := by
    intro hm
    have hheight : m.height = 0 := Ideal.height_eq_zero_iff.mpr hm
    have hdim : ringKrullDim R = 0 := by
      rw [← maximalIdeal_height_eq_ringKrullDim]
      exact_mod_cast hheight
    have hreg := (iff_finrank_cotangentSpace R).mp inferInstance
    rw [hdim] at hreg
    have hz : Module.finrank (ResidueField R) (CotangentSpace R) = 0 := by
      exact_mod_cast hreg
    exact (Nat.ne_of_gt hpos) hz
  let s : Set (Ideal R) := insert (m ^ 2) (minimalPrimes R)
  have hs : s.Finite := (minimalPrimes.finite_of_isNoetherianRing R).insert _
  have hp : ∀ p ∈ s, p ≠ m ^ 2 → p ≠ m ^ 2 → p.IsPrime := by
    intro p hp hne hne'
    rcases hp with rfl | hp
    · exact (hne rfl).elim
    · exact hp.isPrime
  have hnot : ¬ (m : Set R) ⊆ ⋃ p ∈ s, (p : Set R) := by
    rw [Ideal.subset_union_prime_finite hs (m ^ 2) (m ^ 2) hp]
    rintro ⟨p, hp, hmp⟩
    rcases hp with rfl | hp
    · exact hmnotSq hmp
    · have heq : m = p := (maximalIdeal.isMaximal R).eq_of_le hp.isPrime.ne_top hmp
      exact hmnotMin (heq.symm ▸ hp)
  obtain ⟨x, hx, havoid⟩ := Set.not_subset.mp hnot
  refine ⟨x, hx, ?_, ?_⟩
  · intro hxsq
    exact havoid (Set.mem_iUnion₂.mpr ⟨m ^ 2, Set.mem_insert _ _, hxsq⟩)
  · intro p hp hxp
    exact havoid (Set.mem_iUnion₂.mpr ⟨p, Set.mem_insert_of_mem _ hp, hxp⟩)

/-- The promoted domain theorem and the actual canonical minimal cotangent
list give both conclusions from the original regular-local class. -/
theorem isDomain_and_exists_isRegular_generators_maximalIdeal :
    IsDomain R ∧ ∃ rs : List R, IsRegular R rs ∧
      Ideal.ofList rs = maximalIdeal R := by
  refine ⟨_root_.isDomain_of_isRegularLocalRing R, cotangentFamilyList R, ?_, cotangentFamilyList_span R⟩
  exact _root_.isRegular_of_span_eq_maximalIdeal R (cotangentFamilyList R)
    (cotangentFamilyList_span R) (cotangentFamilyList_length_eq_ringKrullDim R)

/-- A regular local ring has an actual regular sequence generating its
original maximal ideal, without a resolution or dimension-bound premise. -/
@[stacks 00NQ "Existence of a regular generating system."]
theorem exists_isRegular_generators_maximalIdeal :
    ∃ rs : List R, IsRegular R rs ∧ Ideal.ofList rs = maximalIdeal R :=
  (isDomain_and_exists_isRegular_generators_maximalIdeal R).2

/-- Every regular local ring is a domain. -/
@[stacks 00NP]
theorem isDomain : IsDomain R :=
  (isDomain_and_exists_isRegular_generators_maximalIdeal R).1

end IsRegularLocalRing
