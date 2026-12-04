/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Numerical semigroups

A numerical semigroup is an additive submonoid of ℕ with finite complement. Its gaps are
the elements of that complement and its `numericalSemigroupMultiplicity` is its least positive element.
Its integer-valued Frobenius number is its greatest gap, with value `-1` for the full
submonoid. At natural numbers it agrees with Mathlib's `FrobeniusNumber` predicate.

Adapted from the Formal-Math repository's formalization of M. A. Moreno-Frías and J. C. Rosales,
*The ratio-covariety of numerical semigroups with fixed multiplicity and Frobenius number*
(2023), arXiv:2305.02070.
-/

@[expose] public section

namespace AddSubmonoid

/-- An additive submonoid of ℕ is a numerical semigroup if its complement is finite. -/
def IsNumericalSemigroup (S : AddSubmonoid ℕ) : Prop :=
  (S : Set ℕ)ᶜ.Finite

/-- A numerical semigroup is equivalently an additive submonoid containing a final segment. -/
theorem isNumericalSemigroup_iff {S : AddSubmonoid ℕ} :
    S.IsNumericalSemigroup ↔ ∃ c : ℕ, ∀ n ≥ c, n ∈ S := by
  constructor
  · intro hS
    obtain ⟨b, hb⟩ := Set.Finite.bddAbove hS
    refine ⟨b + 1, fun n hn => ?_⟩
    by_contra hm
    exact (Nat.not_le_of_lt hn) (hb (show n ∈ (S : Set ℕ)ᶜ from hm))
  · rintro ⟨c, hc⟩
    exact (Set.finite_Iio c).subset fun n hn => lt_of_not_ge fun h => hn (hc n h)

/-- A finite intersection of numerical semigroups is a numerical semigroup. -/
theorem isNumericalSemigroup_iInf_finset {ι : Type*} (I : Finset ι) {S : ι → AddSubmonoid ℕ}
    (hS : ∀ i ∈ I, (S i).IsNumericalSemigroup) :
    (⨅ i ∈ I, S i).IsNumericalSemigroup := by
  simpa only [IsNumericalSemigroup, AddSubmonoid.coe_iInf, Set.compl_iInter₂, Finset.mem_coe] using
    I.finite_toSet.biUnion hS

/-- The least positive element of an additive submonoid of ℕ, with value `0` for `⊥`. -/
noncomputable def numericalSemigroupMultiplicity (S : AddSubmonoid ℕ) : ℕ :=
  sInf {n : ℕ | 0 < n ∧ n ∈ S}

namespace IsNumericalSemigroup

/-- A numerical semigroup's multiplicity is positive, belongs to the semigroup, and is
at most every positive element of the semigroup. -/
theorem numericalSemigroupMultiplicity_properties {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    0 < S.numericalSemigroupMultiplicity ∧ S.numericalSemigroupMultiplicity ∈ S ∧
      ∀ n : ℕ, 0 < n → n ∈ S → S.numericalSemigroupMultiplicity ≤ n := by
  obtain ⟨c, hc⟩ := isNumericalSemigroup_iff.mp hS
  have hex : {n : ℕ | 0 < n ∧ n ∈ S}.Nonempty :=
    ⟨c + 1, Nat.succ_pos c, hc _ (Nat.le_succ c)⟩
  obtain ⟨hpos, hmem⟩ := Nat.sInf_mem hex
  exact ⟨hpos, hmem, fun _ hn hnS => Nat.sInf_le ⟨hn, hnS⟩⟩

/-- An arbitrary bound selected by classical choice such that every natural number at or
above it belongs to the semigroup. The definition specifies no preferred cutoff. -/
noncomputable def gapBound {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) : ℕ :=
  (isNumericalSemigroup_iff.mp hS).choose

/-- Every natural number at or above the cutoff is in the semigroup. -/
theorem mem_of_gapBound_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {n : ℕ} (hn : hS.gapBound ≤ n) : n ∈ S :=
  (isNumericalSemigroup_iff.mp hS).choose_spec n hn

/-- The finite set of natural numbers outside the semigroup. -/
noncomputable def gaps {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) : Finset ℕ :=
  Set.Finite.toFinset hS

/-- The gaps are precisely the natural numbers outside the semigroup. -/
@[simp] theorem mem_gaps {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {n : ℕ} :
    n ∈ hS.gaps ↔ n ∉ S :=
  Set.Finite.mem_toFinset hS

/-- The greatest gap, or `-1` when the semigroup contains every natural number. -/
noncomputable def frobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) : ℤ :=
  if h : hS.gaps.Nonempty then (hS.gaps.max' h : ℕ) else -1

/-- Each gap is bounded by the Frobenius number. -/
theorem le_frobenius_of_notMem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {n : ℕ} (hn : n ∉ S) : (n : ℤ) ≤ hS.frobenius := by
  have hmem := (hS.mem_gaps).mpr hn
  rw [frobenius, dite_eq_left ⟨n, hmem⟩, Int.ofNat_le]
  exact Finset.le_max' _ _ hmem

/-- The integer Frobenius number agrees with Mathlib's predicate at every natural number. -/
theorem frobenius_eq_natCast_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {n : ℕ} :
    hS.frobenius = (n : ℤ) ↔ FrobeniusNumber n (S : Set ℕ) := by
  change _ ↔ IsGreatest (AddSubmonoid.closure (S : Set ℕ) : Set ℕ)ᶜ n
  rw [AddSubmonoid.closure_eq]
  by_cases hg : hS.gaps.Nonempty
  · have hmax : IsGreatest (S : Set ℕ)ᶜ (hS.gaps.max' hg) :=
      ⟨(hS.mem_gaps).mp (Finset.max'_mem _ hg),
        fun _ hm => Finset.le_max' _ _ ((hS.mem_gaps).mpr hm)⟩
    rw [frobenius, dite_eq_left hg, Int.natCast_inj]
    exact ⟨fun h => h ▸ hmax, hmax.unique⟩
  · rw [frobenius, dite_eq_right hg]
    exact ⟨fun h => by omega, fun h => (hg ⟨n, (hS.mem_gaps).mpr h.1⟩).elim⟩

/-- The value `-1` occurs exactly for the full submonoid of ℕ. -/
@[simp] theorem frobenius_eq_neg_one_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    hS.frobenius = -1 ↔ S = ⊤ := by
  rw [frobenius]
  split
  · rename_i hg
    obtain ⟨n, hn⟩ := hg
    have hgap := (hS.mem_gaps).mp hn
    exact ⟨fun h => by omega, fun h => (hgap (h ▸ AddSubmonoid.mem_top n)).elim⟩
  · rename_i hg
    refine ⟨fun _ => top_unique fun n _ => ?_, fun _ => rfl⟩
    by_contra hn
    exact hg ⟨n, (hS.mem_gaps).mpr hn⟩

end IsNumericalSemigroup

end AddSubmonoid

/-- A generating set with a Frobenius number generates a numerical semigroup. -/
theorem FrobeniusNumber.isNumericalSemigroup_closure {A : Set ℕ} {F : ℕ}
    (hF : FrobeniusNumber F A) : (AddSubmonoid.closure A).IsNumericalSemigroup :=
  (Set.finite_Iic F).subset fun _ hn => hF.2 hn
