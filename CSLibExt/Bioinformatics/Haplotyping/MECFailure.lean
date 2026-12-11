/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Haplotyping.MaxSumMessagePassing
public import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# When an erroneous majority defeats minimum error correction

Majidian, Kahaei and de Ridder, *Minimum error correction-based haplotype assembly:
Considerations for long read data*, PLOS ONE 15 (2020),
<https://doi.org/10.1371/journal.pone.0234470>, equations (4)–(9) and S1 Appendix B–C.

MEC minimizes over the two possible origins of **each** read. A majority of errors at one
site gives a strictly better haplotype if every read is at least as close to its true copy
as to the other. Without that premise, completely inverted reads can be reassigned at no cost.
The fixed-origin score, not the minimized score, is additive over sites.

On a fixed observation mask the independent bi-substitution model gives the probability of
**no strict majority** at any site, including ties. This law neither conditions on the per-read
premise nor measures recovery of the true pair. Its parameter is not the likelihood metadata
of the read matrix. All counts use actual observations, never the spans across gaps.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Haplotyping.ReadData

open Finset

variable {n m : ℕ} (D : ReadData n m)

/-- Number of observed alleles in read `i` that disagree with copy `b` of haplotype `h`. -/
def rowFlips (h : Fin m → Bool) (i : Fin n) (b : Bool) : ℕ :=
  #{j ∈ D.covered i | D.allele i j ≠ some (xor (h j) b)}

/-- The MEC score of a candidate, allowing each read to choose either copy. -/
def profiledMEC (h : Fin m → Bool) : ℕ :=
  ∑ i, min (D.rowFlips h i false) (D.rowFlips h i true)

private lemma rowMin_le (h : Fin m → Bool) (i : Fin n) (b : Bool) :
    min (D.rowFlips h i false) (D.rowFlips h i true) ≤ D.rowFlips h i b := by
  cases b
  · exact min_le_left ..
  · exact min_le_right ..

/-- The row minima give a lower bound for every joint assignment with this haplotype. -/
theorem profiledMEC_le_flips (h : Fin m → Bool) (s : Fin n → Bool) :
    D.profiledMEC h ≤ D.flips h s :=
  sum_le_sum fun i _ => D.rowMin_le h i (s i)

/-- The lower bound is attained by choosing a minimizing origin independently in each row. -/
theorem exists_flips_eq_profiledMEC (h : Fin m → Bool) :
    ∃ s, D.flips h s = D.profiledMEC h := by
  refine ⟨fun i => decide (D.rowFlips h i true < D.rowFlips h i false), ?_⟩
  apply sum_congr rfl
  intro i _
  change D.rowFlips h i _ = min _ _
  by_cases hi : D.rowFlips h i true < D.rowFlips h i false
  · simp [hi, min_eq_right hi.le]
  · simp [hi, min_eq_left (le_of_not_gt hi)]

/-- A haplotype belongs to a joint MEC solution exactly when it minimizes the row-profiled score. -/
theorem exists_isMEC_iff (h : Fin m → Bool) :
    (∃ s, D.IsMEC h s) ↔ ∀ g, D.profiledMEC h ≤ D.profiledMEC g := by
  constructor
  · rintro ⟨s, hs⟩ g
    obtain ⟨t, ht⟩ := D.exists_flips_eq_profiledMEC g
    exact (D.profiledMEC_le_flips h s).trans ((hs g t).trans ht.le)
  · intro hh
    obtain ⟨s, hs⟩ := D.exists_flips_eq_profiledMEC h
    exact ⟨s, fun g t => hs.le.trans ((hh g).trans (D.profiledMEC_le_flips g t))⟩

/-- If `a` is never `none` on `S`, each `x ∈ S` mismatches exactly one of `some (!f x)` and
`some (f x)`, so the two mismatch counts add up to `#S`. -/
private lemma card_ne_some_not_add_card_ne_some {ι : Type*} (S : Finset ι)
    (a : ι → Option Bool) (f : ι → Bool) (ha : ∀ x ∈ S, a x ≠ none) :
    #{x ∈ S | a x ≠ some (!f x)} + #{x ∈ S | a x ≠ some (f x)} = #S := by
  rw [← S.card_filter_add_card_filter_not (fun x : ι => a x ≠ some (!f x))]
  congr 2
  refine filter_congr fun x hx => ?_
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (ha x hx)
  cases b <;> cases f x <;> simp [hb]

/-- Opposite copies partition the observed cells into mismatches and matches. -/
theorem rowFlips_add_not (h : Fin m → Bool) (i : Fin n) (b : Bool) :
    D.rowFlips h i b + D.rowFlips h i (!b) = (D.covered i).card := by
  simpa [rowFlips] using card_ne_some_not_add_card_ne_some (D.covered i) (D.allele i)
    (fun j => xor (h j) (!b)) fun j hj => D.mem_covered.1 hj

/-- The true origins attain the profile precisely when at most half of each read is wrong.
Equality is allowed: either assignment of a tied row gives the same score. -/
theorem profiledMEC_eq_flips_iff (h : Fin m → Bool) (s : Fin n → Bool) :
    D.profiledMEC h = D.flips h s ↔ ∀ i, 2 * D.rowFlips h i (s i) ≤ (D.covered i).card := by
  change (∑ i, min _ _) = (∑ i, D.rowFlips h i (s i)) ↔ _
  rw [sum_eq_sum_iff_of_le (fun i _ => D.rowMin_le h i (s i))]
  simp only [mem_univ, forall_const]
  apply forall_congr'
  intro i
  have hw := D.rowFlips_add_not h i (s i)
  cases hs : s i <;> simp only [hs, Bool.not_false, Bool.not_true] at hw ⊢ <;> omega

/-- Complementing a candidate exchanges the two choices in each row. -/
theorem profiledMEC_not (h : Fin m → Bool) :
    D.profiledMEC (fun j => !h j) = D.profiledMEC h := by
  unfold profiledMEC rowFlips
  simp [min_comm]

/-- Reads with a recorded allele at `k`. Their cardinality is the observed depth at this site. -/
def observedReads (k : Fin m) : Finset (Fin n) := {i | k ∈ D.covered i}

/-- Bi-substitutions at one site relative to the specified true haplotype and read origins. -/
def siteErrors (h : Fin m → Bool) (s : Fin n → Bool) (k : Fin m) : ℕ :=
  #{i ∈ D.observedReads k | D.allele i k ≠ some (xor (h k) (s i))}

/-- At fixed origins, counting mismatches by row or by column gives the same total. -/
theorem flips_eq_sum_siteErrors (h : Fin m → Bool) (s : Fin n → Bool) :
    D.flips h s = ∑ j, D.siteErrors h s j := by
  simp only [flips, siteErrors, observedReads, covered, filter_filter, card_filter]
  rw [sum_comm]
  simp only [sum_filter, mem_filter, mem_univ, true_and, ite_and]

private lemma siteErrors_flip_add (h : Fin m → Bool) (s : Fin n → Bool) (k : Fin m) :
    D.siteErrors (Function.update h k (!h k)) s k + D.siteErrors h s k =
      (D.observedReads k).card := by
  simpa [siteErrors] using card_ne_some_not_add_card_ne_some (D.observedReads k)
    (fun i => D.allele i k) (fun i => xor (h k) (s i))
    fun i hi => D.mem_covered.1 (mem_filter.mp hi).2

/-- Exact comparison at *fixed* origins: mismatches in the flipped column become matches
and matches become mismatches. -/
theorem flips_update_add (h : Fin m → Bool) (s : Fin n → Bool) (k : Fin m) :
    D.flips (Function.update h k (!h k)) s + 2 * D.siteErrors h s k =
      D.flips h s + (D.observedReads k).card := by
  rw [D.flips_eq_sum_siteErrors, D.flips_eq_sum_siteErrors,
    ← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ (D.siteErrors h s) (mem_univ k)]
  have he : ∑ j ∈ univ.erase k, D.siteErrors (Function.update h k (!h k)) s j =
      ∑ j ∈ univ.erase k, D.siteErrors h s j := by
    exact sum_congr rfl fun j hj => by simp [siteErrors, ne_of_mem_erase hj]
  rw [he]
  have := D.siteErrors_flip_add h s k
  omega

/-- If each read has at most half its observed calls wrong relative to its true copy, a strict
error majority at `k` gives a lower MEC after the reads may choose their copies anew. -/
theorem profiledMEC_update_lt (h : Fin m → Bool) (s : Fin n → Bool) (k : Fin m)
    (hrow : ∀ i, 2 * D.rowFlips h i (s i) ≤ (D.covered i).card)
    (hsite : (D.observedReads k).card < 2 * D.siteErrors h s k) :
    D.profiledMEC (Function.update h k (!h k)) < D.profiledMEC h := by
  rw [(D.profiledMEC_eq_flips_iff h s).2 hrow]
  apply (D.profiledMEC_le_flips _ s).trans_lt
  have := D.flips_update_add h s k
  omega

/-- Suppose every read is at least as close to its true copy as to the opposite copy (ties
allowed). If a strict majority of the observed calls at one site are erroneous, neither member
of the true complementary pair can occur in a joint MEC solution, for any assignment of origins. -/
theorem not_isMEC_of_site_majority (h : Fin m → Bool) (s : Fin n → Bool) (k : Fin m)
    (hrow : ∀ i, 2 * D.rowFlips h i (s i) ≤ (D.covered i).card)
    (hsite : (D.observedReads k).card < 2 * D.siteErrors h s k) (t : Fin n → Bool) :
    ¬ D.IsMEC h t ∧ ¬ D.IsMEC (fun j => !h j) t := by
  have hlt := D.profiledMEC_update_lt h s k hrow hsite
  constructor <;> intro hmin
  · exact hlt.not_ge ((D.exists_isMEC_iff _).1 ⟨t, hmin⟩ _)
  · have hle := (D.exists_isMEC_iff _).1 ⟨t, hmin⟩ (Function.update h k (!h k))
    rw [D.profiledMEC_not] at hle
    exact hlt.not_ge hle

open MeasureTheory ProbabilityTheory
open scoped unitInterval

/-- An error realization selects some of the reads *observed* at each site. There is no
coordinate at a missing entry, even if the read spans the site. -/
abbrev ErrorPattern := (j : Fin m) → Set (D.observedReads j)

/-- Generate the observed calls on the same mask by inverting exactly the sampled entries.
The auxiliary likelihood metadata is copied unchanged, not used to draw errors. -/
noncomputable def withErrors (h : Fin m → Bool) (s : Fin n → Bool) (e : D.ErrorPattern) :
    ReadData n m := by
  classical
  refine { D with
    allele := fun i j => if hi : i ∈ D.observedReads j then
      some (xor (xor (h j) (s i)) (decide (⟨i, hi⟩ ∈ e j))) else none
    covers := ?_ }
  intro i
  obtain ⟨j, hj⟩ := D.covered_nonempty i
  exact ⟨j, by simp [observedReads, hj]⟩

private lemma observedReads_withErrors (h : Fin m → Bool) (s : Fin n → Bool)
    (e : D.ErrorPattern) (j : Fin m) :
    (D.withErrors h s e).observedReads j = D.observedReads j := by
  classical
  ext i
  simp [observedReads, covered, withErrors]

/-- Counting mismatches of the generated calls against their true copies counts exactly the
selected cells, with no dependence on their original allele values or error metadata. -/
theorem siteErrors_withErrors (h : Fin m → Bool) (s : Fin n → Bool) (e : D.ErrorPattern)
    (j : Fin m) : (D.withErrors h s e).siteErrors h s j = (e j).ncard := by
  classical
  rw [siteErrors, D.observedReads_withErrors]
  rw [Set.ncard_eq_toFinset_card']
  apply card_bij (fun i hi => (⟨i, (mem_filter.mp hi).1⟩ : D.observedReads j))
  · intro i hi
    obtain ⟨hi, hne⟩ := mem_filter.mp hi
    by_contra hn
    simp only [Set.mem_toFinset] at hn
    simp [withErrors, hi, hn] at hne
  · intro a _ b _ hab
    exact congrArg Subtype.val hab
  · rintro ⟨i, hi⟩ he
    simp only [Set.mem_toFinset] at he
    exact ⟨i, mem_filter.mpr ⟨hi, by simp [withErrors, hi, he]⟩, rfl⟩

/-- Independent Bernoulli errors on observed cells. Within each column `setBernoulli` is the
product of Bernoulli membership bits on its observing reads; columns are drawn independently. -/
noncomputable def errorLaw (p : I) : Measure D.ErrorPattern :=
  Measure.pi fun j => setBernoulli (Set.univ : Set (D.observedReads j)) p

instance (p : I) : IsProbabilityMeasure (D.errorLaw p) := by
  unfold errorLaw
  infer_instance

private lemma prob_half {α : Type*} [Fintype α] (p : I) :
    (setBernoulli (Set.univ : Set α) p).real {t | 2 * t.ncard ≤ Fintype.card α} =
      ∑ a ∈ range (Fintype.card α / 2 + 1),
        ((Fintype.card α).choose a : ℝ) * (p : ℝ) ^ a * (1 - p : ℝ) ^ (Fintype.card α - a) := by
  classical
  let r := range (Fintype.card α / 2 + 1)
  have hr : {t : Set α | 2 * t.ncard ≤ Fintype.card α} = Set.ncard ⁻¹' (r : Set ℕ) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_coe, r, mem_range]
    omega
  rw [hr, ← map_measureReal_apply measurable_ncard (Set.to_countable _).measurableSet,
    ← sum_measureReal_singleton r]
  apply sum_congr rfl
  intro a _
  simpa [Set.ncard_univ] using map_ncard_setBernoulli_real_singleton
    (Set.finite_univ : (Set.univ : Set α).Finite) p a

/-- With independent Bernoulli errors of common probability `p` on the observed cells of a
fixed mask, the probability of no strict error majority is the product of the per-site binomial
lower tails. Ties count toward the event, and an unobserved site contributes one. This is not
a recovery probability and does not condition on the true read origins minimizing the score. -/
theorem prob_no_site_majority (h : Fin m → Bool) (s : Fin n → Bool) (p : I) :
    (D.errorLaw p).real {e | ∀ j, 2 * (D.withErrors h s e).siteErrors h s j ≤
        (D.observedReads j).card} =
      ∏ j, ∑ a ∈ range ((D.observedReads j).card / 2 + 1),
        ((D.observedReads j).card.choose a : ℝ) * (p : ℝ) ^ a *
          (1 - p : ℝ) ^ ((D.observedReads j).card - a) := by
  classical
  simp only [siteErrors_withErrors]
  let A (j : Fin m) := {t : Set (D.observedReads j) | 2 * t.ncard ≤ (D.observedReads j).card}
  have he : {e : D.ErrorPattern | ∀ j, 2 * (e j).ncard ≤ (D.observedReads j).card} =
      Set.univ.pi A := by ext e; simp [A]
  rw [he, errorLaw, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro j _
  simpa [A, measureReal_def] using prob_half (α := D.observedReads j) p

end Cslib.Bioinformatics.Haplotyping.ReadData
