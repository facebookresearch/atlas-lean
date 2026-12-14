/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ListRecovery
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# List recovery and the relaxed generalized Singleton bound

List recovery with one symbol per list is list decoding
(`isListRecoverable_one_iff_isListDecodable`), and a code of rate `R` over an alphabet folded
`s` times attains the relaxed generalized Singleton bound for a list size `L` when it is list
decodable with list size `L` at the radius `(L / (L + 1)) (1 - sR / (s - L + 1))`. With `L`
fixed, that radius tends to the generalized Singleton radius `(L / (L + 1)) (1 - R)` as `s`
grows (`tendsto_relaxedGeneralizedSingletonRadius`).

List recovery itself is `Cslib.CodingTheory.IsListRecoverable`, whose error fraction is the
fraction of coordinates at which a codeword may miss its list, and list decoding is
`MathlibExt.Combinatorics.Coding.ListDecoding.IsListDecodable`, whose radius is a number of
errors rather than a fraction.

## References

* Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve relaxed
  generalized Singleton bounds*, STOC 2025, arXiv:2408.15925.
* C. Shangguan and I. Tamo, *Combinatorial list-decoding of Reed-Solomon codes beyond the
  Johnson radius*, STOC 2020, arXiv:1911.01502.
-/

@[expose] public section

namespace CSLibExt.Coding.RelaxedGeneralizedSingleton

open Finset Cslib.CodingTheory MathlibExt.Combinatorics.Coding.ListDecoding

variable {𝔸 : Type*} [DecidableEq 𝔸] {n e L : ℕ}

/-- The threshold of list recovery at error fraction `e / n`, read on an agreement count `m` at
most `n`: at least `(1 - e/n) n` agreements is at most `e` disagreements. -/
private theorem le_agreement_iff (hn : 0 < n) (m : ℕ) (hm : m ≤ n) :
    (1 - (e : ℝ) / n) * (Fintype.card (Fin n) : ℝ) ≤ (m : ℝ) ↔ n - m ≤ e := by
  rw [Fintype.card_fin, sub_mul, one_mul, div_mul_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)]
  constructor
  · intro h
    have h' : ((n - m : ℕ) : ℝ) ≤ (e : ℝ) := by rw [Nat.cast_sub hm]; linarith
    exact_mod_cast h'
  · intro h
    have h' : ((n - m : ℕ) : ℝ) ≤ (e : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub hm] at h'
    linarith

/-- **List recovery with one symbol per list is list decoding.** For a code of length `n > 0`,
being `(e/n, 1, L)`-list recoverable is being list decodable from `e` errors with list size
`L`: lists of one symbol are a received word, and missing the lists at most `e` times is
lying within Hamming distance `e` of that word.

Source: Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve
relaxed generalized Singleton bounds*, STOC 2025, arXiv:2408.15925, Section 1, where
`(ρ, 1, L)`-list recovery is said to be `(ρ, L)`-list decoding; that the two predicates of
this repository agree is derived here. -/
theorem isListRecoverable_one_iff_isListDecodable [Nonempty 𝔸] (hn : 0 < n)
    (C : Finset (Fin n → 𝔸)) :
    IsListRecoverable C ((e : ℝ) / n) 1 L ↔ IsListDecodable C e L := by
  classical
  constructor
  · intro h y
    refine le_trans (le_of_eq ?_) (h (fun i => {y i}) fun i => by simp)
    refine congrArg Finset.card (filter_congr fun c _ => ?_)
    show (hammingDist y c ≤ e) ↔ _
    have hcard : (univ.filter fun i => c i ∈ ({y i} : Finset 𝔸)).card = n - hammingDist y c := by
      simpa [eq_comm] using card_filter_eq y c
    have hd : hammingDist y c ≤ n := by
      simpa [hammingDist] using card_filter_le (univ : Finset (Fin n)) fun i => y i ≠ c i
    rw [hcard, le_agreement_iff hn _ (Nat.sub_le _ _)]
    omega
  · intro h S hS
    set y : Fin n → 𝔸 := fun i => if hi : (S i).Nonempty then hi.choose else Classical.arbitrary 𝔸
      with hy
    refine le_trans (card_le_card ?_) (h y)
    intro c hc
    obtain ⟨hcC, hcond⟩ := mem_filter.1 hc
    refine mem_filter.2 ⟨hcC, ?_⟩
    have hsub : (univ.filter fun i => c i ∈ S i) ⊆ univ.filter fun i => y i = c i := by
      intro i hi
      obtain ⟨-, hmem⟩ := mem_filter.1 hi
      refine mem_filter.2 ⟨mem_univ i, ?_⟩
      have hne : (S i).Nonempty := ⟨c i, hmem⟩
      have hyi : y i = hne.choose := by simp [hy, hne]
      rw [hyi]
      exact (card_le_one.1 (hS i)) _ hne.choose_spec _ hmem
    have hagree : (univ.filter fun i => c i ∈ S i).card ≤ n - hammingDist y c := by
      simpa [card_filter_eq y c] using card_le_card hsub
    have hd : hammingDist y c ≤ n := by
      simpa [hammingDist] using card_filter_le (univ : Finset (Fin n)) fun i => y i ≠ c i
    have hthr := (le_agreement_iff (e := e) hn _ (le_trans hagree (Nat.sub_le _ _))).1 hcond
    omega

/-- **The relaxed generalized Singleton radius.** For a rate `R`, a folding parameter `s` and a
list size `L`, the fraction `(L / (L + 1)) (1 - sR / (s - L + 1))` of coordinates.

Source: Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve
relaxed generalized Singleton bounds*, STOC 2025, arXiv:2408.15925, Section 1, the radius of
the relaxed generalized Singleton bound. -/
noncomputable def relaxedGeneralizedSingletonRadius (R : ℝ) (s L : ℕ) : ℝ :=
  ((L : ℝ) / (L + 1)) * (1 - (s : ℝ) * R / ((s : ℝ) - L + 1))

/-- **Attaining the relaxed generalized Singleton bound.** A code of length `n` and rate `R`,
over an alphabet folded `s` times, attains the bound for a list size `L` between `1` and `s`
when it is list decodable with list size `L` from the number of errors the relaxed generalized
Singleton radius allows, `⌊ρ n⌋`.

Source: Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve
relaxed generalized Singleton bounds*, STOC 2025, arXiv:2408.15925, Section 1, the property
their folded Reed-Solomon and multiplicity codes are shown to have; the radius is written here
as a number of errors, as list decodability is in this repository. -/
def AttainsRelaxedGeneralizedSingletonBound (C : Finset (Fin n → 𝔸)) (R : ℝ) (s L : ℕ) : Prop :=
  1 ≤ L ∧ L ≤ s ∧ IsListDecodable C ⌊relaxedGeneralizedSingletonRadius R s L * (n : ℝ)⌋₊ L

/-- **The relaxed radius tends to the generalized Singleton radius.** With the list size fixed,
the relaxed generalized Singleton radius tends to `(L / (L + 1)) (1 - R)` as the folding
parameter grows.

Source: Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve
relaxed generalized Singleton bounds*, STOC 2025, arXiv:2408.15925, Section 1, which says the
bound approaches the generalized Singleton bound as the folding parameter grows; the limit is
derived here. -/
theorem tendsto_relaxedGeneralizedSingletonRadius (R : ℝ) (L : ℕ) :
    Filter.Tendsto (fun s : ℕ => relaxedGeneralizedSingletonRadius R s L) Filter.atTop
      (nhds (((L : ℝ) / (L + 1)) * (1 - R))) := by
  have hcast : Filter.Tendsto (fun s : ℕ => (s : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have hden : Filter.Tendsto (fun s : ℕ => (s : ℝ) - L + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ _ (Filter.tendsto_atTop_add_const_right _ _ hcast)
  have h0 : Filter.Tendsto (fun s : ℕ => ((L : ℝ) - 1) / ((s : ℝ) - L + 1)) Filter.atTop
      (nhds 0) := Filter.Tendsto.div_atTop tendsto_const_nhds hden
  have h1 : Filter.Tendsto (fun s : ℕ => (s : ℝ) / ((s : ℝ) - L + 1)) Filter.atTop (nhds 1) := by
    have heq : ∀ᶠ s : ℕ in Filter.atTop,
        (s : ℝ) / ((s : ℝ) - L + 1) = 1 + ((L : ℝ) - 1) / ((s : ℝ) - L + 1) := by
      filter_upwards [hden.eventually_gt_atTop 0] with s hs
      field_simp
      ring
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
    simpa using tendsto_const_nhds.add h0
  have hR : Filter.Tendsto (fun s : ℕ => (s : ℝ) * R / ((s : ℝ) - L + 1)) Filter.atTop
      (nhds R) := by
    simpa [mul_comm, mul_div_assoc, one_mul] using h1.mul_const R
  simpa [relaxedGeneralizedSingletonRadius] using
    (tendsto_const_nhds.sub hR).const_mul ((L : ℝ) / (L + 1))

end CSLibExt.Coding.RelaxedGeneralizedSingleton
