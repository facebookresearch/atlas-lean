/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Coding.ListRecovery
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# List recovery and the relaxed generalized Singleton bound

List recovery with one symbol per list is list decoding
(`isListRecoverable_one_iff_isListDecodable`), and a code over an alphabet folded `s` times
attains the relaxed generalized Singleton bound for a list size `L` when it is list decodable
with list size `L` at the radius `(L / (L + 1)) (1 - sR / (s - L + 1))` of its own rate `R`.
With `L` fixed, that radius tends to the generalized Singleton radius `(L / (L + 1)) (1 - R)`
as `s` grows (`tendsto_relaxedGeneralizedSingletonRadius`).

List recovery itself is `Cslib.CodingTheory.IsListRecoverable`, whose error fraction is the
fraction of coordinates at which a codeword may miss its list, and list decoding is
`MathlibExt.Combinatorics.Coding.ListDecoding.IsListDecodable`, whose radius is a number of
errors rather than a fraction. A folded word of `n` blocks of `s` symbols over `F` is a
`Fin n → Fin s → F`, and the rate of a code of such words is
`log_{|F|^s} |C| / n`, as `InformationTheory.generalizedSingletonBound` writes a rate.

## References

* [Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve relaxed
  generalized Singleton bounds*][chenzhang2025relaxed].
* [C. Shangguan and I. Tamo, *Combinatorial list-decoding of Reed-Solomon codes beyond the
  Johnson radius*][shangguantamo2020listdecoding].
-/

@[expose] public section

namespace Cslib.CodingTheory.RelaxedGeneralizedSingleton

open Finset Cslib.CodingTheory MathlibExt.Combinatorics.Coding.ListDecoding

variable {𝔸 : Type*} [DecidableEq 𝔸] {n e L : ℕ}

/-- The threshold of list recovery at error fraction `e / n`, read on an agreement count `m`
at most `n`: at least `(1 - e/n) n` agreements is at most `e` disagreements. -/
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

/-- The main equivalence for a code of positive length over a nonempty alphabet. -/
private theorem isListRecoverable_one_iff_aux [Nonempty 𝔸] (hn : 0 < n)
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

/-- **List recovery with one symbol per list is list decoding.** A code is `(e/n, 1, L)`-list
recoverable exactly when it is list decodable from `e` errors with list size `L`.

Source: [Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve
relaxed generalized Singleton bounds* (Section 1, p. 4)][chenzhang2025relaxed], which defines
`(ρ, ℓ, L)`-list recovery and calls it a natural generalization of list decoding. That the two
predicates of this repository agree at `ℓ = 1` is derived here. -/
theorem isListRecoverable_one_iff_isListDecodable (C : Finset (Fin n → 𝔸)) :
    IsListRecoverable C ((e : ℝ) / n) 1 L ↔ IsListDecodable C e L := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · intro h y
      have h0 := h (fun i => i.elim0) fun i => i.elim0
      rw [filter_true_of_mem (fun c _ => by simp)] at h0
      exact (card_filter_le _ _).trans h0
    · intro h S _
      have h0 := h (fun i => i.elim0)
      rw [filter_true_of_mem (fun c _ => by simp [hammingDist])] at h0
      exact (card_filter_le _ _).trans h0
  · cases isEmpty_or_nonempty 𝔸 with
    | inl _ =>
      have hC : C = ∅ :=
        Finset.eq_empty_of_forall_notMem fun c _ => (IsEmpty.false (c ⟨0, hn⟩)).elim
      subst hC
      simp [IsListRecoverable, IsListDecodable]
    | inr _ => exact isListRecoverable_one_iff_aux hn C

/-- **The relaxed generalized Singleton radius.** For a rate `R`, a folding parameter `s` and a
list size `L`, the fraction `(L / (L + 1)) (1 - sR / (s - L + 1))` of coordinates.

Source: [Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve
relaxed generalized Singleton bounds* (Theorem 1.3, p. 6)][chenzhang2025relaxed], the radius
at which their codes are list decodable. -/
noncomputable def relaxedGeneralizedSingletonRadius (R : ℝ) (s L : ℕ) : ℝ :=
  ((L : ℝ) / (L + 1)) * (1 - (s : ℝ) * R / ((s : ℝ) - L + 1))

/-- **The rate of a code of folded words.** For a code of `n` blocks of `s` symbols over `F`,
the logarithm of its size in the alphabet `Fin s → F`, divided by the length.

Source: [C. Shangguan and I. Tamo, *Combinatorial list-decoding of Reed-Solomon codes beyond
the Johnson radius*][shangguantamo2020listdecoding]; the repository writes a rate this way in
`InformationTheory.generalizedSingletonBound`, and it is restated here for folded words. -/
noncomputable def foldedRate {F : Type*} [Fintype F] {n s : ℕ}
    (C : Finset (Fin n → Fin s → F)) : ℝ :=
  Real.logb (Fintype.card (Fin s → F) : ℝ) (C.card : ℝ) / (n : ℝ)

/-- **Attaining the relaxed generalized Singleton bound.** A code of `n` blocks of `s` symbols
over `F` attains the bound for a list size `L` between `1` and `s` when it is list decodable
with list size `L` from the number of errors the relaxed generalized Singleton radius of its
own rate allows, `⌊ρ n⌋`.

Source: [Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve
relaxed generalized Singleton bounds* (Theorem 1.3, p. 6)][chenzhang2025relaxed], the property
their folded Reed-Solomon and multiplicity codes are shown to have; the radius is written here
as a number of errors, as list decodability is in this repository. -/
def AttainsRelaxedGeneralizedSingletonBound {F : Type*} [Fintype F] [DecidableEq F] {n s : ℕ}
    (C : Finset (Fin n → Fin s → F)) (L : ℕ) : Prop :=
  1 ≤ L ∧ L ≤ s ∧
    IsListDecodable C ⌊relaxedGeneralizedSingletonRadius (foldedRate C) s L * (n : ℝ)⌋₊ L

/-- **The relaxed radius tends to the generalized Singleton radius.** With the list size fixed,
the relaxed generalized Singleton radius tends to `(L / (L + 1)) (1 - R)` as the folding
parameter grows.

Source: [Y. Chen and Z. Zhang, *Explicit folded Reed-Solomon and multiplicity codes achieve
relaxed generalized Singleton bounds* (Theorem 1.3, p. 6)][chenzhang2025relaxed] for the
radius; the limit is derived here. -/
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

end Cslib.CodingTheory.RelaxedGeneralizedSingleton
