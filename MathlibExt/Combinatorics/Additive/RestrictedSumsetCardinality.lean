/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.AP.Basic
public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import MathlibExt.Combinatorics.Additive.FinsetAPMembership
import MathlibExt.Combinatorics.Additive.NathansonRestrictedSumset
import MathlibExt.Combinatorics.Additive.YangChen

/-!
# Nathanson's cardinality bound for restricted sumsets

For a nonempty finite set of `k` integers and `1 ≤ h ≤ k`, the `h`-fold restricted sumset has
at least `h * (k - h) + 1` elements. If `k ≥ 5` and `2 ≤ h ≤ k - 2`, equality holds exactly
for arithmetic progressions. The lower bound is the unit-multiplicity case of the Yang–Chen bound;
the converse to Nathanson's inverse theorem follows by affine transport of the consecutive case.

## References

* Mohan, Raj Kumar Mistri, and Ram Krishna Pandey, *Some Direct and Inverse Problems for the
  Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, pp. 1–36,
  Theorem 2, p. 4. https://math.colgate.edu/~integers/y81/y81.pdf
* Melvyn B. Nathanson, *Additive Number Theory: Inverse Problems and the Geometry of Sumsets*,
  Graduate Texts in Mathematics 165, Springer, 1996, Theorems 1.9 and 1.10.
* Quan-Hui Yang and Yong-Gao Chen, *On the cardinality of general h-fold sumsets*, European
  Journal of Combinatorics 47 (2015), pp. 103–114, Section 2.
* `MathlibExt.Combinatorics.Additive.YangChen`,
  `MetaMathlibExt.yangChen_card_generalizedHFoldSumset_ge_and_eq_indices`;
  `MathlibExt.Combinatorics.Additive.NathansonRestrictedSumset`,
  `MetaMathlibExt.nathanson_restrictedSumset_inverse`.
* The affine transport adapts the fixed-multiplicity translation argument in
  `MetaMathlibExt.card_generalizedHFoldSumset_sub_const`
  (`MathlibExt.Combinatorics.Additive.BoundedSubsetSums`).
-/

namespace MetaMathlibExt

open Finset

-- An injective enumeration turns subsets into vectors of zero-one multiplicities.
private lemma restrictedSumset_map_eq_generalized {k : ℕ} (e : Fin k ↪ ℤ) (h : ℕ) :
    restrictedSumset h (univ.map e) = generalizedHFoldSumset e (fun _ => 1) h := by
  classical
  ext x
  simp only [restrictedSumset, powersetCard_map, mem_image, mem_map, mem_powersetCard,
    generalizedHFoldSumset, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨_, ⟨B, ⟨_, hB⟩, rfl⟩, hx⟩
    change ∑ a ∈ B.map e, a = x at hx
    rw [sum_map] at hx
    let s (i : Fin k) : ℕ := if i ∈ B then 1 else 0
    refine ⟨s, ⟨fun i => by simp [s, apply_ite (· ≤ 1)], ?_⟩, ?_⟩
    · simpa [s, sum_ite_mem_eq] using hB
    · calc
        (∑ i, s i • e i) = ∑ i, if i ∈ B then e i else 0 := by
          apply sum_congr rfl
          intro i _
          by_cases hi : i ∈ B <;> simp [s, hi]
        _ = x := (sum_ite_mem_eq B e).trans hx
  · rintro ⟨s, ⟨hs, htotal⟩, hx⟩
    let B := univ.filter fun i => s i = 1
    have hb (i) : (if i ∈ B then 1 else 0) = s i := by
      have hi := hs i
      simp only [B, mem_filter, mem_univ, true_and]
      split <;> omega
    have hsize : B.card = h := by
      calc
        B.card = ∑ i ∈ B, (1 : ℕ) := by simp
        _ = ∑ i, s i := by rw [← sum_ite_mem_eq]; simp only [hb]
        _ = h := htotal
    refine ⟨B.map e, ⟨B, ⟨subset_univ _, hsize⟩, rfl⟩, ?_⟩
    rw [sum_map, ← sum_ite_mem_eq B e]
    convert hx using 2 with i
    rw [← hb i]
    split <;> simp

-- With unit multiplicities the extremal packings are the first and last `h` indices.
private lemma yangChenBound_unit {h k : ℕ} (hhk : h ≤ k) :
    yangChenBound (fun _ : Fin k => 1) h = (h : ℤ) * (k - (h : ℤ)) + 1 := by
  classical
  have huniv : (univ : Finset (Fin k)).map Fin.valEmbedding = range k := by
    ext i
    simp only [mem_map, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.isLt, fun hi => ⟨⟨i, hi⟩, rfl⟩⟩
  have pre (m : ℕ) : (univ.filter fun i : Fin k => i.val < m).map Fin.valEmbedding =
      range (min m k) := by
    change (univ.filter ((· < m) ∘ (Fin.valEmbedding : Fin k ↪ ℕ))).map Fin.valEmbedding = _
    rw [← filter_map, huniv]
    ext i
    simp [lt_min_iff, and_comm]
  have suf (m : ℕ) : (univ.filter fun i : Fin k => m ≤ i.val).map Fin.valEmbedding = Ico m k := by
    change (univ.filter ((m ≤ ·) ∘ (Fin.valEmbedding : Fin k ↪ ℕ))).map Fin.valEmbedding = _
    rw [← filter_map, huniv]
    ext i
    simp [and_comm]
  have preCount (m : ℕ) : (∑ i : Fin k with i.val < m, (1 : ℕ)) = min m k := by
    rw [sum_const, nsmul_eq_mul, mul_one, ← card_map Fin.valEmbedding, pre, card_range]
    rfl
  have sufCount (m : ℕ) : (∑ i : Fin k with m ≤ i.val, (1 : ℕ)) = k - m := by
    rw [sum_const, nsmul_eq_mul, mul_one, ← card_map Fin.valEmbedding, suf, Nat.card_Ico]
    rfl
  have first : Nat.findGreatest (fun m => min m k ≤ h) k = h := by
    exact Nat.findGreatest_eq_iff.mpr ⟨hhk, fun _ => min_le_left _ _,
      fun _ hlt hle hcap => hlt.not_ge (by rwa [min_eq_left hle] at hcap)⟩
  have last : Nat.findGreatest (fun n => k - (k - n) ≤ h) k = h := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨hhk, fun _ => by omega, fun n hn hnk hcap => ?_⟩
    omega
  simp only [yangChenBound, preCount, sufCount, first, last, min_eq_left hhk,
    Nat.sub_sub_self hhk, sub_self, zero_mul, add_zero, sub_zero, Nat.cast_one, mul_one]
  calc
    (∑ i : Fin k with k - h ≤ i.val, (i.val : ℤ)) -
        (∑ i : Fin k with i.val < h, (i.val : ℤ)) + 1 =
        (∑ i ∈ Ico (k - h) k, (i : ℤ)) - (∑ i ∈ range h, (i : ℤ)) + 1 := by
      have hpre := pre h
      rw [min_eq_left hhk] at hpre
      simp only [← suf (k - h), ← hpre, sum_map, Fin.valEmbedding_apply]
    _ = _ := by
      rw [sum_Ico_eq_sum_range, Nat.sub_sub_self hhk]
      push_cast [Nat.cast_sub hhk]
      rw [sum_add_distrib]
      simp [mul_sub]

-- All admissible multiplicity vectors sum to `h`, so an affine change acts on their sums.
private lemma card_generalized_affine {k : ℕ} (h : ℕ) (a d : ℤ) (hd : d ≠ 0) :
    (generalizedHFoldSumset (fun i : Fin k => a + i.val • d) (fun _ => 1) h).card =
      (generalizedHFoldSumset (fun i : Fin k => (i.val : ℤ)) (fun _ => 1) h).card := by
  have himage : generalizedHFoldSumset (fun i : Fin k => a + i.val • d) (fun _ => 1) h =
      (generalizedHFoldSumset (fun i : Fin k => (i.val : ℤ)) (fun _ => 1) h).image
        (fun x => (h : ℤ) * a + x * d) := by
    simp only [generalizedHFoldSumset, image_image]
    apply image_congr
    intro s hs
    have hsum : ∑ i, s i = h := (mem_filter.mp hs).2
    simp only [Function.comp_apply, nsmul_eq_mul, mul_add, ← mul_assoc, sum_add_distrib,
      ← sum_mul, ← Nat.cast_sum, hsum]
  rw [himage, card_image_of_injective]
  exact fun _ _ heq => mul_right_cancel₀ hd (add_left_cancel heq)

private lemma exists_pos_step {A : Finset ℤ} (hA : 2 ≤ A.card)
    (hap : (A : Set ℤ).IsAPOfLength A.card) :
    ∃ a d : ℤ, 0 < d ∧ (A : Set ℤ).IsAPOfLengthWith A.card a d := by
  obtain ⟨a, d, hcard, hterms⟩ := hap
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · let b := a + (A.card - 1) • d
    refine ⟨b, -d, by omega, Finset.isAPOfLengthWith_of_eq_image_range rfl ?_⟩
    ext x
    have hmem : x ∈ A ↔ ∃ i : ℕ, i < A.card ∧ a + i • d = x := by
      change x ∈ (A : Set ℤ) ↔ _
      rw [hterms]
      simp
    rw [hmem]
    simp only [mem_image, mem_range]
    have reverse (i : ℕ) (hi : i < A.card) : b + (A.card - 1 - i) • (-d) = a + i • d := by
      simp only [b, nsmul_eq_mul, Nat.cast_sub (show i ≤ A.card - 1 by omega), mul_neg,
        sub_mul, neg_sub]
      omega
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨A.card - 1 - i, by omega, reverse i hi⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨A.card - 1 - i, by omega, ?_⟩
      rw [← reverse (A.card - 1 - i) (by omega), Nat.sub_sub_self (by omega : i ≤ A.card - 1)]
  · have hsub : A ⊆ {a} := by
      intro x hx
      have hx' : x ∈ (A : Set ℤ) := hx
      rw [hterms] at hx'
      obtain ⟨i, _, rfl⟩ := hx'
      simp
    have := card_le_card hsub
    simp at this
    omega
  · exact ⟨a, d, hd, hcard, hterms⟩

/-- **Nathanson's bound for restricted sumsets and its inverse.** Let $A$ be a nonempty finite
set of $k$ integers and let $h$ be a natural number with $1 \le h \le k$. Then the restricted
sumset $h^{\wedge} A$ has at least $hk - h^2 + 1$ elements. Moreover, if $k \ge 5$ and
$2 \le h \le k - 2$, then $h^{\wedge} A$ has exactly $hk - h^2 + 1$ elements if and only if there
are integers $a$ and $d > 0$ such that $A$ is the arithmetic progression of length $k$ with
first term $a$ and difference $d$, that is, $A = \{a + nd : 0 \le n < k\}$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 2. -/
public theorem card_restrictedSumset_ge_and_eq_iff_ap
    (h : ℕ) (A : Finset ℤ) (hA : A.Nonempty) (hh : 1 ≤ h) (hhA : h ≤ A.card) :
    ((restrictedSumset h A).card : ℤ) ≥ (h : ℤ) * A.card - (h : ℤ) ^ 2 + 1 ∧
    (5 ≤ A.card → 2 ≤ h → h ≤ A.card - 2 →
      (((restrictedSumset h A).card : ℤ) = (h : ℤ) * A.card - (h : ℤ) ^ 2 + 1 ↔
        ∃ a d : ℤ, 0 < d ∧ (A : Set ℤ).IsAPOfLengthWith A.card a d)) := by
  have _ := hA
  obtain ⟨hlower, heq⟩ := yangChen_card_generalizedHFoldSumset_ge_and_eq_indices
    (fun _ : Fin A.card => 1) (by simp) h (by omega) (by simpa using hhA)
  have hbound : yangChenBound (fun _ : Fin A.card => 1) h = (h : ℤ) * A.card - (h : ℤ) ^ 2 + 1 := by
    rw [yangChenBound_unit hhA, mul_sub, pow_two]
  rw [hbound] at hlower heq
  constructor
  · have htransport := restrictedSumset_map_eq_generalized (A.orderEmbOfFin rfl).toEmbedding h
    rw [map_orderEmbOfFin_univ] at htransport
    rw [htransport]
    exact hlower _ (A.orderEmbOfFin rfl).strictMono
  · intro hk hh₂ hhk
    constructor
    · intro hext
      have hnat : (restrictedSumset h A).card = h * A.card - h ^ 2 + 1 := by
        have hn : h ^ 2 ≤ h * A.card := by
          rw [pow_two]
          exact Nat.mul_le_mul_left _ hhA
        apply Int.ofNat_inj.mp
        simpa only [Nat.cast_add, Nat.cast_sub hn, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
          using hext
      exact exists_pos_step (by omega) (nathanson_restrictedSumset_inverse A hk h hh₂ hhk hnat)
    · rintro ⟨a, d, hd, _, hterms⟩
      let f (i : Fin A.card) := a + i.val • d
      have hf : StrictMono f := by
        intro i j hij
        have hij' : (i.val : ℤ) < j.val := by exact_mod_cast hij
        simpa only [f, nsmul_eq_mul] using add_lt_add_right (Int.mul_lt_mul_of_pos_right hij' hd) a
      let e : Fin A.card ↪ ℤ := ⟨f, hf.injective⟩
      have henum : univ.map e = A := by
        ext x
        change x ∈ univ.map e ↔ x ∈ (A : Set ℤ)
        rw [hterms]
        simp only [mem_map, mem_univ, true_and, Set.mem_ofPred_eq, ENat.natCast_lt_natCast,
          exists_prop]
        exact ⟨fun ⟨i, hi⟩ => ⟨i.val, i.isLt, hi⟩, fun ⟨i, hi, hx⟩ => ⟨⟨i, hi⟩, hx⟩⟩
      have htransport := restrictedSumset_map_eq_generalized e h
      rw [henum] at htransport
      rw [htransport]
      change ((generalizedHFoldSumset f (fun _ => 1) h).card : ℤ) = _
      rw [card_generalized_affine h a d hd.ne']
      exact heq

end MetaMathlibExt
