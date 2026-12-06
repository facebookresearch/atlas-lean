/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPOneExtra
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Restricted signed sums of a zero-based arithmetic progression

For a strictly increasing, nonnegative integer progression of length $k$ starting at zero,
with positive common difference and $4 \le h \le k-1$, the restricted signed $h$-fold sumset
has cardinality $2hk-h(h+1)+1$. After removing the common difference, we bound the sums by
the sum of the largest $h$ indices and fill the interval by adjoining successive indices.

## References

* Mohan, Raj Kumar Mistri, and Ram Krishna Pandey, *Some Direct and Inverse Problems for the
  Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, pp. 1–36,
  Theorem 4 (pp. 7–8), https://math.colgate.edu/~integers/y81/y81.pdf.
* `MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetAPOneExtra`:
  the calculation from adjacent terms follows `orderedFinset_eq_ap`, and the support transport
  in `signed_image_mul` follows `mem_ap_signed`.
-/

open Finset

namespace MetaMathlibExt

private def indices (k : ℕ) : Finset ℤ := Ico 0 (k : ℤ)

private def topIndices (h k : ℕ) : Finset ℤ := Ico ((k : ℤ) - h) (k : ℤ)

private def topSum (h k : ℕ) : ℤ := ∑ x ∈ topIndices h k, x

private theorem twice_topSum (h k : ℕ) :
    2 * topSum h k = 2 * (h : ℤ) * k - (h : ℤ) * (h + 1) := by
  induction h with
  | zero => simp [topSum, topIndices]
  | succ h ih =>
    have he : topIndices (h + 1) k = insert ((k : ℤ) - h - 1) (topIndices h k) := by
      ext i
      simp only [topIndices, mem_Ico, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have hn : (k : ℤ) - h - 1 ∉ topIndices h k := by
      simp [topIndices]
    rw [topSum, he, sum_insert hn]
    change 2 * (∑ x ∈ topIndices h k, x) = _ at ih
    push_cast
    linarith only [ih]

private theorem sum_le_topSum {h k : ℕ} {s : Finset ℤ} (hs : s ⊆ indices k)
    (hc : s.card = h) : (∑ i ∈ s, i) ≤ topSum h k := by
  let T := topIndices h k
  have hcT : T.card = h := by simp [T, topIndices, Int.card_Ico]
  have hc' : (s \ T).card = (T \ s).card := card_sdiff_comm (hc.trans hcT.symm)
  have hlo : (∑ i ∈ s \ T, i) ≤ ∑ _i ∈ s \ T, ((k : ℤ) - h) := by
    apply sum_le_sum
    intro i hi
    have hik := (mem_Ico.mp (hs (mem_sdiff.mp hi).1)).2
    have hn := (mem_sdiff.mp hi).2
    simp only [T, topIndices, mem_Ico, hik, and_true] at hn
    omega
  have hhi : (∑ _i ∈ T \ s, ((k : ℤ) - h)) ≤ ∑ i ∈ T \ s, i :=
    sum_le_sum fun i hi => (mem_Ico.mp (mem_sdiff.mp hi).1).1
  have hdiff : (∑ i ∈ s \ T, i) ≤ ∑ i ∈ T \ s, i :=
    hlo.trans (by simpa only [sum_const, nsmul_eq_mul, hc'] using hhi)
  have hs' := sum_sdiff (f := fun i : ℤ => i) (inter_subset_left : s ∩ T ⊆ s)
  have hT' := sum_sdiff (f := fun i : ℤ => i) (inter_subset_right : s ∩ T ⊆ T)
  simp only [sdiff_inter_self_left, sdiff_inter_self_right] at hs' hT'
  change (∑ i ∈ s, i) ≤ ∑ i ∈ T, i
  linarith only [hs', hT', hdiff]

private theorem abs_le_topSum {h k : ℕ} {x : ℤ} (hx : x ∈ restrictedSignedSumset h (indices k)) :
    |x| ≤ topSum h k := by
  simp only [restrictedSignedSumset, mem_image, mem_sigma, mem_powersetCard, mem_powerset,
    Sigma.exists] at hx
  obtain ⟨s, n, ⟨⟨hs, hc⟩, hn⟩, rfl⟩ := hx
  have hnonneg (i : ℤ) (hi : i ∈ s) : 0 ≤ i := (mem_Ico.mp (hs hi)).1
  have hn₀ : 0 ≤ ∑ i ∈ n, i := sum_nonneg fun i hi => hnonneg i (hn hi)
  have hns : (∑ i ∈ n, i) ≤ ∑ i ∈ s, i :=
    sum_le_sum_of_subset_of_nonneg hn fun i hi _ => hnonneg i hi
  have htop := sum_le_topSum hs hc
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Negation preserves restricted signed sumset membership.** If $x$ lies in the restricted
signed $h$-fold sumset of a finite set of integers $A$, then so does $-x$. -/
public theorem signed_neg {h : ℕ} {A : Finset ℤ} {x : ℤ} (hx : x ∈ restrictedSignedSumset h A) :
    -x ∈ restrictedSignedSumset h A := by
  obtain ⟨c, hc, hcount, rfl⟩ := (mem_restrictedSignedSumset_iff h A x).mp hx
  refine (mem_restrictedSignedSumset_iff h A _).mpr ⟨fun i => -c i, ?_, ?_, ?_⟩
  · intro i hi
    rcases hc i hi with h | h | h <;> simp [h]
  · simpa only [abs_neg] using hcount
  · simp [neg_mul, sum_neg_distrib]

private theorem indices_succ (k : ℕ) : indices (k + 1) = insert (k : ℤ) (indices k) := by
  ext i
  simp only [indices, mem_Ico, mem_insert, Nat.cast_add, Nat.cast_one]
  omega

private theorem signed_add_last {h k : ℕ} {x : ℤ}
    (hx : x ∈ restrictedSignedSumset h (indices k)) :
    x + k ∈ restrictedSignedSumset (h + 1) (indices (k + 1)) := by
  have hlast : (k : ℤ) ∉ indices k := by simp [indices]
  rw [indices_succ]
  simp only [restrictedSignedSumset, mem_image, mem_sigma, mem_powersetCard, mem_powerset,
    Sigma.exists] at hx ⊢
  obtain ⟨s, n, ⟨⟨hs, hc⟩, hn⟩, rfl⟩ := hx
  have hnot : (k : ℤ) ∉ s := fun hm => hlast (hs hm)
  refine ⟨insert (k : ℤ) s, n, ⟨⟨insert_subset_insert _ hs, ?_⟩, ?_⟩, ?_⟩
  · rw [card_insert_of_notMem hnot, hc]
  · exact hn.trans (subset_insert _ _)
  · rw [sum_insert hnot]
    ring

private theorem short_interval {h : ℕ} (hh : 4 ≤ h) {x : ℤ} (hx : |x| ≤ topSum h (h + 1)) :
    x ∈ restrictedSignedSumset h (indices (h + 1)) := by
  induction h, hh using Nat.le_induction generalizing x with
  | base =>
    have htop : topSum 4 5 = 10 := by have := twice_topSum 4 5; norm_num at this; omega
    rw [htop] at hx
    have hbase : Icc (-10 : ℤ) 10 ⊆ restrictedSignedSumset 4 (indices 5) := by decide +kernel
    exact hbase (mem_Icc.mpr (abs_le.mp hx))
  | succ h hh ih =>
    have htop : topSum (h + 1) (h + 1 + 1) = topSum h (h + 1) + (h + 1 : ℕ) := by
      have h₁ := twice_topSum (h + 1) (h + 1 + 1)
      have h₂ := twice_topSum h (h + 1)
      push_cast at h₁ h₂ ⊢
      linarith only [h₁, h₂]
    have hm : ((h : ℤ) + 1) ≤ topSum h (h + 1) := by
      have hsum := twice_topSum h (h + 1)
      push_cast at hsum
      have hprod := mul_nonneg (show 0 ≤ (h : ℤ) - 2 by omega)
        (show 0 ≤ (h : ℤ) + 1 by omega)
      linarith only [hsum, hprod]
    have nonneg_case (y : ℤ) (hy : 0 ≤ y) (hy' : y ≤ topSum (h + 1) (h + 1 + 1)) :
        y ∈ restrictedSignedSumset (h + 1) (indices (h + 1 + 1)) := by
      have hz : |y - ((h + 1 : ℕ) : ℤ)| ≤ topSum h (h + 1) := by
        rw [abs_le]
        omega
      simpa using signed_add_last (ih hz)
    by_cases hx₀ : 0 ≤ x
    · exact nonneg_case x hx₀ ((abs_le.mp hx).2)
    · simpa using signed_neg (nonneg_case (-x) (by omega) (by have := (abs_le.mp hx).1; omega))

-- At a new right endpoint, take the top `h + 1` indices and omit one index. This gives
-- each of the `h` new values above the old maximum, with all signs positive.
private theorem mem_outer_interval {h k : ℕ} (hk : h < k) {x : ℤ}
    (hx₁ : topSum h k < x) (hx₂ : x ≤ topSum h (k + 1)) :
    x ∈ restrictedSignedSumset h (indices (k + 1)) := by
  let T := topIndices (h + 1) (k + 1)
  let j := topSum (h + 1) (k + 1) - x
  have h₁ := twice_topSum h k
  have h₂ := twice_topSum h (k + 1)
  have h₃ := twice_topSum (h + 1) (k + 1)
  push_cast at h₁ h₂ h₃
  have hj₁ : (k : ℤ) - h ≤ j := by dsimp [j]; linarith only [h₂, h₃, hx₂]
  have hj₂ : j < (k : ℤ) := by dsimp [j]; linarith only [h₁, h₃, hx₁]
  have hj : j ∈ T := by simp only [T, topIndices, mem_Ico]; omega
  have hT : T ⊆ indices (k + 1) := by
    intro i hi
    simp only [T, topIndices, indices, mem_Ico] at hi ⊢
    omega
  have hc : T.card = h + 1 := by
    simp only [T, topIndices, Int.card_Ico]
    omega
  simp only [restrictedSignedSumset, mem_image, mem_sigma, mem_powersetCard, mem_powerset,
    Sigma.exists]
  refine ⟨T.erase j, ∅, ⟨⟨(erase_subset ..).trans hT, ?_⟩, empty_subset _⟩, ?_⟩
  · simp [card_erase_of_mem hj, hc]
  · have hs := sum_erase_add T (fun i : ℤ => i) hj
    change (∑ i ∈ T.erase j, i) + j = topSum (h + 1) (k + 1) at hs
    have hj' : j = topSum (h + 1) (k + 1) - x := rfl
    simp only [sum_empty, mul_zero, sub_zero]
    omega

private theorem interval_subset_signed {h k : ℕ} (hh : 4 ≤ h) (hk : h < k) {x : ℤ}
    (hx : |x| ≤ topSum h k) : x ∈ restrictedSignedSumset h (indices k) := by
  induction k, hk using Nat.le_induction generalizing x with
  | base => exact short_interval hh hx
  | succ k hk ih =>
    by_cases hprev : |x| ≤ topSum h k
    · have hm := ih hprev
      rw [indices_succ]
      simp only [restrictedSignedSumset, mem_image, mem_sigma, mem_powersetCard, mem_powerset,
        Sigma.exists] at hm ⊢
      obtain ⟨s, n, ⟨⟨hs, hc⟩, hn⟩, hsum⟩ := hm
      exact ⟨s, n, ⟨⟨hs.trans (subset_insert _ _), hc⟩, hn⟩, hsum⟩
    · have hm := mem_outer_interval hk (lt_of_not_ge hprev) hx
      by_cases hx₀ : 0 ≤ x
      · simpa only [abs_of_nonneg hx₀] using hm
      · simpa only [abs_of_neg (lt_of_not_ge hx₀), neg_neg] using signed_neg hm

private theorem signed_indices_eq_interval {h k : ℕ} (hh : 4 ≤ h) (hk : h < k) :
    restrictedSignedSumset h (indices k) = Icc (-topSum h k) (topSum h k) := by
  ext x
  rw [mem_Icc, ← abs_le]
  exact ⟨abs_le_topSum, interval_subset_signed hh hk⟩

private theorem signed_image_mul {d : ℤ} (hd : d ≠ 0) (h : ℕ) (A : Finset ℤ) :
    restrictedSignedSumset h (A.image (d * ·)) = (restrictedSignedSumset h A).image (d * ·) := by
  have hi : Function.Injective (d * ·) := fun _ _ he => mul_left_cancel₀ hd he
  have hs (S : Finset ℤ) : (∑ i ∈ S.image (d * ·), i) = d * ∑ i ∈ S, i := by
    rw [mul_sum, sum_image (fun _ _ _ _ he => hi he)]
  ext x
  simp only [restrictedSignedSumset, mem_image, mem_sigma, mem_powersetCard, mem_powerset,
    Sigma.exists]
  constructor
  · rintro ⟨s, n, ⟨⟨hsA, hc⟩, hn⟩, rfl⟩
    obtain ⟨S, hS, rfl⟩ := subset_image_iff.mp hsA
    obtain ⟨N, hN, rfl⟩ := subset_image_iff.mp hn
    exact ⟨_, ⟨S, N, ⟨⟨hS, (card_image_of_injective _ hi).symm.trans hc⟩, hN⟩, rfl⟩,
      by rw [hs, hs]; ring⟩
  · rintro ⟨_, ⟨S, N, ⟨⟨hS, hc⟩, hN⟩, rfl⟩, rfl⟩
    exact ⟨S.image (d * ·), N.image (d * ·),
      ⟨⟨image_subset_image hS, (card_image_of_injective _ hi).trans hc⟩, image_subset_image hN⟩,
      by rw [hs, hs]; ring⟩

/-- **Restricted signed sumsets of arithmetic progressions containing zero.** Let $h$ and $k$ be
natural numbers with $4 \le h \le k - 1$, and let $0 = a_1 < a_2 < \cdots < a_k$ be nonnegative
integers that form an arithmetic progression with common difference $d > 0$, that is,
$a_{i+1} = a_i + d$ for $1 \le i < k$. Let $A = \{a_1, \ldots, a_k\}$ and let $h^{\wedge}_{\pm} A$
be the restricted signed sumset of $A$. Then $|h^{\wedge}_{\pm} A| = 2hk - h(h+1) + 1$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 4. -/
public theorem card_restrictedSignedSumset_ap_zero
    (h k : ℕ) (hh : 4 ≤ h) (hk : h ≤ k - 1) (a : Fin k → ℤ) (d : ℤ)
    (ha : StrictMono a) (hnonneg : ∀ i, 0 ≤ a i)
    (hzero : a ⟨0, by omega⟩ = 0) (hap : IsIndexedAP a d) :
    ((restrictedSignedSumset h (orderedFinset a)).card : ℤ) =
      2 * (h : ℤ) * k - (h : ℤ) * (h + 1) + 1 := by
  have hap' (i : ℕ) (hi : i < k) : a ⟨i, hi⟩ = d * (i : ℤ) := by
    induction i with
    | zero => simpa using hzero
    | succ i ih =>
      rw [hap.2 ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl, ih (by omega)]
      push_cast
      ring
  have hd : 0 < d := by
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hlt : a i₀ < a i₁ := ha (show i₀ < i₁ from Nat.zero_lt_one)
    rw [hap.2 i₀ i₁ rfl] at hlt
    omega
  have hs : orderedFinset a = (indices k).image (d * ·) := by
    ext x
    simp only [orderedFinset, mem_image, mem_univ, true_and, indices, mem_Ico]
    constructor
    · rintro ⟨i, rfl⟩
      have he := hap' i.val i.isLt
      have hdiv : a i / d = (i.val : ℤ) := by
        rw [he, Int.mul_ediv_cancel_left _ hd.ne']
      refine ⟨a i / d, ⟨Int.ediv_nonneg (hnonneg i) hd.le, ?_⟩, ?_⟩
      · rw [hdiv]
        exact_mod_cast i.isLt
      · rw [hdiv]
        exact he.symm
    · rintro ⟨i, ⟨hi₀, hik⟩, rfl⟩
      have he := Int.toNat_of_nonneg hi₀
      have hi : i.toNat < k := by omega
      exact ⟨⟨i.toNat, hi⟩, by rw [hap' i.toNat hi, he]⟩
  have hM : 0 ≤ topSum h k := by
    apply sum_nonneg
    intro i hi
    have := (mem_Ico.mp hi).1
    omega
  have hc : -topSum h k ≤ topSum h k + 1 := by omega
  rw [hs, signed_image_mul hd.ne',
    card_image_of_injective _ (fun _ _ he => mul_left_cancel₀ hd.ne' he),
    signed_indices_eq_interval hh (by omega), Int.card_Icc_of_le _ _ hc]
  linarith only [twice_topSum h k]

end MetaMathlibExt
