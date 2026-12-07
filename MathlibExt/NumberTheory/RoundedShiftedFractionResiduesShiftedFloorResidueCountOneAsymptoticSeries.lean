/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.NumberTheory.ShiftedFloorThresholdCounts
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset


/-!
# Series asymptotics for the shifted floor residue count with residue one

For `m ≥ 2`, `0 ≤ α < 1`, `0 ≤ ν < 1`, `n ≥ 1` and `ν ≤ n * α`, we bound the shifted floor
residue count by its reciprocal series with error at most `10 * Real.sqrt n`. The proof
truncates the residue classes, estimates the individual floor errors and bounds the count tail
by a threshold count and the series tail by a telescoping reciprocal sum.

## References

- Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted Fractions with a Common
  Numerator*, Journal of Integer Sequences 27 (2024), Article 24.2.5, Corollary 35
  (`jis-2024-24.2.5-cor-35`).
-/

namespace MetaMathlibExt

private theorem nonneg_series_tail (f g : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i) (hfg : ∀ i, f i ≤ g i - g (i + 1)) :
    Summable f ∧ ∀ K, 0 ≤ (∑' i, f i) - ∑ i ∈ Finset.range K, f i ∧
      (∑' i, f i) - ∑ i ∈ Finset.range K, f i ≤ g K := by
  have hbound (K N : ℕ) : ∑ i ∈ Finset.range N, f (i + K) ≤ g K := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, (g (i + K) - g (i + K + 1)) :=
        Finset.sum_le_sum fun i _ => hfg (i + K)
      _ = g K - g (N + K) := by
        have h := Finset.sum_range_sub (fun i => g (i + K)) N
        simp only [Nat.add_right_comm, Nat.zero_add, Finset.sum_sub_distrib] at h ⊢
        linarith
      _ ≤ g K := sub_le_self _ (hg _)
  have hs : Summable f := summable_of_sum_range_le hf (by simpa using hbound 0)
  refine ⟨hs, fun K => ?_⟩
  have heq := hs.sum_add_tsum_nat_add K
  have hpos : 0 ≤ ∑' i, f (i + K) := tsum_nonneg fun i => hf _
  have hle := Real.tsum_le_of_sum_range_le (fun i => hf (i + K)) (hbound K)
  constructor <;> linarith

private noncomputable def residueTerm (m : ℕ) (α : ℝ) (i : ℕ) : ℝ :=
  1 / (1 + (i : ℝ) * m - α) - 1 / (2 + (i : ℝ) * m - α)

private theorem residue_series_tail (m : ℕ) (hm : 2 ≤ m) (α : ℝ) (hα : α < 1) :
    Summable (residueTerm m α) ∧ ∀ K,
      0 ≤ (∑' i, residueTerm m α i) - ∑ i ∈ Finset.range K, residueTerm m α i ∧
      (∑' i, residueTerm m α i) - ∑ i ∈ Finset.range K, residueTerm m α i ≤
        1 / (1 + (K : ℝ) * m - α) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos (i : ℕ) : 0 < 1 + (i : ℝ) * m - α := by
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  apply nonneg_series_tail (residueTerm m α) (fun i => 1 / (1 + (i : ℝ) * m - α))
  · intro i
    change 0 ≤ 1 / (1 + (i : ℝ) * m - α) - 1 / (2 + (i : ℝ) * m - α)
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (hpos i) (by linarith))
  · intro i
    exact (one_div_pos.mpr (hpos i)).le
  · intro i
    unfold residueTerm
    apply sub_le_sub_left
    apply one_div_le_one_div_of_le (by linarith [hpos i])
    push_cast
    linarith

private theorem residue_one_iff (m : ℕ) (hm : 2 ≤ m) (z : ℤ) (hz : 1 ≤ z) :
    z ≡ 1 [ZMOD m] ↔ ∃ i : ℕ, z = 1 + (i : ℤ) * m := by
  have hm' : (1 : ℤ) < m := by exact_mod_cast hm
  constructor
  · intro h
    have hmod : z % m = 1 := by
      change z % m = 1 % m at h
      have h1 : (1 : ℤ) % m = 1 := Int.emod_eq_of_lt (by omega) hm'
      simpa only [h1] using h
    have hdiv : 0 ≤ z / m := Int.ediv_nonneg (by omega) (by omega)
    refine ⟨(z / m).toNat, ?_⟩
    rw [Int.toNat_of_nonneg hdiv]
    have heq := Int.emod_add_mul_ediv z m
    rw [hmod] at heq
    linarith
  · rintro ⟨i, rfl⟩
    simp [Int.ModEq]

open scoped Classical in
private theorem truncated_residue_card (s : Finset ℕ) (q : ℕ → ℤ) (m K : ℕ)
    (hm : 2 ≤ m) (hq : ∀ d ∈ s, 1 ≤ q d) :
    ((s.filter fun d => q d ≡ 1 [ZMOD m] ∧ q d < 1 + (K : ℤ) * m).card : ℝ) =
      ∑ i ∈ Finset.range K, ((s.filter fun d => q d = 1 + (i : ℤ) * m).card : ℝ) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast (by omega : 0 < m)
  have heq : (s.filter fun d => q d ≡ 1 [ZMOD m] ∧ q d < 1 + (K : ℤ) * m) =
      (Finset.range K).biUnion (fun i => s.filter fun d => q d = 1 + (i : ℤ) * m) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · rintro ⟨hd, hmod, hlt⟩
      obtain ⟨i, hi⟩ := (residue_one_iff m hm (q d) (hq d hd)).mp hmod
      refine ⟨i, ?_, hd, hi⟩
      have hiK : (i : ℤ) < K := by nlinarith
      exact_mod_cast hiK
    · rintro ⟨i, hiK, hd, hi⟩
      refine ⟨hd, (residue_one_iff m hm (q d) (hq d hd)).mpr ⟨i, hi⟩, ?_⟩
      have hiK' : (i : ℤ) < K := by exact_mod_cast hiK
      nlinarith
  have hdisj : (↑(Finset.range K) : Set ℕ).PairwiseDisjoint
      (fun i => s.filter fun d => q d = 1 + (i : ℤ) * m) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro d hdi hdj
    have hi := (Finset.mem_filter.mp hdi).2
    have hj := (Finset.mem_filter.mp hdj).2
    have he : (i : ℤ) = j := by nlinarith
    exact hij (by exact_mod_cast he)
  rw [heq, Finset.card_biUnion hdisj, Nat.cast_sum]

open scoped Classical in
private theorem fiber_card (s : Finset ℕ) (q : ℕ → ℤ) (t : ℤ) :
    ((s.filter fun d => q d = t).card : ℝ) =
      ((s.filter fun d => t ≤ q d).card : ℝ) -
        ((s.filter fun d => t + 1 ≤ q d).card : ℝ) := by
  have hnext : (s.filter fun d => t ≤ q d).filter (fun d => t + 1 ≤ q d) =
      s.filter (fun d => t + 1 ≤ q d) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, _⟩, ht⟩
      exact ⟨hd, ht⟩
    · rintro ⟨hd, ht⟩
      exact ⟨⟨hd, by omega⟩, ht⟩
  have heq : (s.filter fun d => t ≤ q d).filter (fun d => ¬t + 1 ≤ q d) =
      s.filter (fun d => q d = t) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd, ht⟩, hnot⟩
      exact ⟨hd, by omega⟩
    · rintro ⟨hd, ht⟩
      exact ⟨⟨hd, by omega⟩, by omega⟩
  have h := Finset.card_filter_add_card_filter_not
    (s := s.filter fun d => t ≤ q d) (fun d => t + 1 ≤ q d)
  rw [hnext, heq] at h
  have hreal := congrArg (fun a : ℕ => (a : ℝ)) h
  push_cast at hreal
  linarith

private theorem floor_error (n : ℕ) (ν b : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hb : 1 ≤ b) : |(⌊((n : ℝ) - ν) / b⌋ : ℝ) - n / b| ≤ 2 := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hupper := Int.floor_le (((n : ℝ) - ν) / b)
  have hlower := Int.sub_one_lt_floor (((n : ℝ) - ν) / b)
  have hνdiv : 0 ≤ ν / b := div_nonneg hν₀ hbpos.le
  have hνdiv1 : ν / b ≤ 1 := (div_le_iff₀ hbpos).mpr (by linarith)
  rw [sub_div] at hupper hlower ⊢
  exact abs_le.mpr ⟨by linarith, by linarith⟩

open scoped Classical in
private theorem shifted_fiber_card (n m i : ℕ) (hm : 2 ≤ m) (α ν : ℝ)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hnαν : ν ≤ n * α) :
    (((Finset.Icc 1 n).filter fun d : ℕ =>
      ⌊((n : ℝ) - ν) / d + α⌋ = 1 + (i : ℤ) * m).card : ℝ) =
      (if i = 0 then (n : ℝ) else (⌊((n : ℝ) - ν) / (1 + (i : ℝ) * m - α)⌋ : ℝ)) -
        (⌊((n : ℝ) - ν) / (2 + (i : ℝ) * m - α)⌋ : ℝ) := by
  let q : ℕ → ℤ := fun d => ⌊((n : ℝ) - ν) / d + α⌋
  have ht := shifted_floor_sequence_card_ge n α ν hα₀ hα₁ hν₀ hν₁ hnαν
  have htail (k : ℕ) (hk : 2 ≤ k) :
      (((Finset.Icc 1 n).filter fun d => (k : ℤ) ≤ q d).card : ℝ) =
        (⌊((n : ℝ) - ν) / ((k : ℝ) - α)⌋ : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) (ht.2 k hk)
    simpa only [Int.cast_natCast] using h
  rw [fiber_card (Finset.Icc 1 n) q (1 + (i : ℤ) * m)]
  have hnext := htail (2 + i * m) (by omega)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hnext
  rw [show (1 : ℤ) + (i : ℤ) * m + 1 = 2 + (i : ℤ) * m by ring, hnext]
  split_ifs with hi
  · subst i
    simp only [Nat.cast_zero, zero_mul, add_zero, q, ht.1]
  · have hipos : 0 < i := by omega
    have hmul : 0 < i * m := Nat.mul_pos hipos (by omega)
    have hfirst := htail (1 + i * m) (by omega)
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      congrArg (fun a : ℝ => a - (⌊((n : ℝ) - ν) / (2 + (i : ℝ) * m - α)⌋ : ℝ)) hfirst

open scoped Classical in
private theorem truncated_approx (n m K : ℕ) (hm : 2 ≤ m) (hK : 1 ≤ K) (α ν : ℝ)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hnαν : ν ≤ n * α) :
    |(((Finset.Icc 1 n).filter fun d : ℕ =>
        ⌊((n : ℝ) - ν) / d + α⌋ ≡ 1 [ZMOD m] ∧
        ⌊((n : ℝ) - ν) / d + α⌋ < 1 + (K : ℤ) * m).card : ℝ) -
      ((n : ℝ) - n / (1 - α) + n * ∑ i ∈ Finset.range K, residueTerm m α i)| ≤ 4 * K := by
  let q : ℕ → ℤ := fun d => ⌊((n : ℝ) - ν) / d + α⌋
  let B : ℕ → ℝ := fun i => (((Finset.Icc 1 n).filter fun d => q d = 1 + (i : ℤ) * m).card : ℝ)
  have ht := shifted_floor_sequence_card_ge n α ν hα₀ hα₁ hν₀ hν₁ hnαν
  have hq : ∀ d ∈ Finset.Icc 1 n, 1 ≤ q d := by
    exact (Finset.card_filter_eq_iff (s := Finset.Icc 1 n) (p := fun d => 1 ≤ q d)).mp
      (by simpa only [q, Nat.card_Icc, Nat.add_sub_cancel] using ht.1)
  rw [truncated_residue_card (Finset.Icc 1 n) q m K hm hq]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hb₂ (i : ℕ) : 1 ≤ 2 + (i : ℝ) * m - α := by
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have herr (i : ℕ) :
      |B i - ((if i = 0 then (n : ℝ) - n / (1 - α) else 0) + n * residueTerm m α i)| ≤ 4 := by
    change |(((Finset.Icc 1 n).filter fun d => q d = 1 + (i : ℤ) * m).card : ℝ) - _| ≤ 4
    rw [shifted_fiber_card n m i hm α ν hα₀ hα₁ hν₀ hν₁ hnαν]
    by_cases hi : i = 0
    · subst i
      simp only [ite_true, Nat.cast_zero, zero_mul, add_zero]
      have he : ((n : ℝ) - (⌊((n : ℝ) - ν) / (2 - α)⌋ : ℝ)) -
          (n - n / (1 - α) + n * residueTerm m α 0) =
          -((⌊((n : ℝ) - ν) / (2 - α)⌋ : ℝ) - n / (2 - α)) := by
        simp only [residueTerm, Nat.cast_zero, zero_mul, add_zero]
        ring
      rw [he, abs_neg]
      exact (floor_error n ν (2 - α) hν₀ hν₁ (by linarith)).trans (by norm_num)
    · rw [ite_eq_right hi, ite_eq_right hi, zero_add]
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
      have hb₁ : 1 ≤ 1 + (i : ℝ) * m - α := by nlinarith
      have he : ((⌊((n : ℝ) - ν) / (1 + (i : ℝ) * m - α)⌋ : ℝ) -
          (⌊((n : ℝ) - ν) / (2 + (i : ℝ) * m - α)⌋ : ℝ)) - n * residueTerm m α i =
          ((⌊((n : ℝ) - ν) / (1 + (i : ℝ) * m - α)⌋ : ℝ) - n / (1 + (i : ℝ) * m - α)) -
          ((⌊((n : ℝ) - ν) / (2 + (i : ℝ) * m - α)⌋ : ℝ) - n / (2 + (i : ℝ) * m - α)) := by
        unfold residueTerm
        ring
      rw [he]
      simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using (abs_sub _ _).trans (add_le_add
        (floor_error n ν _ hν₀ hν₁ hb₁) (floor_error n ν _ hν₀ hν₁ (hb₂ i)))
  have hconst : (∑ i ∈ Finset.range K, if i = 0 then (n : ℝ) - n / (1 - α) else 0) =
      (n : ℝ) - n / (1 - α) := by
    simp [Finset.mem_range, (by omega : 0 < K)]
  calc
    _ = |∑ i ∈ Finset.range K,
        (B i - ((if i = 0 then (n : ℝ) - n / (1 - α) else 0) + n * residueTerm m α i))| := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hconst]
    _ ≤ ∑ i ∈ Finset.range K,
        |B i - ((if i = 0 then (n : ℝ) - n / (1 - α) else 0) + n * residueTerm m α i)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range K, (4 : ℝ) := Finset.sum_le_sum fun i _ => herr i
    _ = 4 * K := by simp; ring

open scoped Classical in
private theorem count_tail_error (n m K : ℕ) (hm : 2 ≤ m) (hK : 1 ≤ K) (α ν : ℝ)
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν) (hν₁ : ν < 1)
    (hnαν : ν ≤ n * α) :
    |(shiftedFloorResidueCount n α ν 1 m : ℝ) -
      (((Finset.Icc 1 n).filter fun d : ℕ =>
        ⌊((n : ℝ) - ν) / d + α⌋ ≡ 1 [ZMOD m] ∧
        ⌊((n : ℝ) - ν) / d + α⌋ < 1 + (K : ℤ) * m).card : ℝ)| ≤ n / K := by
  let q : ℕ → ℤ := fun d => ⌊((n : ℝ) - ν) / d + α⌋
  let s := (Finset.Icc 1 n).filter (fun d => q d ≡ 1 [ZMOD m])
  let R := s.filter (fun d => ¬q d < 1 + (K : ℤ) * m)
  have hpart := congrArg (fun a : ℕ => (a : ℝ))
    (Finset.card_filter_add_card_filter_not (s := s) (fun d => q d < 1 + (K : ℤ) * m))
  have hlow : s.filter (fun d => q d < 1 + (K : ℤ) * m) =
      (Finset.Icc 1 n).filter (fun d => q d ≡ 1 [ZMOD m] ∧ q d < 1 + (K : ℤ) * m) := by
    exact Finset.filter_filter _ _ _
  have hrest : R.card ≤ ((Finset.Icc 1 n).filter (fun d => 1 + (K : ℤ) * m ≤ q d)).card := by
    apply Finset.card_le_card
    intro d hd
    simp only [R, s, Finset.mem_filter] at hd ⊢
    exact ⟨hd.1.1, le_of_not_gt hd.2⟩
  have hrest' : (R.card : ℝ) ≤
      (((Finset.Icc 1 n).filter (fun d => 1 + (K : ℤ) * m ≤ q d)).card : ℝ) := by
    exact_mod_cast hrest
  have hmul : 0 < K * m := Nat.mul_pos (by omega) (by omega)
  have ht := (shifted_floor_sequence_card_ge n α ν hα₀ hα₁ hν₀ hν₁ hnαν).2
    (1 + K * m) (by omega)
  have ht' := congrArg (fun z : ℤ => (z : ℝ)) ht
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Int.cast_natCast] at ht'
  rw [ht'] at hrest'
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hden : (K : ℝ) ≤ 1 + (K : ℝ) * m - α := by nlinarith
  have hdenpos : 0 < 1 + (K : ℝ) * m - α := lt_of_lt_of_le (by linarith) hden
  have hRle : (R.card : ℝ) ≤ n / K := by
    calc
      _ ≤ (⌊((n : ℝ) - ν) / (1 + (K : ℝ) * m - α)⌋ : ℝ) := hrest'
      _ ≤ ((n : ℝ) - ν) / (1 + (K : ℝ) * m - α) := Int.floor_le _
      _ ≤ n / (1 + (K : ℝ) * m - α) :=
        div_le_div_of_nonneg_right (sub_le_self _ hν₀) hdenpos.le
      _ ≤ n / K := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (by linarith) hden
  simp only [Nat.cast_add, hlow] at hpart
  change |(s.card : ℝ) - _| ≤ n / K
  have hRpos : (0 : ℝ) ≤ R.card := Nat.cast_nonneg _
  rw [show (s.card : ℝ) -
      (((Finset.Icc 1 n).filter fun d => q d ≡ 1 [ZMOD m] ∧ q d < 1 + (K : ℤ) * m).card : ℝ) =
      R.card by linarith, abs_of_nonneg hRpos]
  exact hRle

/-- **Series asymptotics for the shifted floor residue count with $r = 1$.** Let $m \ge 2$ be a
natural number and let $\alpha$ and $\nu$ be real numbers with $0 \le \alpha < 1$ and
$0 \le \nu < 1$. For a natural number $n$ let $\mathcal N_{n,\alpha,\nu,1,m}$ be the number of
integers $k$ with $1 \le k \le n$ such that
$\lfloor (n - \nu)/k + \alpha \rfloor \equiv 1 \pmod m$, and put

$$S = \sum_{i \ge 0} \Bigl( \frac{1}{1 + im - \alpha} - \frac{1}{2 + im - \alpha} \Bigr).$$

Then there is a constant $C$ such that

$$\Bigl| \mathcal N_{n,\alpha,\nu,1,m} - \Bigl( -\frac{\alpha n}{1 - \alpha} + nS \Bigr) \Bigr| \le
C \sqrt n$$

for every natural number $n \ge 1$ with $\nu \le n\alpha$.

Source: Nicholas Dent and Caleb M. Shor, *On Residues of Rounded Shifted
Fractions with a Common Numerator*, Journal of Integer Sequences 27 (2024),
Article 24.2.5, Corollary 35 (`jis-2024-24.2.5-cor-35`). -/
public theorem shiftedFloorResidueCount_one_asymptotic_series (m : ℕ)
    (hm : 2 ≤ m) (α ν : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hν₀ : 0 ≤ ν)
    (hν₁ : ν < 1) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ν ≤ n * α →
      |(shiftedFloorResidueCount n α ν 1 m : ℝ) -
          (-α * n / (1 - α) +
            n * ∑' i : ℕ, (1 / (1 + (i : ℝ) * m - α) - 1 / (2 + (i : ℝ) * m - α)))|
        ≤ C * Real.sqrt n
    := by
  refine ⟨10, fun n hn hnαν => ?_⟩
  let K : ℕ := ⌊Real.sqrt n⌋₊ + 1
  let T : ℝ := (((Finset.Icc 1 n).filter fun d : ℕ =>
    ⌊((n : ℝ) - ν) / d + α⌋ ≡ 1 [ZMOD m] ∧
    ⌊((n : ℝ) - ν) / d + α⌋ < 1 + (K : ℤ) * m).card : ℝ)
  let P : ℝ := (n : ℝ) - n / (1 - α) + n * ∑ i ∈ Finset.range K, residueTerm m α i
  let A : ℝ := -α * n / (1 - α) + n * ∑' i, residueTerm m α i
  have hK : 1 ≤ K := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hsqrt : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr hn'
  have hKsqrt : Real.sqrt n < K := by
    dsimp [K]
    push_cast
    exact Nat.lt_floor_add_one _
  have hKle : (K : ℝ) ≤ Real.sqrt n + 1 := by
    dsimp [K]
    push_cast
    linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ))]
  have hKpos : (0 : ℝ) < K := lt_trans (by linarith) hKsqrt
  have hnK : (n : ℝ) / K ≤ Real.sqrt n := by
    apply (div_le_iff₀ hKpos).mpr
    nlinarith [Real.sq_sqrt hn₀]
  have hcount : |(shiftedFloorResidueCount n α ν 1 m : ℝ) - T| ≤ n / K :=
    count_tail_error n m K hm hK α ν hα₀ hα₁ hν₀ hν₁ hnαν
  have hfinite : |T - P| ≤ 4 * K :=
    truncated_approx n m K hm hK α ν hα₀ hα₁ hν₀ hν₁ hnαν
  have hseries := (residue_series_tail m hm α hα₁).2 K
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hden : (K : ℝ) ≤ 1 + (K : ℝ) * m - α := by nlinarith
  have htail : (∑' i, residueTerm m α i) - ∑ i ∈ Finset.range K, residueTerm m α i ≤ 1 / K :=
    hseries.2.trans (one_div_le_one_div_of_le hKpos hden)
  have hcoef : (n : ℝ) - n / (1 - α) = -α * n / (1 - α) := by
    field_simp [ne_of_gt (sub_pos.mpr hα₁)]
    ring
  have hPA : P - A = -((n : ℝ) *
      ((∑' i, residueTerm m α i) - ∑ i ∈ Finset.range K, residueTerm m α i)) := by
    dsimp [P, A]
    rw [hcoef]
    ring
  have htail' : |P - A| ≤ n / K := by
    rw [hPA, abs_neg, abs_mul, abs_of_nonneg hn₀, abs_of_nonneg hseries.1]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left htail hn₀
  change |(shiftedFloorResidueCount n α ν 1 m : ℝ) - A| ≤ 10 * Real.sqrt n
  calc
    _ ≤ |(shiftedFloorResidueCount n α ν 1 m : ℝ) - T| + |T - A| := abs_sub_le _ _ _
    _ ≤ |(shiftedFloorResidueCount n α ν 1 m : ℝ) - T| + (|T - P| + |P - A|) :=
      add_le_add le_rfl (abs_sub_le T P A)
    _ ≤ n / K + (4 * K + n / K) := add_le_add hcount (add_le_add hfinite htail')
    _ ≤ 10 * Real.sqrt n := by nlinarith

end MetaMathlibExt
