/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.Core.PrimeSums
public import MathlibExt.NumberTheory.DuffinSchaeffer.UnionBound
public import MathlibExt.NumberTheory.DuffinSchaeffer.ZeroOne

/-!
# Koukoulopoulos–Maynard Theorem 1 from their Lemmas 5.2, 5.3 and Proposition 5.4

This file proves `dsCore_of : OverlapEstimate → SecondMomentBound → LargeValuesStatement →
DSCore`, following D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
Ann. of Math. 192 (2020), Section 5, "Proof of Theorem 1 assuming Proposition 5.4":

* split off the values $\psi(q) > 1/2$, handled by Lemma 5.2 (`LargeValuesStatement`);
* for $0 \le \psi \le 1/2$, choose blocks $[X, Y]$ with $\sum_{X \le q \le Y}
  \psi(q)\varphi(q)/q \in [1, 2]$ and bound
  $\sum_{X \le q, r \le Y}\lambda(\mathcal{A}_q \cap \mathcal{A}_r) \ll 1$ with Lemma 5.3, in
  the corrected form `OverlapEstimate` (indicator $2M(q, r) \ge \gcd(q, r)$), the dyadic
  decomposition of the Pollington–Vaughan product
  (`pvProduct_le`, with thresholds $2^{2^j}$ in place of $\exp\exp(j)$) and Proposition 5.4
  (`SecondMomentBound`);
* deduce that every tail union of the $\mathcal{A}_q$ has measure $\gg 1$
  (`two_mul_sum_toReal_le`), so the limsup set has positive measure, and conclude by Gallagher's
  zero-one law (`volume_limsupSet_eq_zero_or_one`).

## Main results

* `dsCore_small`: Theorem 1 for $0 \le \psi \le 1/2$, assuming Lemma 5.3 and Proposition 5.4.
* `dsCore_of`: Theorem 1 (`DSCore`), assuming Lemmas 5.2, 5.3 and Proposition 5.4.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open MeasureTheory

/-- **A block with sum in $[1, 2]$.** If $0 \le a_q \le 1$ and $\sum_q a_q$ diverges, then for
every $X \ge 1$ there is $Y \ge X$ with $1 \le \sum_{X \le q \le Y} a_q \le 2$ (take $Y$
minimal with the sum at least $1$). -/
private theorem exists_block {a : ℕ → ℝ} (ha0 : ∀ q, 0 ≤ a q) (ha1 : ∀ q, a q ≤ 1)
    (hdiv : ¬ Summable a) {X : ℕ} (hX : 1 ≤ X) :
    ∃ Y, X ≤ Y ∧ 1 ≤ ∑ q ∈ Finset.Icc X Y, a q ∧ ∑ q ∈ Finset.Icc X Y, a q ≤ 2 := by
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha0).1 hdiv
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.1 ht (∑ q ∈ Finset.range X, a q + 1)).exists
  have hex : ∃ Y, 1 ≤ ∑ q ∈ Finset.Icc X Y, a q := by
    refine ⟨n, ?_⟩
    have hXn : X ≤ n := by
      by_contra hc
      have : ∑ q ∈ Finset.range n, a q ≤ ∑ q ∈ Finset.range X, a q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
          fun q _ _ ↦ ha0 q
      linarith
    have hsplit := Finset.sum_range_add_sum_Ico a (show X ≤ n + 1 by omega)
    rw [Finset.Ico_add_one_right_eq_Icc] at hsplit
    have : ∑ q ∈ Finset.range n, a q ≤ ∑ q ∈ Finset.range (n + 1), a q :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        fun q _ _ ↦ ha0 q
    linarith
  classical
  set Y := Nat.find hex with hY
  have hY1 : 1 ≤ ∑ q ∈ Finset.Icc X Y, a q := Nat.find_spec hex
  have hXY : X ≤ Y := by
    by_contra hc
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hY1
    linarith
  obtain ⟨Y', hY'⟩ : ∃ Y', Y = Y' + 1 := ⟨Y - 1, by omega⟩
  have hmin : ¬ 1 ≤ ∑ q ∈ Finset.Icc X Y', a q := Nat.find_min hex (by omega)
  refine ⟨Y, hXY, hY1, ?_⟩
  rw [hY', Finset.sum_Icc_succ_top (by omega)]
  linarith [ha1 (Y' + 1)]

/-- The weight $\psi(q)\varphi(q)/q$ of the Duffin–Schaeffer series. -/
private noncomputable def wt (ψ : ℕ → ℝ) (q : ℕ) : ℝ := ψ q * Nat.totient q / q

/-- The weights are nonnegative when $\psi \ge 0$. -/
private lemma wt_nonneg {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q) (q : ℕ) : 0 ≤ wt ψ q :=
  div_nonneg (mul_nonneg (hψ q) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- The weights are at most $1/2$ when $0 \le \psi \le 1/2$. -/
private lemma wt_le_half {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) (q : ℕ) :
    wt ψ q ≤ 1 / 2 := by
  unfold wt
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_le_iff₀ hq']
  have : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  nlinarith [(hψ q).1, (hψ q).2, Nat.cast_nonneg (α := ℝ) (Nat.totient q)]

/-- $\lambda(\mathcal{A}_q) = 2\psi(q)\varphi(q)/q$, in real numbers. -/
private lemma volume_approxSet_toReal {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) {q : ℕ}
    (hq : 0 < q) : (volume (approxSet ψ q)).toReal = 2 * wt ψ q := by
  rw [volume_approxSet hψ hq, ENNReal.toReal_ofReal]
  · unfold wt; ring
  · have := (hψ q).1; positivity

/-- The Pollington–Vaughan product is at least $1$. -/
private lemma one_le_pvProduct (ψ : ℕ → ℝ) (q r : ℕ) : 1 ≤ pvProduct ψ q r :=
  Finset.one_le_prod₀ fun p _ ↦ by simp only [le_add_iff_nonneg_right]; positivity

/-- The overlap estimate (`OverlapEstimate`, a corrected form of Koukoulopoulos–Maynard
Lemma 5.3) summed over the pairs of a finite set of positive integers, with the diagonal $q = r$
bounded by $\lambda(\mathcal{A}_q)$. -/
private theorem sum_volume_inter_le {K : ℝ}
    (hK : ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) →
      ∀ q r : ℕ, 0 < q → 0 < r → q ≠ r →
        (volume (approxSet ψ q ∩ approxSet ψ r)).toReal ≤
          K * (volume (approxSet ψ q)).toReal * (volume (approxSet ψ r)).toReal *
            (1 + if (Nat.gcd q r : ℝ) ≤ 2 * overlapM ψ q r then pvProduct ψ q r else 0))
    {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) {I : Finset ℕ} (hI : ∀ q ∈ I, 0 < q) :
    ∑ q ∈ I, ∑ r ∈ I, (volume (approxSet ψ q ∩ approxSet ψ r)).toReal ≤
      ∑ q ∈ I, 2 * wt ψ q +
        4 * max K 0 * ∑ q ∈ I, ∑ r ∈ I, wt ψ q * wt ψ r * (1 + pvProduct ψ q r) := by
  have hw0 : ∀ q, 0 ≤ wt ψ q := wt_nonneg fun q ↦ (hψ q).1
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hpair : ∀ q ∈ I, ∀ r ∈ I, (volume (approxSet ψ q ∩ approxSet ψ r)).toReal ≤
      (if q = r then 2 * wt ψ q else 0) +
        4 * max K 0 * (wt ψ q * wt ψ r * (1 + pvProduct ψ q r)) := by
    intro q hq r hr
    have hP := one_le_pvProduct ψ q r
    have hnn : 0 ≤ 4 * max K 0 * (wt ψ q * wt ψ r * (1 + pvProduct ψ q r)) := by
      have := hw0 q; have := hw0 r; positivity
    by_cases hqr : q = r
    · subst hqr
      rw [Set.inter_self, volume_approxSet_toReal hψ (hI q hq)]
      simp only [↓reduceIte]
      linarith
    · simp only [hqr, ↓reduceIte, zero_add]
      refine (hK ψ hψ q r (hI q hq) (hI r hr) hqr).trans ?_
      rw [volume_approxSet_toReal hψ (hI q hq), volume_approxSet_toReal hψ (hI r hr)]
      set c := (if (Nat.gcd q r : ℝ) ≤ 2 * overlapM ψ q r then pvProduct ψ q r else 0) with hc
      have hc0 : 0 ≤ c := by rw [hc]; split_ifs <;> linarith
      have hcP : c ≤ pvProduct ψ q r := by rw [hc]; split_ifs <;> linarith
      have hww : 0 ≤ (2 * wt ψ q) * (2 * wt ψ r) := by
        have := hw0 q; have := hw0 r; positivity
      have h1 : K * (2 * wt ψ q) * (2 * wt ψ r) * (1 + c) ≤
          max K 0 * (2 * wt ψ q) * (2 * wt ψ r) * (1 + c) := by
        have := mul_le_mul_of_nonneg_right (le_max_left K 0)
          (mul_nonneg hww (by linarith : (0 : ℝ) ≤ 1 + c))
        linarith
      have h2 : max K 0 * (2 * wt ψ q) * (2 * wt ψ r) * (1 + c) ≤
          max K 0 * (2 * wt ψ q) * (2 * wt ψ r) * (1 + pvProduct ψ q r) := by
        have := mul_le_mul_of_nonneg_left (by linarith : 1 + c ≤ 1 + pvProduct ψ q r)
          (mul_nonneg hK0 hww)
        linarith
      linarith
  calc ∑ q ∈ I, ∑ r ∈ I, (volume (approxSet ψ q ∩ approxSet ψ r)).toReal
      ≤ ∑ q ∈ I, ∑ r ∈ I, ((if q = r then 2 * wt ψ q else 0) +
          4 * max K 0 * (wt ψ q * wt ψ r * (1 + pvProduct ψ q r))) :=
        Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦ hpair q hq r hr
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        rw [Finset.sum_ite_eq I q]; simp [hq]

/-- Exchanging a triple finite sum. -/
private lemma sum_sum_sum_comm (s t u : Finset ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    ∑ q ∈ s, ∑ r ∈ t, ∑ j ∈ u, f q r j = ∑ j ∈ u, ∑ q ∈ s, ∑ r ∈ t, f q r j :=
  calc ∑ q ∈ s, ∑ r ∈ t, ∑ j ∈ u, f q r j = ∑ q ∈ s, ∑ j ∈ u, ∑ r ∈ t, f q r j :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- The Pollington–Vaughan products, weighted by $\psi(q)\varphi(q)/q \cdot \psi(r)\varphi(r)/r$
and summed over a block, are bounded by an absolute constant: Koukoulopoulos–Maynard (5.6)
and (5.7), from Proposition 5.4 and the dyadic decomposition `pvProduct_le`. -/
private theorem sum_wt_pvProduct_le {KS : ℝ}
    (hKS : ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) →
      ∀ X Y : ℕ, 1 ≤ X → X ≤ Y →
        1 ≤ ∑ q ∈ Finset.Icc X Y, ψ q * Nat.totient q / q →
        ∑ q ∈ Finset.Icc X Y, ψ q * Nat.totient q / q ≤ 2 →
        ∀ t : ℝ, 1 ≤ t →
          ∑ v ∈ Finset.Icc X Y, ∑ w ∈ Finset.Icc X Y,
            (if overlapM ψ v w / t ≤ Nat.gcd v w ∧ 10 ≤ primeSumL t v w then
              (Nat.totient v * ψ v / v) * (Nat.totient w * ψ w / w) else 0) ≤ KS / t)
    {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) {X Y : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hS1 : 1 ≤ ∑ q ∈ Finset.Icc X Y, wt ψ q) (hS2 : ∑ q ∈ Finset.Icc X Y, wt ψ q ≤ 2) :
    ∑ q ∈ Finset.Icc X Y, ∑ r ∈ Finset.Icc X Y, wt ψ q * wt ψ r * (1 + pvProduct ψ q r) ≤
      (1 + Real.exp 15) * 4 + Real.exp 15 * (max KS 0 * 2 ^ 65) := by
  set I := Finset.Icc X Y with hI
  have hIpos : ∀ q ∈ I, 0 < q := fun q hq ↦ by rw [hI, Finset.mem_Icc] at hq; omega
  have hw0 : ∀ q, 0 ≤ wt ψ q := wt_nonneg fun q ↦ (hψ q).1
  have hKS0 : 0 ≤ max KS 0 := le_max_right _ _
  let E : ℕ → ℕ → ℕ → ℝ := fun j q r ↦
    if overlapM ψ q r / primeThr j ≤ Nat.gcd q r ∧ 10 ≤ primeSumL (primeThr j) q r then
      primeProdLt j
    else 0
  have hPb : ∀ q ∈ I, ∀ r ∈ I, pvProduct ψ q r ≤
      Real.exp 15 * (1 + ∑ j ∈ Finset.range (Y * Y), E j q r) := by
    intro q hq r hr
    refine pvProduct_le ψ (hIpos q hq) ?_
    have hqY : q ≤ Y := (Finset.mem_Icc.1 hq).2
    have hrY : r ≤ Y := (Finset.mem_Icc.1 hr).2
    calc coreQuot q r ≤ q * r := Nat.div_le_self _ _
      _ ≤ Y * Y := Nat.mul_le_mul hqY hrY
      _ < 2 ^ (Y * Y) := Nat.lt_two_pow_self
      _ ≤ 2 ^ 2 ^ (Y * Y) := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
  have hEj : ∀ j, ∑ q ∈ I, ∑ r ∈ I, wt ψ q * wt ψ r * E j q r ≤
      max KS 0 * (primeProdLt j / primeThr j) := by
    intro j
    have h := hKS ψ hψ X Y hX hXY hS1 hS2 (primeThr j) (one_le_primeThr j)
    have heq : ∑ q ∈ I, ∑ r ∈ I, wt ψ q * wt ψ r * E j q r = primeProdLt j *
        ∑ v ∈ Finset.Icc X Y, ∑ w ∈ Finset.Icc X Y,
          (if overlapM ψ v w / primeThr j ≤ Nat.gcd v w ∧ 10 ≤ primeSumL (primeThr j) v w then
            (Nat.totient v * ψ v / v) * (Nat.totient w * ψ w / w) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [E, wt]
      split_ifs <;> ring
    rw [heq]
    have hKS' : KS / primeThr j ≤ max KS 0 / primeThr j :=
      div_le_div_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (one_le_primeThr j))
    calc primeProdLt j * _ ≤ primeProdLt j * (max KS 0 / primeThr j) :=
          mul_le_mul_of_nonneg_left (h.trans hKS') (zero_le_one.trans (one_le_primeProdLt j))
      _ = _ := by ring
  have hsq : ∑ q ∈ I, ∑ r ∈ I, wt ψ q * wt ψ r ≤ 4 := by
    rw [← Finset.sum_mul_sum]; nlinarith [hS1, hS2]
  have hsumE : ∑ j ∈ Finset.range (Y * Y), ∑ q ∈ I, ∑ r ∈ I, wt ψ q * wt ψ r * E j q r ≤
      max KS 0 * 2 ^ 65 :=
    calc _ ≤ ∑ j ∈ Finset.range (Y * Y), max KS 0 * (primeProdLt j / primeThr j) :=
          Finset.sum_le_sum fun j _ ↦ hEj j
      _ = max KS 0 * ∑ j ∈ Finset.range (Y * Y), primeProdLt j / primeThr j := by
          rw [Finset.mul_sum]
      _ ≤ max KS 0 * 2 ^ 65 := mul_le_mul_of_nonneg_left (sum_primeProdLt_div_primeThr_le _) hKS0
  calc ∑ q ∈ I, ∑ r ∈ I, wt ψ q * wt ψ r * (1 + pvProduct ψ q r)
      ≤ ∑ q ∈ I, ∑ r ∈ I, ((1 + Real.exp 15) * (wt ψ q * wt ψ r) +
          Real.exp 15 * ∑ j ∈ Finset.range (Y * Y), wt ψ q * wt ψ r * E j q r) := by
        refine Finset.sum_le_sum fun q hq ↦ Finset.sum_le_sum fun r hr ↦ ?_
        have hw : 0 ≤ wt ψ q * wt ψ r := mul_nonneg (hw0 q) (hw0 r)
        have := mul_le_mul_of_nonneg_left (hPb q hq r hr) hw
        rw [← Finset.mul_sum]
        linear_combination this
    _ = (1 + Real.exp 15) * ∑ q ∈ I, ∑ r ∈ I, wt ψ q * wt ψ r +
          Real.exp 15 * ∑ j ∈ Finset.range (Y * Y),
            ∑ q ∈ I, ∑ r ∈ I, wt ψ q * wt ψ r * E j q r := by
        rw [← sum_sum_sum_comm]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (1 + Real.exp 15) * 4 + Real.exp 15 * (max KS 0 * 2 ^ 65) :=
        add_le_add (mul_le_mul_of_nonneg_left hsq (by positivity))
          (mul_le_mul_of_nonneg_left hsumE (Real.exp_pos 15).le)

/-- **The second moment bound** $\sum_{X \le q, r \le Y} \lambda(\mathcal{A}_q \cap \mathcal{A}_r)
\ll 1$, uniformly over $\psi \in [0, 1/2]$ and blocks with $\sum_{X \le q \le Y}
\psi(q)\varphi(q)/q \in [1, 2]$. -/
private theorem exists_second_moment_bound (hO : OverlapEstimate) (hS : SecondMomentBound) :
    ∃ B : ℝ, 0 < B ∧ ∀ ψ : ℕ → ℝ, (∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) → ∀ X Y : ℕ, 1 ≤ X → X ≤ Y →
      1 ≤ ∑ q ∈ Finset.Icc X Y, wt ψ q → ∑ q ∈ Finset.Icc X Y, wt ψ q ≤ 2 →
      ∑ q ∈ Finset.Icc X Y, ∑ r ∈ Finset.Icc X Y,
        (volume (approxSet ψ q ∩ approxSet ψ r)).toReal ≤ B := by
  obtain ⟨K, hK⟩ := hO
  obtain ⟨KS, hKS⟩ := hS
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hKS0 : 0 ≤ max KS 0 := le_max_right _ _
  refine ⟨4 + 4 * max K 0 * ((1 + Real.exp 15) * 4 + Real.exp 15 * (max KS 0 * 2 ^ 65)) + 1,
    by positivity, ?_⟩
  intro ψ hψ X Y hX hXY hS1 hS2
  have h1 := sum_volume_inter_le hK hψ (I := Finset.Icc X Y)
    (fun q hq ↦ by rw [Finset.mem_Icc] at hq; omega)
  have h2 := sum_wt_pvProduct_le hKS hψ hX hXY hS1 hS2
  have h3 : ∑ q ∈ Finset.Icc X Y, 2 * wt ψ q ≤ 4 := by rw [← Finset.mul_sum]; linarith
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * max K 0)
  linarith

/-- **Koukoulopoulos–Maynard Theorem 1 for $0 \le \psi \le 1/2$, assuming Lemma 5.3 and
Proposition 5.4.** If $0 \le \psi \le 1/2$ and $\sum_q \psi(q)\varphi(q)/q$ diverges, the
limsup set has measure $1$: each tail union $\bigcup_{q \ge n}\mathcal{A}_q$ has measure at least a
fixed $c > 0$ by the second moment bound, so $\lambda(\mathcal{A}) > 0$, and Gallagher's zero-one
law gives $\lambda(\mathcal{A}) = 1$. -/
theorem dsCore_small (hO : OverlapEstimate) (hS : SecondMomentBound) {ψ : ℕ → ℝ}
    (hψ : ∀ q, 0 ≤ ψ q ∧ ψ q ≤ 1 / 2) (hdiv : ¬ Summable (fun q ↦ ψ q * Nat.totient q / q)) :
    volume (limsupSet ψ) = 1 := by
  obtain ⟨B, hB, hBb⟩ := exists_second_moment_bound hO hS
  have hA : ∀ q, MeasurableSet (approxSet ψ q) := measurableSet_approxSet ψ
  -- each tail union has measure at least `3 / B`
  have hblock : ∀ n : ℕ, ENNReal.ofReal (3 / B) ≤ volume (⋃ i, approxSet ψ (i + n)) := by
    intro n
    have hX : 1 ≤ n + 1 := by omega
    obtain ⟨Y, hXY, h1, h2⟩ := exists_block (wt_nonneg fun q ↦ (hψ q).1)
      (fun q ↦ (wt_le_half hψ q).trans (by norm_num)) hdiv hX
    have hmom := hBb ψ hψ (n + 1) Y hX hXY h1 h2
    have hcs := two_mul_sum_toReal_le (I := Finset.Icc (n + 1) Y) hA (approxSet_subset_Icc ψ) B
    have hsum : ∑ i ∈ Finset.Icc (n + 1) Y, (volume (approxSet ψ i)).toReal =
        2 * ∑ i ∈ Finset.Icc (n + 1) Y, wt ψ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦
        volume_approxSet_toReal hψ (by rw [Finset.mem_Icc] at hi; omega)
    rw [hsum] at hcs
    set u := (volume (⋃ i ∈ Finset.Icc (n + 1) Y, approxSet ψ i)).toReal
    have hu : 3 / B ≤ u := by
      rw [div_le_iff₀ hB]
      nlinarith
    have hsub : (⋃ i ∈ Finset.Icc (n + 1) Y, approxSet ψ i) ⊆ ⋃ i, approxSet ψ (i + n) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx ⊢
      obtain ⟨i, hi, hx⟩ := hx
      refine ⟨i - n, ?_⟩
      rwa [Nat.sub_add_cancel (by rw [Finset.mem_Icc] at hi; omega)]
    have hfin : volume (⋃ i ∈ Finset.Icc (n + 1) Y, approxSet ψ i) ≠ ⊤ :=
      ((measure_mono (Set.iUnion₂_subset fun i _ ↦ approxSet_subset_Icc ψ i)).trans_lt
        (by simp [Real.volume_Icc])).ne
    calc ENNReal.ofReal (3 / B) ≤ ENNReal.ofReal u := ENNReal.ofReal_le_ofReal hu
      _ = volume (⋃ i ∈ Finset.Icc (n + 1) Y, approxSet ψ i) := ENNReal.ofReal_toReal hfin
      _ ≤ _ := measure_mono hsub
  have hlim : limsupSet ψ = ⋂ n : ℕ, ⋃ i, approxSet ψ (i + n) := by
    rw [limsupSet_eq, Filter.limsup_eq_iInf_iSup_of_nat']
    rfl
  have hanti : Antitone fun n : ℕ ↦ ⋃ i, approxSet ψ (i + n) := by
    intro m n hmn x hx
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨i, hi⟩ := hx
    exact ⟨i + (n - m), by rwa [Nat.add_assoc, Nat.sub_add_cancel hmn]⟩
  have hpos : volume (limsupSet ψ) ≠ 0 := by
    rw [hlim, hanti.measure_iInter (fun n ↦ (MeasurableSet.iUnion fun i ↦ hA _).nullMeasurableSet)
      ⟨0, ((measure_mono (Set.iUnion_subset fun i ↦ approxSet_subset_Icc ψ _)).trans_lt
        (by simp [Real.volume_Icc])).ne⟩]
    refine ne_of_gt (lt_of_lt_of_le ?_ (le_iInf hblock))
    exact ENNReal.ofReal_pos.2 (by positivity)
  refine (volume_limsupSet_eq_zero_or_one ψ (fun q ↦ (hψ q).1) ?_).resolve_left hpos
  exact squeeze_zero (fun n ↦ div_nonneg (hψ n).1 (Nat.cast_nonneg n))
    (fun n ↦ div_le_div_of_nonneg_right (hψ n).2 (Nat.cast_nonneg n))
    (tendsto_const_div_atTop_nhds_zero_nat (1 / 2))

/-- Monotonicity of the limsup set: if $\psi \le \psi'$, then
`limsupSet ψ ⊆ limsupSet ψ'`. -/
lemma limsupSet_mono {ψ ψ' : ℕ → ℝ} (h : ∀ q, ψ q ≤ ψ' q) : limsupSet ψ ⊆ limsupSet ψ' :=
  fun _ hx ↦ Set.Infinite.mono (fun q hq ↦ approxSet_mono (h q) hq) hx

/-- **Koukoulopoulos–Maynard Theorem 1 from Lemmas 5.2, 5.3 and Proposition 5.4** (proof of
Theorem 1 assuming Proposition 5.4, Section 5). Split $\psi = \psi_1 + \psi_2$ with
$\psi_1 = \psi \mathbf{1}_{\psi > 1/2}$: if $\sum_q \psi_1(q)\varphi(q)/q$ diverges, Lemma 5.2
(`LargeValuesStatement`) applies to $\psi_1$; otherwise $\sum_q \psi_2(q)\varphi(q)/q$ diverges
and `dsCore_small` applies to $\psi_2 \le 1/2$. -/
theorem dsCore_of (hO : OverlapEstimate) (hS : SecondMomentBound) (hL : LargeValuesStatement) :
    DSCore := by
  intro ψ hψ hdiv
  set ψ₁ : ℕ → ℝ := fun q ↦ if 1 / 2 < ψ q then ψ q else 0 with hψ₁
  set ψ₂ : ℕ → ℝ := fun q ↦ if 1 / 2 < ψ q then 0 else ψ q with hψ₂
  have hle : volume (limsupSet ψ) ≤ 1 :=
    (measure_mono (limsupSet_subset_Icc ψ)).trans (by simp [Real.volume_Icc])
  have h1le : ∀ q, ψ₁ q ≤ ψ q := fun q ↦ by
    simp only [hψ₁]; split_ifs <;> linarith [hψ q]
  have h2le : ∀ q, ψ₂ q ≤ ψ q := fun q ↦ by
    simp only [hψ₂]; split_ifs <;> linarith [hψ q]
  by_cases h1 : Summable (fun q ↦ ψ₁ q * Nat.totient q / q)
  · have h2 : ¬ Summable (fun q ↦ ψ₂ q * Nat.totient q / q) := by
      intro h2
      refine hdiv ((h1.add h2).congr fun q ↦ ?_)
      simp only [hψ₁, hψ₂]; split_ifs <;> ring
    have hψ₂b : ∀ q, 0 ≤ ψ₂ q ∧ ψ₂ q ≤ 1 / 2 := fun q ↦ by
      simp only [hψ₂]; split_ifs with h
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨hψ q, not_lt.1 h⟩
    have := dsCore_small hO hS hψ₂b h2
    exact le_antisymm hle (this.symm.le.trans (measure_mono (limsupSet_mono h2le)))
  · have hval : ∀ q, ψ₁ q = 0 ∨ 1 / 2 ≤ ψ₁ q := fun q ↦ by
      simp only [hψ₁]; split_ifs with h
      · exact Or.inr h.le
      · exact Or.inl rfl
    have := hL ψ₁ hval h1
    exact le_antisymm hle (this.symm.le.trans (measure_mono (limsupSet_mono h1le)))

end MathlibExt.NumberTheory.DuffinSchaeffer
