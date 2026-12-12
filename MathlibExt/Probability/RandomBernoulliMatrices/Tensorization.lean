/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.SingleRow
import Mathlib.Algebra.Order.Star.Real

/-!
# Tensorization

Lemma 3.2 of the paper (after M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and
invertibility of random matrices*, Adv. Math. 218 (2008)), on the finite model with independent
rows: the row functions `g a` are evaluated at row `a` of a Boolean `α × β` matrix.

Part (1) is proved by the exponential moment `E exp(-∑ ξ_a² / ε²) = ∏ E exp(-ξ_a² / ε²)`
(`bernExp_prod_rows`) and a dyadic bound on each factor; part (2) by counting the rows with
`|ξ_a| > η`. Lemma 3.5 of the paper follows from part (2).

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

universe u v

/-- Expectation commutes with finite sums. -/
private theorem wExp_finsetSum {ι κ : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (s : Finset κ)
    (f : κ → (ι → Bool) → ℝ) :
    wExp q (fun v => ∑ j ∈ s, f j v) = ∑ j ∈ s, wExp q (f j) := by
  unfold wExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- A nonnegative function has nonnegative Bernoulli expectation. -/
private theorem bernExp_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ} (hp₀ : 0 ≤ p)
    (hp₁ : p ≤ 1) {f : (ι → Bool) → ℝ} (hf : ∀ v, 0 ≤ f v) : 0 ≤ bernExp p f :=
  Finset.sum_nonneg fun v _ => mul_nonneg (wWeight_nonneg (isCoinVec_const hp₀ hp₁) v) (hf v)

/-- `exp (-x) ≤ x⁻¹` at `x = 4 ^ j`, in the form `(1 / 4) ^ j`. -/
private theorem exp_neg_four_pow_le (j : ℕ) : Real.exp (-(4 : ℝ) ^ j) ≤ (1 / 4 : ℝ) ^ j := by
  have h4 : (0 : ℝ) < 4 ^ j := by positivity
  have h := Real.add_one_le_exp ((4 : ℝ) ^ j)
  rw [Real.exp_neg, one_div_pow, one_div]
  exact inv_anti₀ h4 (by linarith)

/-- The one-row factor of part (1): if `P(|f| ≤ ε) ≤ K ε` for all `ε ≥ ε₀`, then
`E exp(-f² / ε²) ≤ 5 K ε` for all `ε ≥ ε₀`, by splitting into the dyadic shells
`2 ^ j ε < |f| ≤ 2 ^ (j + 1) ε`. -/
private theorem bernExp_exp_neg_sq_le {β : Type*} [Fintype β] [DecidableEq β] {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (f : (β → Bool) → ℝ) {K ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε, ε₀ ≤ ε → bernProb p {w | |f w| ≤ ε} ≤ K * ε) {ε : ℝ} (hε : ε₀ ≤ ε) :
    bernExp p (fun w => Real.exp (-(f w) ^ 2 / ε ^ 2)) ≤ 5 * K * ε := by
  have hε0 : 0 < ε := hε₀.trans_le hε
  have hq : IsCoinVec (fun _ : β => p) := isCoinVec_const hp₀ hp₁
  set I : ℝ → (β → Bool) → ℝ := fun c => ({w | |f w| ≤ c} : Set (β → Bool)).indicator 1
    with hI
  set M : ℝ := ∑ w, |f w|
  set J : ℕ := ⌊M / ε⌋₊ + 1
  have hIval : ∀ c w, I c w = if |f w| ≤ c then 1 else 0 := by
    intro c w
    simp [hI, Set.indicator_apply]
  have hInn : ∀ c w, 0 ≤ I c w := by
    intro c w
    rw [hIval]
    split_ifs <;> norm_num
  have hpt : ∀ w, Real.exp (-(f w) ^ 2 / ε ^ 2) ≤
      I ε w + ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j * I (2 ^ (j + 1) * ε) w := by
    intro w
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j * I (2 ^ (j + 1) * ε) w :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hInn _ _)
    by_cases hw : |f w| ≤ ε
    · have h1 : Real.exp (-(f w) ^ 2 / ε ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (f w)]) (by positivity)
      rw [hIval, ite_eq_left hw]
      linarith
    · push Not at hw
      set y : ℝ := |f w| / ε with hy
      have hy1 : 1 < y := by rw [hy, lt_div_iff₀ hε0]; linarith
      have hy0 : 0 ≤ y := by linarith
      set k : ℕ := ⌊y⌋₊
      have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hy1.le)
      set j : ℕ := Nat.log 2 k
      have hjk : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
      have hkj : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
      have hyk : (k : ℝ) ≤ y := Nat.floor_le hy0
      have hyk' : y < (k : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2j : (2 : ℝ) ^ j ≤ y := le_trans (by exact_mod_cast hjk) hyk
      have hy2 : y ≤ (2 : ℝ) ^ (j + 1) := by
        have : (k : ℝ) + 1 ≤ 2 ^ (j + 1) := by exact_mod_cast hkj
        linarith
      have hjJ : j ∈ Finset.range J := by
        rw [Finset.mem_range]
        have hyM : y ≤ M / ε := by
          rw [hy]
          gcongr
          exact Finset.single_le_sum (f := fun w => |f w|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ w)
        have : k ≤ ⌊M / ε⌋₊ := Nat.floor_mono hyM
        have := Nat.log_le_self 2 k
        omega
      have hIj : I (2 ^ (j + 1) * ε) w = 1 := by
        rw [hIval, ite_eq_left]
        rw [hy, div_le_iff₀ hε0] at hy2
        exact hy2
      have hexp : Real.exp (-(f w) ^ 2 / ε ^ 2) ≤ (1 / 4 : ℝ) ^ j := by
        refine le_trans (Real.exp_le_exp.mpr ?_) (exp_neg_four_pow_le j)
        have hfy : (f w) ^ 2 / ε ^ 2 = y ^ 2 := by
          rw [hy, div_pow, sq_abs]
        have h4 : (4 : ℝ) ^ j ≤ y ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h2j 2
          rw [← pow_mul, mul_comm, pow_mul] at this
          norm_num at this
          exact this
        rw [neg_div, hfy]
        linarith
      have hterm : (1 / 4 : ℝ) ^ j ≤
          ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j * I (2 ^ (j + 1) * ε) w := by
        have := Finset.single_le_sum
          (f := fun j => (1 / 4 : ℝ) ^ j * I (2 ^ (j + 1) * ε) w)
          (fun i _ => mul_nonneg (by positivity) (hInn _ _)) hjJ
        simpa [hIj] using this
      linarith [hInn ε w]
  have hP : ∀ c, ε₀ ≤ c → bernExp p (I c) ≤ K * c := by
    intro c hc
    have := h c hc
    simp only [bernProb, bernExp] at this ⊢
    rw [wProb_eq_wExp] at this
    exact this
  calc bernExp p (fun w => Real.exp (-(f w) ^ 2 / ε ^ 2))
      ≤ bernExp p (fun w => I ε w +
          ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j * I (2 ^ (j + 1) * ε) w) := wExp_mono hq hpt
    _ = bernExp p (I ε) +
          ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j * bernExp p (I (2 ^ (j + 1) * ε)) := by
        simp only [bernExp]
        rw [wExp_add, wExp_finsetSum]
        simp_rw [wExp_const_mul]
    _ ≤ K * ε + ∑ j ∈ Finset.range J, (1 / 4 : ℝ) ^ j * (K * (2 ^ (j + 1) * ε)) := by
        gcongr with j hj
        · exact hP ε hε
        · refine hP _ ?_
          have : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
          nlinarith
    _ = K * ε + 2 * K * ε * ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have : (1 / 4 : ℝ) ^ j * 2 ^ j = (1 / 2) ^ j := by
          rw [← mul_pow]; norm_num
        rw [pow_succ]
        linear_combination (2 * K * ε) * this
    _ ≤ K * ε + 2 * K * ε * 2 := by
        have hK : 0 ≤ K := by
          have := h ε hε
          have h0 : 0 ≤ bernProb p {w | |f w| ≤ ε} := wProb_nonneg hq _
          by_contra hK
          push Not at hK
          nlinarith
        gcongr
        exact sum_geometric_two_le J
    _ = 5 * K * ε := by ring

/-- **Tensorization, part (1).** There is a universal constant `C > 0` such that the following
holds for `p ∈ [0, 1]`, `K > 0` and `ε₀ > 0`. If each row function `g a` of a random
Bernoulli(`p`) matrix satisfies the small-ball bound `P(|g a| ≤ ε) ≤ K ε` for all `ε ≥ ε₀`, then
for `ε ≥ ε₀` the probability that `∑ a, (g a)² ≤ ε² |α|` is at most `(C K ε) ^ |α|`. -/
theorem tensorization_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) (β : Type v) [Fintype α] [DecidableEq α] [Fintype β]
      [DecidableEq β] (p : ℝ), 0 ≤ p → p ≤ 1 → ∀ (g : α → (β → Bool) → ℝ) (K ε₀ : ℝ),
        0 < K → 0 < ε₀ →
        (∀ a, ∀ ε, ε₀ ≤ ε → bernProb p {w | |g a w| ≤ ε} ≤ K * ε) →
        ∀ ε, ε₀ ≤ ε →
          bernProb p {w : α × β → Bool |
              ∑ a, (g a (fun b => w (a, b))) ^ 2 ≤ ε ^ 2 * Fintype.card α} ≤
            (C * K * ε) ^ Fintype.card α := by
  refine ⟨5 * Real.exp 1, by positivity, ?_⟩
  intro α β _ _ _ _ p hp₀ hp₁ g K ε₀ hK hε₀ h ε hε
  have hε0 : 0 < ε := hε₀.trans_le hε
  have hq : IsCoinVec (fun _ : α × β => p) := isCoinVec_const hp₀ hp₁
  set N : ℕ := Fintype.card α
  have hpt : ∀ w : α × β → Bool,
      ({w : α × β → Bool | ∑ a, (g a (fun b => w (a, b))) ^ 2 ≤ ε ^ 2 * N} : Set _).indicator
          1 w ≤
        Real.exp N * ∏ a, Real.exp (-(g a (fun b => w (a, b))) ^ 2 / ε ^ 2) := by
    intro w
    rw [← Real.exp_sum, ← Real.exp_add, Set.indicator_apply]
    split_ifs with hw
    · rw [Pi.one_apply, Real.one_le_exp_iff]
      simp only [Set.mem_ofPred_eq] at hw
      rw [← Finset.sum_div, Finset.sum_neg_distrib, neg_div, ← sub_eq_add_neg, sub_nonneg,
        div_le_iff₀ (by positivity)]
      linarith
    · exact (Real.exp_pos _).le
  calc bernProb p {w : α × β → Bool | ∑ a, (g a (fun b => w (a, b))) ^ 2 ≤ ε ^ 2 * N}
      ≤ bernExp p (fun w : α × β → Bool =>
          Real.exp N * ∏ a, Real.exp (-(g a (fun b => w (a, b))) ^ 2 / ε ^ 2)) := by
        simp only [bernProb, bernExp]
        rw [wProb_eq_wExp]
        exact wExp_mono hq hpt
    _ = Real.exp N * ∏ a, bernExp p (fun w => Real.exp (-(g a w) ^ 2 / ε ^ 2)) := by
        simp only [bernExp]
        rw [wExp_const_mul]
        congr 1
        exact bernExp_prod_rows p (fun a w => Real.exp (-(g a w) ^ 2 / ε ^ 2))
    _ ≤ Real.exp N * ∏ _a : α, 5 * K * ε := by
        gcongr with a
        · exact fun a _ => bernExp_nonneg (ι := β) hp₀ hp₁ fun _ => (Real.exp_pos _).le
        · exact bernExp_exp_neg_sq_le hp₀ hp₁ (g a) hε₀ (h a) hε
    _ = (5 * Real.exp 1 * K * ε) ^ N := by
        rw [Finset.prod_const, Finset.card_univ, ← mul_one (N : ℝ), Real.exp_nat_mul]
        ring

/-- **Tensorization, part (2).** Let `p ∈ [0, 1]`, `η > 0` and `τ ≥ 0`. If each row function
`g a` of a random Bernoulli(`p`) matrix satisfies `P(|g a| ≤ η) ≤ τ`, then for `0 < ε ≤ 1` the
probability that `∑ a, (g a)² ≤ η² ε |α|` is at most `(e / ε) ^ (ε |α|) * τ ^ (|α| - ε |α|)`. -/
theorem tensorization_two {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (g : α → (β → Bool) → ℝ) {η τ : ℝ} (hη : 0 < η)
    (hτ : 0 ≤ τ) (h : ∀ a, bernProb p {w | |g a w| ≤ η} ≤ τ) {ε : ℝ} (hε₀ : 0 < ε)
    (hε₁ : ε ≤ 1) :
    bernProb p {w : α × β → Bool |
        ∑ a, (g a (fun b => w (a, b))) ^ 2 ≤ η ^ 2 * (ε * Fintype.card α)} ≤
      (Real.exp 1 / ε) ^ (ε * Fintype.card α) *
        τ ^ ((Fintype.card α : ℝ) - ε * Fintype.card α) := by
  classical
  have hq : IsCoinVec (fun _ : α × β => p) := isCoinVec_const hp₀ hp₁
  set N : ℕ := Fintype.card α with hN
  set x : ℝ := ε * N with hx
  have hNx : 0 ≤ (N : ℝ) - x := by
    rw [hx]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  by_cases hτ1 : 1 ≤ τ
  · refine (wProb_le_one hq _).trans (one_le_mul_of_one_le_of_one_le ?_ ?_)
    · refine Real.one_le_rpow ?_ (by positivity)
      rw [le_div_iff₀ hε₀]
      linarith [Real.add_one_le_exp 1]
    · exact Real.one_le_rpow hτ1 hNx
  push Not at hτ1
  -- The bad row sets: rows `a ∈ T` are unconstrained, the others satisfy `|g a| ≤ η`.
  set 𝒯 : Finset (Finset α) :=
    (Finset.univ : Finset α).powerset.filter fun T => (T.card : ℝ) ≤ x
  set S : Finset α → α → Set (β → Bool) :=
    fun T a => if a ∈ T then Set.univ else {v | |g a v| ≤ η}
  set E : Finset α → Set (α × β → Bool) :=
    fun T => {w | ∀ a, (fun b => w (a, b)) ∈ S T a}
  have hsub : {w : α × β → Bool | ∑ a, (g a (fun b => w (a, b))) ^ 2 ≤ η ^ 2 * x} ⊆
      ⋃ T ∈ 𝒯, E T := by
    intro w hw
    simp only [Set.mem_ofPred_eq] at hw
    set T : Finset α := Finset.univ.filter fun a => η < |g a (fun b => w (a, b))|
    have hT : (T.card : ℝ) * η ^ 2 ≤ η ^ 2 * x := by
      calc (T.card : ℝ) * η ^ 2 = ∑ _a ∈ T, η ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ a ∈ T, (g a (fun b => w (a, b))) ^ 2 := by
            refine Finset.sum_le_sum fun a ha => ?_
            have ha' : η < |g a (fun b => w (a, b))| := (Finset.mem_filter.mp ha).2
            rw [← sq_abs (g a _)]
            exact pow_le_pow_left₀ hη.le ha'.le 2
        _ ≤ ∑ a, (g a (fun b => w (a, b))) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => sq_nonneg _
        _ ≤ η ^ 2 * x := hw
    have hTx : (T.card : ℝ) ≤ x := by
      have hη2 : 0 < η ^ 2 := by positivity
      nlinarith
    refine Set.mem_biUnion (x := T) ?_ ?_
    · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hTx⟩
    · intro a
      by_cases ha : a ∈ T
      · simp [S, ha]
      · have : ¬ η < |g a (fun b => w (a, b))| := fun h' =>
          ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        simp only [S, ha, ite_false, Set.mem_ofPred_eq]
        exact not_lt.mp this
  have hET : ∀ T ∈ 𝒯, bernProb p (E T) ≤ τ ^ ((N : ℝ) - x) := by
    intro T hT
    have hTx : (T.card : ℝ) ≤ x := (Finset.mem_filter.mp hT).2
    have hTN : T.card ≤ N := Finset.card_le_univ T
    have hprod : bernProb p (E T) = ∏ a, bernProb p (S T a) := bernProb_rows p (S T)
    have hle : ∏ a, bernProb p (S T a) ≤ ∏ a, (if a ∈ Tᶜ then τ else 1) := by
      refine Finset.prod_le_prod₀ (fun a _ => wProb_nonneg (isCoinVec_const hp₀ hp₁) _)
        fun a _ => ?_
      by_cases ha : a ∈ T
      · simp only [S, ha, ite_true, Finset.mem_compl, not_true_eq_false, ite_false]
        exact (wProb_univ _).le
      · simp only [S, ha, ite_false, Finset.mem_compl, not_false_eq_true, ite_true]
        exact h a
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, Finset.card_compl] at hle
    rw [hprod]
    refine hle.trans ?_
    rw [← Real.rpow_natCast, Nat.cast_sub hTN]
    exact Real.rpow_le_rpow_of_exponent_ge' hτ hτ1.le hNx (by linarith)
  have hcard : (𝒯.card : ℝ) ≤ (Real.exp 1 / ε) ^ x := by
    have hεx : 0 < ε ^ x := Real.rpow_pos_of_pos hε₀ x
    calc (𝒯.card : ℝ) = ∑ _T ∈ 𝒯, (1 : ℝ) := by simp
      _ ≤ ∑ T ∈ 𝒯, ε ^ ((T.card : ℝ) - x) := by
          refine Finset.sum_le_sum fun T hT => ?_
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε₀ hε₁
            (by linarith [(Finset.mem_filter.mp hT).2])
      _ ≤ ∑ T ∈ (Finset.univ : Finset α).powerset, ε ^ ((T.card : ℝ) - x) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => (Real.rpow_pos_of_pos hε₀ _).le
      _ = (∑ T ∈ (Finset.univ : Finset α).powerset,
            ε ^ T.card * 1 ^ ((Finset.univ : Finset α).card - T.card)) / ε ^ x := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [Real.rpow_sub hε₀, Real.rpow_natCast, one_pow, mul_one]
      _ = (ε + 1) ^ N / ε ^ x := by
          rw [Finset.sum_pow_mul_eq_add_pow, Finset.card_univ]
      _ ≤ Real.exp x / ε ^ x := by
          gcongr
          calc (ε + 1) ^ N ≤ Real.exp ε ^ N :=
                pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp ε) N
            _ = Real.exp x := by rw [← Real.exp_nat_mul, hx, mul_comm]
      _ = (Real.exp 1 / ε) ^ x := by
          rw [Real.div_rpow (Real.exp_pos 1).le hε₀.le, Real.exp_one_rpow]
  calc bernProb p {w : α × β → Bool | ∑ a, (g a (fun b => w (a, b))) ^ 2 ≤ η ^ 2 * x}
      ≤ bernProb p (⋃ T ∈ 𝒯, E T) := wProb_mono hq hsub
    _ ≤ ∑ T ∈ 𝒯, bernProb p (E T) := wProb_biUnion_le hq 𝒯 E
    _ ≤ ∑ _T ∈ 𝒯, τ ^ ((N : ℝ) - x) := Finset.sum_le_sum hET
    _ = 𝒯.card * τ ^ ((N : ℝ) - x) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.exp 1 / ε) ^ x * τ ^ ((N : ℝ) - x) := by
        gcongr

/-- **Lemma 3.5 of the paper**, with `1 - p` relaxed to `1 - p + ε'` (enough for
Proposition 3.6). Let `p ∈ (0, 1/2]` and `ε' > 0`. There is `γ > 0` such that for every
`ε ∈ (0, 1]`, all `m` and `n`, every shift `s` and every unit vector `x ∈ ℝⁿ`, the probability
that `‖(B + s J) x‖ ≤ γ √(ε m)` for an `m × n` Bernoulli(`p`) matrix `B` is at most
`(e / ε) ^ (ε m) (1 - p + ε') ^ (m - ε m)`. -/
theorem bernProb_shifted_image_small_le {p ε' : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1 / 2)
    (hε' : 0 < ε') :
    ∃ γ : ℝ, 0 < γ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ (m n : ℕ) (s : ℝ)
      (x : EuclideanSpace ℝ (Fin n)), ‖x‖ = 1 →
        bernProb p {a : Fin m × Fin n → Bool |
            ‖(boolMat a + constMat s).toEuclideanLin x‖ ≤ γ * Real.sqrt (ε * m)} ≤
          (Real.exp 1 / ε) ^ (ε * m) * (1 - p + ε') ^ ((m : ℝ) - ε * m) := by
  obtain ⟨r, hr, hlev⟩ := exists_levyConc_le_one_sub hp₀ hp₁ hε'
  refine ⟨r, hr, fun ε hε₀ hε₁ m n s x hx => ?_⟩
  set c : ℝ := s * ∑ j, x j
  -- Row `i` of `(B + s J) x` is the Bernoulli sum of row `i` of `B`, shifted by `c`.
  set g : Fin m → (Fin n → Bool) → ℝ := fun _ w => bsum (fun j => x j) w + c
  have hrow : ∀ (a : Fin m × Fin n → Bool) (i : Fin m),
      ((boolMat a + constMat s).toEuclideanLin x) i = g i (fun j => a (i, j)) := by
    intro a i
    simp only [g, c, bsum, Matrix.toEuclideanLin, boolMat, constMat]
    simp [Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib, Finset.mul_sum, ite_mul]
  have hg : ∀ i, bernProb p {w | |g i w| ≤ r} ≤ 1 - p + ε' := by
    intro i
    have h1 := smallBall_le_levyConc hp₀.le (by linarith) (fun j => x j) (-c) r
    have h2 := hlev n x hx
    have hset : {w : Fin n → Bool | |g i w| ≤ r} =
        {w | |bsum (fun j => x j) w - -c| ≤ r} := by
      ext w
      simp [g, sub_neg_eq_add]
    rw [hset]
    exact h1.trans h2
  have hεm : 0 ≤ ε * m := by positivity
  have hsub : {a : Fin m × Fin n → Bool |
        ‖(boolMat a + constMat s).toEuclideanLin x‖ ≤ r * Real.sqrt (ε * m)} ⊆
      {w : Fin m × Fin n → Bool |
        ∑ i, (g i (fun j => w (i, j))) ^ 2 ≤ r ^ 2 * (ε * Fintype.card (Fin m))} := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at ha ⊢
    have h2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hεm] at h2
    rw [Fintype.card_fin]
    simpa only [hrow] using h2
  have hτ : 0 ≤ 1 - p + ε' := by linarith
  have := tensorization_two hp₀.le (by linarith) g hr hτ hg hε₀ hε₁ (β := Fin n)
  rw [Fintype.card_fin] at this
  exact (wProb_mono (isCoinVec_const hp₀.le (by linarith)) hsub).trans
    (by rw [Fintype.card_fin]; exact this)

end MathlibExt.Probability.RandomBernoulliMatrices
