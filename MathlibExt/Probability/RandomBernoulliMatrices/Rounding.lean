/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.RandomBernoulliMatrices.Basic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Algebra.Order.Star.Real

/-!
# Randomized rounding

Lemma 5.2 of K. Tikhomirov, *Singularity of random Bernoulli matrices* (arXiv:1812.09016): a real
vector with good small-ball estimates at scales `t ≥ √n` has an integer approximation (in `ℓ∞`)
keeping those estimates, the Lévy concentration at scale `√n` up to a constant, and the
coordinate sum up to `O(√n)`.

The proof rounds each coordinate up with probability equal to its fractional part (the product
weight `wWeight (fun i => Int.fract (y i))`), so that the rounding error of every Bernoulli sum
has mean zero and variance at most `n / 4`. Chebyshev's inequality, a dyadic layer-cake bound
and Markov's inequality at the scales `2 ^ k √n` show that the three bad events have total
probability `1/4 + 1/18 + 1/16 < 1`, so some rounding avoids all of them. The constants are
`C = 36` and `c = 1/8`. (The paper's proof writes `≤ CL` where `≤ CLt` is meant, and its event
probabilities `9/16 + 2/3 + 37/48` sum to exactly `2`; the looser constants here avoid both.)

## References

* K. Tikhomirov, *Singularity of random Bernoulli matrices*, Ann. of Math. 191 (2020),
  arXiv:1812.09016.
-/

@[expose] public section

namespace MathlibExt.Probability.RandomBernoulliMatrices

open Finset

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem wExp_finset_sum {α : Type*} (q : ι → ℝ) (s : Finset α)
    (F : α → (ι → Bool) → ℝ) :
    wExp q (fun u => ∑ k ∈ s, F k u) = ∑ k ∈ s, wExp q (F k) := by
  unfold wExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem wExp_mul_coord (q : ι → ℝ) (g : ι → Bool → ℝ) (i j : ι) :
    wExp q (fun u => g i (u i) * g j (u j)) =
      ∏ k, (q k * ((if k = i then g i true else 1) * (if k = j then g j true else 1)) +
        (1 - q k) * ((if k = i then g i false else 1) * (if k = j then g j false else 1))) := by
  rw [← wExp_prod q (fun k b => (if k = i then g i b else 1) * (if k = j then g j b else 1))]
  congr 1
  funext u
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
  simp

private theorem wProb_eq_zero_of_forall (q : ι → ℝ) {P : (ι → Bool) → Prop} (h : ∀ u, ¬ P u) :
    wProb q {u | P u} = 0 := by
  unfold wProb
  exact Finset.sum_eq_zero fun u _ => Set.indicator_of_notMem (h u) _

private theorem sum_wWeight_mul_indicator (r : ι → ℝ) (S : Set (ι → Bool)) (c : ℝ) :
    ∑ v, wWeight r v * S.indicator (fun _ => c) v = c * wProb r S := by
  unfold wProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S
  · simp [Set.indicator_of_mem hv, mul_comm]
  · simp [Set.indicator_of_notMem hv]

/-- Fubini for a pair of independent Boolean vectors, with a pointwise bound on the inner
probability. -/
private theorem wExp_wProb_le {q r : ι → ℝ} (hr : IsCoinVec r)
    (P : (ι → Bool) → (ι → Bool) → Prop) (h : (ι → Bool) → ℝ)
    (hh : ∀ v, wProb q {u | P u v} ≤ h v) :
    wExp q (fun u => wProb r {v | P u v}) ≤ ∑ v, wWeight r v * h v := by
  have hswap : wExp q (fun u => wProb r {v | P u v}) = ∑ v, wWeight r v * wProb q {u | P u v} := by
    unfold wExp wProb
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    by_cases hP : P u v
    · rw [Set.indicator_of_mem (show v ∈ {v | P u v} from hP),
        Set.indicator_of_mem (show u ∈ {u | P u v} from hP)]
      ring
    · rw [Set.indicator_of_notMem (show v ∉ {v | P u v} from hP),
        Set.indicator_of_notMem (show u ∉ {u | P u v} from hP)]
      ring
  rw [hswap]
  exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hh v) (wWeight_nonneg hr v)

omit [DecidableEq ι] in
private theorem bsum_sub_bsum (x x' : ι → ℝ) (v : ι → Bool) :
    bsum x v - bsum x' v = bsum (fun i => x i - x' i) v := by
  unfold bsum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

omit [DecidableEq ι] in
private theorem abs_bsum_le (x : ι → ℝ) (v : ι → Bool) : |bsum x v| ≤ ∑ i, |x i| := by
  unfold bsum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs <;> simp

end Helpers

section Rounding

variable {n : ℕ}

/-- Rounding of `y` at the Boolean point `u`: coordinate `i` is `⌊y i⌋ + 1` if `u i` and
`⌊y i⌋` otherwise. -/
private noncomputable def roundAt (y : Fin n → ℝ) (u : Fin n → Bool) : Fin n → ℤ :=
  fun i => ⌊y i⌋ + if u i then 1 else 0

private theorem sub_roundAt (y : Fin n → ℝ) (u : Fin n → Bool) (i : Fin n) :
    y i - (roundAt y u i : ℝ) = Int.fract (y i) - if u i then 1 else 0 := by
  unfold roundAt
  rw [← Int.self_sub_floor]
  split_ifs <;> push_cast <;> ring

private theorem isCoinVec_fract (y : Fin n → ℝ) : IsCoinVec (fun i => Int.fract (y i)) :=
  fun _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The rounding error of a Bernoulli sum has second moment at most `n / 4`. -/
private theorem wExp_sq_bsum_err_le (y : Fin n → ℝ) (v : Fin n → Bool) :
    wExp (fun i => Int.fract (y i))
      (fun u => (bsum (fun i => y i - (roundAt y u i : ℝ)) v) ^ 2) ≤ n / 4 := by
  set q : Fin n → ℝ := fun i => Int.fract (y i) with hq
  set g : Fin n → Bool → ℝ := fun i b => if v i then Int.fract (y i) - (if b then 1 else 0) else 0
    with hg
  have hb : ∀ u, bsum (fun i => y i - (roundAt y u i : ℝ)) v = ∑ i, g i (u i) := by
    intro u
    unfold bsum
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg, sub_roundAt]
  have hmean : ∀ i, q i * g i true + (1 - q i) * g i false = 0 := by
    intro i
    simp only [hg, hq]
    by_cases hv : v i
    · simp [hv]
      ring
    · simp [hv]
  have hvar : ∀ i, q i * (g i true * g i true) + (1 - q i) * (g i false * g i false) ≤ 1 / 4 := by
    intro i
    simp only [hg, hq]
    by_cases hv : v i <;> simp [hv]
    nlinarith [sq_nonneg (Int.fract (y i) - 1 / 2)]
  have hpair : ∀ i j, wExp q (fun u => g i (u i) * g j (u j)) =
      if i = j then q i * (g i true * g i true) + (1 - q i) * (g i false * g i false) else 0 := by
    intro i j
    rw [wExp_mul_coord]
    split_ifs with hij
    · subst hij
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hk
        simp [hk]
      · simp
    · apply Finset.prod_eq_zero (Finset.mem_univ i)
      simpa [hij] using hmean i
  calc wExp q (fun u => (bsum (fun i => y i - (roundAt y u i : ℝ)) v) ^ 2)
      = wExp q (fun u => ∑ i, ∑ j, g i (u i) * g j (u j)) := by
        congr 1
        funext u
        rw [hb, sq, Finset.sum_mul_sum]
    _ = ∑ i, ∑ j, wExp q (fun u => g i (u i) * g j (u j)) := by
        rw [wExp_finset_sum]
        exact Finset.sum_congr rfl fun i _ => wExp_finset_sum _ _ _
    _ = ∑ i, (q i * (g i true * g i true) + (1 - q i) * (g i false * g i false)) := by
        simp_rw [hpair]
        simp
    _ ≤ ∑ _i : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => hvar i
    _ = n / 4 := by simp; ring

/-- Chebyshev's inequality for the rounding error of a Bernoulli sum. -/
private theorem wProb_err_ge_le (y : Fin n → ℝ) (v : Fin n → Bool) {w : ℝ} (hw : 0 < w) :
    wProb (fun i => Int.fract (y i))
      {u | w ≤ |bsum (fun i => y i - (roundAt y u i : ℝ)) v|} ≤ n / (4 * w ^ 2) := by
  have hq := isCoinVec_fract y
  calc _ ≤ wProb (fun i => Int.fract (y i))
        {u | w ^ 2 ≤ (bsum (fun i => y i - (roundAt y u i : ℝ)) v) ^ 2} := by
        apply wProb_mono hq
        intro u hu
        exact (pow_le_pow_left₀ hw.le hu 2).trans_eq (sq_abs _)
    _ ≤ wExp (fun i => Int.fract (y i))
          (fun u => (bsum (fun i => y i - (roundAt y u i : ℝ)) v) ^ 2) / w ^ 2 :=
        wProb_le_wExp_div hq (fun u => sq_nonneg _) (by positivity)
    _ ≤ (n / 4) / w ^ 2 := by
        gcongr
        exact wExp_sq_bsum_err_le y v
    _ = n / (4 * w ^ 2) := by field_simp

/-- Dyadic layer-cake bound: `c / x ^ 2` for `|x| > 2T` is dominated by a sum of indicator
functions of the balls of radius `2 ^ (j + 1) T`. -/
private theorem layer_cake {T R x c : ℝ} (hT : 0 < T) (hx : 2 * T < |x|) (hxR : |x| ≤ R)
    (hc : 0 ≤ c) :
    c / x ^ 2 ≤ ∑ j ∈ Finset.Ico 1 (⌊R / T⌋₊ + 1),
      if |x| ≤ 2 ^ (j + 1) * T then c / (2 ^ j * T) ^ 2 else 0 := by
  set m := ⌊|x| / T⌋₊ with hm
  have h2m : 2 ≤ m := Nat.le_floor (by rw [le_div_iff₀ hT]; push_cast; linarith)
  have hm0 : m ≠ 0 := by omega
  set j := Nat.log 2 m with hj
  have hj1 : 1 ≤ j := Nat.log_pos (by norm_num) h2m
  have hpow : 2 ^ j ≤ m := Nat.pow_log_le_self 2 hm0
  have hlt : m < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hmR : m ≤ ⌊R / T⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right hxR hT.le)
  have hjR : j < ⌊R / T⌋₊ + 1 := by
    have := Nat.lt_two_pow_self (n := j)
    omega
  have hxT : |x| / T < m + 1 := Nat.lt_floor_add_one _
  have hlo : (2 : ℝ) ^ j * T ≤ |x| := by
    have h1 : ((2 ^ j : ℕ) : ℝ) ≤ m := by exact_mod_cast hpow
    have h2 : (m : ℝ) ≤ |x| / T := Nat.floor_le (by positivity)
    push_cast at h1
    rw [le_div_iff₀ hT] at h2
    nlinarith
  have hhi : |x| ≤ 2 ^ (j + 1) * T := by
    have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at h1
    rw [div_lt_iff₀ hT] at hxT
    nlinarith
  have hterm : c / x ^ 2 ≤ if |x| ≤ 2 ^ (j + 1) * T then c / (2 ^ j * T) ^ 2 else 0 := by
    simp only [hhi, ↓reduceIte]
    apply div_le_div_of_nonneg_left hc (by positivity)
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (by positivity) hlo 2
  refine hterm.trans (Finset.single_le_sum
    (f := fun j => if |x| ≤ 2 ^ (j + 1) * T then c / (2 ^ j * T) ^ 2 else 0)
    (fun k _ => ?_) (Finset.mem_Ico.2 ⟨hj1, hjR⟩))
  split_ifs
  · positivity
  · exact le_rfl

/-- The expected mass of Boolean points where the rounded sum is within `T` of `a` while the
original sum is farther than `2T` from `a`. -/
private theorem wExp_far_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) {L a T : ℝ}
    (hL : 0 < L) (hy : ∀ t, Real.sqrt n ≤ t → smallBall p y a t ≤ L * t)
    (hT : Real.sqrt n ≤ T) (hT0 : 0 < T) :
    wExp (fun i => Int.fract (y i)) (fun u => bernProb p
      {v | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ T ∧ 2 * T < |bsum y v - a|}) ≤
      2 * L * n / T := by
  set R := |a| + ∑ i, |y i| with hR
  have hXR : ∀ v, |bsum y v - a| ≤ R := fun v =>
    (abs_sub _ _).trans (by have := abs_bsum_le y v; linarith)
  set J := ⌊R / T⌋₊ with hJ
  set S : ℕ → Set (Fin n → Bool) := fun j => {v | |bsum y v - a| ≤ 2 ^ (j + 1) * T} with hS
  have hbound := wExp_wProb_le (q := fun i => Int.fract (y i)) (isCoinVec_const hp0 hp1)
    (fun u v => |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ T ∧ 2 * T < |bsum y v - a|)
    (fun v => ∑ j ∈ Finset.Ico 1 (J + 1), (S j).indicator (fun _ => (n : ℝ) / (2 ^ j * T) ^ 2) v)
    ?_
  · refine hbound.trans ?_
    calc ∑ v, wWeight (fun _ => p) v *
          ∑ j ∈ Finset.Ico 1 (J + 1), (S j).indicator (fun _ => (n : ℝ) / (2 ^ j * T) ^ 2) v
        = ∑ j ∈ Finset.Ico 1 (J + 1), (n : ℝ) / (2 ^ j * T) ^ 2 * bernProb p (S j) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => sum_wWeight_mul_indicator _ _ _
      _ ≤ ∑ j ∈ Finset.Ico 1 (J + 1), 2 * L * n / T * (1 / 2) ^ j := by
          refine Finset.sum_le_sum fun j _ => ?_
          have h1 : bernProb p (S j) ≤ L * (2 ^ (j + 1) * T) :=
            hy _ (hT.trans (le_mul_of_one_le_left hT0.le (one_le_pow₀ (by norm_num))))
          calc (n : ℝ) / (2 ^ j * T) ^ 2 * bernProb p (S j)
              ≤ (n : ℝ) / (2 ^ j * T) ^ 2 * (L * (2 ^ (j + 1) * T)) := by gcongr
            _ = 2 * L * n / T * (1 / 2) ^ j := by
              rw [one_div_pow]
              field_simp
              ring
      _ = 2 * L * n / T * ∑ j ∈ Finset.Ico 1 (J + 1), (1 / 2 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ ≤ 2 * L * n / T * 1 := by
          gcongr
          calc _ ≤ (1 / 2 : ℝ) ^ 1 / (1 - 1 / 2) :=
                geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
            _ = 1 := by norm_num
      _ = _ := mul_one _
  · intro v
    by_cases hv : 2 * T < |bsum y v - a|
    · have hX : 0 < |bsum y v - a| / 2 := by linarith
      calc wProb (fun i => Int.fract (y i))
            {u | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ T ∧ 2 * T < |bsum y v - a|}
          ≤ wProb (fun i => Int.fract (y i))
            {u | |bsum y v - a| / 2 ≤ |bsum (fun i => y i - (roundAt y u i : ℝ)) v|} := by
            apply wProb_mono (isCoinVec_fract y)
            intro u hu
            have e := bsum_sub_bsum y (fun i => (roundAt y u i : ℝ)) v
            have h3 := abs_sub_abs_le_abs_sub (bsum y v - a)
              (bsum (fun i => (roundAt y u i : ℝ)) v - a)
            have h4 : |bsum y v - a - (bsum (fun i => (roundAt y u i : ℝ)) v - a)| =
                |bsum (fun i => y i - (roundAt y u i : ℝ)) v| := by
              rw [← e]
              congr 1
              ring
            change |bsum y v - a| / 2 ≤ _
            have := hu.1
            linarith
        _ ≤ n / (4 * (|bsum y v - a| / 2) ^ 2) := wProb_err_ge_le y v hX
        _ = n / (bsum y v - a) ^ 2 := by
            rw [div_pow, sq_abs]
            congr 1
            ring
        _ ≤ ∑ j ∈ Finset.Ico 1 (J + 1),
              if |bsum y v - a| ≤ 2 ^ (j + 1) * T then (n : ℝ) / (2 ^ j * T) ^ 2 else 0 :=
            layer_cake hT0 hv (hXR v) (Nat.cast_nonneg n)
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hS, Set.indicator_apply, Set.mem_ofPred_eq]
    · rw [wProb_eq_zero_of_forall _ (fun u hu => hv hu.2)]
      exact Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => by positivity) _

/-- The expected mass of Boolean points where the original sum is within `√n` of `b` while
the rounded sum is farther than `4√n` from `b`. -/
private theorem wExp_near_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (y : Fin n → ℝ) (b : ℝ)
    (hn : 0 < n) :
    wExp (fun i => Int.fract (y i)) (fun u => bernProb p
      {v | |bsum y v - b| ≤ Real.sqrt n ∧
        4 * Real.sqrt n < |bsum (fun i => (roundAt y u i : ℝ)) v - b|}) ≤
      1 / 36 * bernProb p {v | |bsum y v - b| ≤ Real.sqrt n} := by
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs2 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  refine (wExp_wProb_le (isCoinVec_const hp0 hp1) _
    (fun v => {v | |bsum y v - b| ≤ Real.sqrt n}.indicator (fun _ => (1 / 36 : ℝ)) v)
    ?_).trans_eq (sum_wWeight_mul_indicator _ _ _)
  intro v
  by_cases hv : |bsum y v - b| ≤ Real.sqrt n
  · rw [Set.indicator_of_mem (show v ∈ {v | |bsum y v - b| ≤ Real.sqrt n} from hv)]
    calc _ ≤ wProb (fun i => Int.fract (y i))
          {u | 3 * Real.sqrt n ≤ |bsum (fun i => y i - (roundAt y u i : ℝ)) v|} := by
          apply wProb_mono (isCoinVec_fract y)
          intro u hu
          have e := bsum_sub_bsum y (fun i => (roundAt y u i : ℝ)) v
          have h3 := abs_sub_abs_le_abs_sub (bsum (fun i => (roundAt y u i : ℝ)) v - b)
            (bsum y v - b)
          have h4 : |bsum (fun i => (roundAt y u i : ℝ)) v - b - (bsum y v - b)| =
              |bsum (fun i => y i - (roundAt y u i : ℝ)) v| := by
            rw [abs_sub_comm, ← e]
            congr 1
            ring
          change 3 * Real.sqrt n ≤ _
          have := hu.2
          linarith
      _ ≤ n / (4 * (3 * Real.sqrt n) ^ 2) := wProb_err_ge_le y v (by positivity)
      _ = 1 / 36 := by
          rw [mul_pow, hs2]
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp
          ring
  · rw [Set.indicator_of_notMem (show v ∉ {v | |bsum y v - b| ≤ Real.sqrt n} from hv),
      wProb_eq_zero_of_forall _ (fun u hu => hv hu.1)]

end Rounding

/-- **Lemma 5.2 of the paper** (randomized rounding). There are universal constants `C, c > 0`
such that the following holds for `0 < p ≤ 1/2`, `y ∈ ℝⁿ`, `L > 0` and `a ∈ ℝ`. If the
Bernoulli(`p`) sum of `y` satisfies `P(|∑ bᵢ yᵢ - a| ≤ t) ≤ L t` for all `t ≥ √n`, then there is
an integer vector `y'` with `‖y - y'‖∞ ≤ 1` whose Bernoulli sum satisfies the same bound with
`C L` in place of `L`, whose Lévy concentration at scale `√n` is at least `c` times that of `y`,
and whose coordinate sum is within `C √n` of that of `y`. -/
theorem exists_int_rounding :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (n : ℕ) (p : ℝ), 0 < p → p ≤ 1 / 2 →
      ∀ (y : Fin n → ℝ) (L a : ℝ), 0 < L →
        (∀ t, Real.sqrt n ≤ t → smallBall p y a t ≤ L * t) →
        ∃ y' : Fin n → ℤ, (∀ i, |y i - y' i| ≤ 1) ∧
          (∀ t, Real.sqrt n ≤ t → smallBall p (fun i => (y' i : ℝ)) a t ≤ C * L * t) ∧
          c * levyConc p y (Real.sqrt n) ≤
            levyConc p (fun i => (y' i : ℝ)) (Real.sqrt n) ∧
          |∑ i, y i - ∑ i, (y' i : ℝ)| ≤ C * Real.sqrt n := by
  refine ⟨36, 1 / 8, by norm_num, by norm_num, ?_⟩
  intro n p hp hp2 y L a hL hy
  have hp0 : 0 ≤ p := hp.le
  have hp1 : p ≤ 1 := by linarith
  have hμ : IsCoinVec (fun _ : Fin n => p) := isCoinVec_const hp0 hp1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- With no coordinates every vector is the empty vector.
    have e : (fun i : Fin 0 => (((fun _ => (0 : ℤ)) i : ℤ) : ℝ)) = y := Subsingleton.elim _ _
    refine ⟨fun _ => 0, fun i => i.elim0, fun t ht => ?_, ?_, by simp⟩
    · rw [e]
      have h0 : 0 ≤ t := (Real.sqrt_nonneg _).trans ht
      nlinarith [hy t ht]
    · rw [e]
      exact mul_le_of_le_one_left (levyConc_nonneg hp0 hp1 _ _) (by norm_num)
  set s := Real.sqrt n with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs2 : s ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hq := isCoinVec_fract y
  set ν : Fin n → ℝ := fun i => Int.fract (y i) with hν
  obtain ⟨b, hb⟩ := exists_smallBall_eq_levyConc p y s
  set Q := levyConc p y s with hQ
  have hQ0 : 0 < Q :=
    lt_of_lt_of_le (pow_pos (by linarith) _) (one_sub_pow_le_levyConc hp0 hp1 y hs.le)
  set R := |a| + ∑ i, |y i| with hR
  set K := ⌊R / s⌋₊ + 1 with hK
  -- The three bad events for the rounding `u`.
  set E1 : Set (Fin n → Bool) := ⋃ k ∈ Finset.range K, {u | 16 * L * (2 ^ k * s) ≤ bernProb p
      {v | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ 2 ^ k * s ∧
        2 * (2 ^ k * s) < |bsum y v - a|}} with hE1
  set E2 : Set (Fin n → Bool) := {u | Q / 2 ≤ bernProb p
      {v | |bsum y v - b| ≤ s ∧ 4 * s < |bsum (fun i => (roundAt y u i : ℝ)) v - b|}} with hE2
  set E3 : Set (Fin n → Bool) :=
    {u | 2 * s ≤ |bsum (fun i => y i - (roundAt y u i : ℝ)) (fun _ => true)|} with hE3
  have hP1 : wProb ν E1 ≤ 1 / 4 := by
    refine (wProb_biUnion_le hq _ _).trans ?_
    calc ∑ k ∈ Finset.range K, wProb ν {u | 16 * L * (2 ^ k * s) ≤ bernProb p
          {v | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ 2 ^ k * s ∧
            2 * (2 ^ k * s) < |bsum y v - a|}}
        ≤ ∑ k ∈ Finset.range K, 1 / 8 * (1 / 2 : ℝ) ^ k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hA : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
          have hT0 : 0 < 2 ^ k * s := by positivity
          have hT : s ≤ 2 ^ k * s := le_mul_of_one_le_left hs.le hA
          refine (wProb_le_wExp_div hq (fun u => wProb_nonneg hμ _) (by positivity)).trans ?_
          calc _ ≤ (2 * L * n / (2 ^ k * s)) / (16 * L * (2 ^ k * s)) := by
                gcongr
                exact wExp_far_le hp0 hp1 y hL hy hT hT0
            _ = 1 / (8 * ((2 : ℝ) ^ k) ^ 2) := by
                rw [← hs2]
                field_simp
                ring
            _ ≤ 1 / 8 * (1 / 2 : ℝ) ^ k := by
                rw [one_div_pow, div_le_iff₀ (by positivity)]
                have : 1 / 8 * (1 / (2 : ℝ) ^ k) * (8 * ((2 : ℝ) ^ k) ^ 2) = 2 ^ k := by
                  field_simp
                linarith
      _ = 1 / 8 * ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ 1 / 8 * 2 := by
          gcongr
          calc _ ≤ (1 / 2 : ℝ) ^ 0 / (1 - 1 / 2) := by
                rw [Finset.range_eq_Ico]
                exact geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)
            _ = 2 := by norm_num
      _ = 1 / 4 := by norm_num
  have hP2 : wProb ν E2 ≤ 1 / 18 := by
    refine (wProb_le_wExp_div hq (fun u => wProb_nonneg hμ _) (by positivity)).trans ?_
    calc _ ≤ (1 / 36 * Q) / (Q / 2) := by
          gcongr
          have := wExp_near_le hp0 hp1 y b hn
          rwa [show bernProb p {v | |bsum y v - b| ≤ s} = Q from hb] at this
      _ = 1 / 18 := by
          field_simp
          ring
  have hP3 : wProb ν E3 ≤ 1 / 16 := by
    refine (wProb_err_ge_le y _ (by positivity)).trans (le_of_eq ?_)
    rw [mul_pow, hs2]
    have : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  -- The bad events have total probability less than `1`, so a good rounding exists.
  have hsum : wProb ν (E1 ∪ E2 ∪ E3) < 1 := by
    have h12 := wProb_union_le hq (E1 ∪ E2) E3
    have h1 := wProb_union_le hq E1 E2
    linarith
  obtain ⟨u, hu⟩ : ∃ u, u ∉ E1 ∪ E2 ∪ E3 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    rw [Set.eq_univ_of_forall hcon, wProb_univ] at hsum
    exact lt_irrefl _ hsum
  simp only [Set.mem_union, not_or] at hu
  obtain ⟨⟨hu1, hu2⟩, hu3⟩ := hu
  refine ⟨roundAt y u, fun i => ?_, fun t ht => ?_, ?_, ?_⟩
  · rw [sub_roundAt, abs_le]
    have := Int.fract_nonneg (y i)
    have := Int.fract_lt_one (y i)
    constructor <;> split_ifs <;> linarith
  · unfold smallBall
    by_cases htR : R ≤ t
    · have hall : bernProb p {v : Fin n → Bool | |bsum y v - a| ≤ t} = 1 := by
        have hu : ∀ v : Fin n → Bool, v ∈ {v : Fin n → Bool | |bsum y v - a| ≤ t} := fun v => by
          have h1 := abs_sub (bsum y v) a
          have h2 := abs_bsum_le y v
          change |bsum y v - a| ≤ t
          linarith [hR]
        rw [Set.eq_univ_of_forall hu]
        exact wProb_univ _
      have h1 := hy t ht
      have h2 : bernProb p {v | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ t} ≤ 1 :=
        wProb_le_one hμ _
      unfold smallBall at h1
      nlinarith [mul_pos hL (hs.trans_le ht)]
    rw [not_le] at htR
    set m := ⌊t / s⌋₊ with hm
    have hm1 : 1 ≤ m := Nat.le_floor (by rw [Nat.cast_one, le_div_iff₀ hs]; linarith)
    set k := Nat.log 2 m with hk
    have hpow : 2 ^ k ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hlt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have hmK : m ≤ ⌊R / s⌋₊ := Nat.floor_le_floor (div_le_div_of_nonneg_right htR.le hs.le)
    have hkK : k + 1 ∈ Finset.range K := by
      have := Nat.lt_two_pow_self (n := k)
      rw [Finset.mem_range]
      omega
    have htT : t ≤ 2 ^ (k + 1) * s := by
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hlt
      have h2 : t / s < m + 1 := Nat.lt_floor_add_one _
      push_cast at h1
      rw [div_lt_iff₀ hs] at h2
      nlinarith
    have hT2t : 2 ^ (k + 1) * s ≤ 2 * t := by
      have h1 : ((2 ^ k : ℕ) : ℝ) ≤ m := by exact_mod_cast hpow
      have h2 : (m : ℝ) ≤ t / s := Nat.floor_le (div_nonneg (hs.le.trans ht) hs.le)
      push_cast at h1
      rw [le_div_iff₀ hs] at h2
      rw [pow_succ]
      nlinarith
    have hgood : bernProb p {v | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ 2 ^ (k + 1) * s ∧
        2 * (2 ^ (k + 1) * s) < |bsum y v - a|} < 16 * L * (2 ^ (k + 1) * s) := by
      by_contra hc
      exact hu1 (Set.mem_iUnion₂.2 ⟨k + 1, hkK, not_lt.1 hc⟩)
    have hincl : {v : Fin n → Bool | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ t} ⊆
        {v | |bsum y v - a| ≤ 2 * (2 ^ (k + 1) * s)} ∪
          {v | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ 2 ^ (k + 1) * s ∧
            2 * (2 ^ (k + 1) * s) < |bsum y v - a|} := by
      intro v hv
      by_cases h : |bsum y v - a| ≤ 2 * (2 ^ (k + 1) * s)
      · exact Or.inl h
      · exact Or.inr ⟨le_trans hv htT, lt_of_not_ge h⟩
    have hyT := hy (2 * (2 ^ (k + 1) * s)) (by linarith)
    unfold smallBall at hyT
    calc bernProb p {v | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ t}
        ≤ bernProb p {v | |bsum y v - a| ≤ 2 * (2 ^ (k + 1) * s)} +
          bernProb p {v | |bsum (fun i => (roundAt y u i : ℝ)) v - a| ≤ 2 ^ (k + 1) * s ∧
            2 * (2 ^ (k + 1) * s) < |bsum y v - a|} :=
          (wProb_mono hμ hincl).trans (wProb_union_le hμ _ _)
      _ ≤ L * (2 * (2 ^ (k + 1) * s)) + 16 * L * (2 ^ (k + 1) * s) :=
          add_le_add hyT hgood.le
      _ ≤ 36 * L * t := by nlinarith
  · have hincl : {v : Fin n → Bool | |bsum y v - b| ≤ s} ⊆
        {v | |bsum (fun i => (roundAt y u i : ℝ)) v - b| ≤ 2 * (2 * s)} ∪
          {v | |bsum y v - b| ≤ s ∧ 4 * s < |bsum (fun i => (roundAt y u i : ℝ)) v - b|} := by
      intro v hv
      by_cases h : |bsum (fun i => (roundAt y u i : ℝ)) v - b| ≤ 2 * (2 * s)
      · exact Or.inl h
      · exact Or.inr ⟨hv, by linarith [lt_of_not_ge h]⟩
    have hgood : bernProb p {v | |bsum y v - b| ≤ s ∧
        4 * s < |bsum (fun i => (roundAt y u i : ℝ)) v - b|} < Q / 2 := not_le.1 hu2
    have h1 : Q ≤ smallBall p (fun i => (roundAt y u i : ℝ)) b (2 * (2 * s)) + bernProb p
        {v | |bsum y v - b| ≤ s ∧ 4 * s < |bsum (fun i => (roundAt y u i : ℝ)) v - b|} := by
      rw [← hb]
      exact (wProb_mono hμ hincl).trans (wProb_union_le hμ _ _)
    have h2 := smallBall_two_mul_le hp0 hp1 (fun i => (roundAt y u i : ℝ)) b (2 * s)
    have h3 : levyConc p (fun i => (roundAt y u i : ℝ)) (2 * s) ≤
        2 * levyConc p (fun i => (roundAt y u i : ℝ)) s :=
      levyConc_le_of_forall fun c => smallBall_two_mul_le hp0 hp1 _ c s
    linarith
  · have e : bsum (fun i => y i - (roundAt y u i : ℝ)) (fun _ => true) =
        ∑ i, y i - ∑ i, (roundAt y u i : ℝ) := by
      simp [bsum, Finset.sum_sub_distrib]
    have : |bsum (fun i => y i - (roundAt y u i : ℝ)) (fun _ => true)| < 2 * s := not_le.1 hu3
    rw [e] at this
    linarith

end MathlibExt.Probability.RandomBernoulliMatrices
