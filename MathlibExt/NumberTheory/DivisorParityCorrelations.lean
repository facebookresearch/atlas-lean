/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import MathlibExt.Probability.NumberTheory.RandomMultiplicativeFunction
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Basic.Denumerable
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Divisor parity with vanishing correlations at all orders

Assign independent uniform signs to the primes. A shifted product of divisor parities is a
character of the signs at a finite set of primes, so its second moment counts equal character
supports. For each fixed tuple of distinct shifts, this count is small: the squarefree part
of one shifted integer must divide an integer determined by the other tuple. A summable
second-moment bound along sixteenth powers and interpolation give cancellation almost surely.

## References

* O. Klurman, A. P. Mangerel and J. Teräväinen, [*On Elliott's conjecture and applications*](https://arxiv.org/abs/2304.05344),
  §2.1, Theorem 2.1, preprint p. 5 (a stronger result for prescribed sparse sets of primes).
* UnsolvedMath Contributors, record UM-20000676, ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

open Finset MeasureTheory ProbabilityTheory Filter
open scoped symmDiff Topology BigOperators ENNReal
namespace MathlibExt.NumberTheory.DivisorParityCorrelationsAIMAnalyticNumberTheoryProblem40Wanted
@[expose] public noncomputable section

/-- `π_A(n) = (-1)^{#{a ∈ A : a ∣ n}}` (the count is finite for `n ≥ 1` when `A ⊆ {2, 3, …}`). -/
noncomputable def divisorParity (A : Set ℕ) (n : ℕ) : ℤ :=
  (-1) ^ Set.ncard {a | a ∈ A ∧ a ∣ n}

/-- The second question of AimPL Problem 7.2 (Sarnak's conjecture): there is a set `A` of pairwise
coprime integers `a ≥ 2` such that for every `k ≥ 1` and all distinct shifts `h₁, …, h_k ≥ 0`,
`∑_{n ≤ X} π_A(n + h₁) ⋯ π_A(n + h_k) = o(X)`. -/
def existsCoprimeSetWithVanishingCorrelations : Prop :=
  ∃ A : Set ℕ, (∀ a ∈ A, 2 ≤ a) ∧ A.Pairwise Nat.Coprime ∧
    ∀ (k : ℕ) (h : Fin k → ℕ), 1 ≤ k → Function.Injective h →
      Filter.Tendsto
        (fun X : ℕ => ((∑ n ∈ Finset.Icc 1 X, ∏ i, divisorParity A (n + h i) : ℤ) : ℝ) / X)
        Filter.atTop (nhds 0)


private def supp : List ℕ → ℕ → Finset ℕ
  | [], _ => ∅
  | b :: l, n => (n + b).primeFactors ∆ supp l n

private lemma mem_supp {l : List ℕ} {n p : ℕ} (h : p ∈ supp l n) : ∃ b ∈ l, p ∣ n + b := by
  induction l with
  | nil => simp [supp] at h
  | cons b l ih =>
    rcases mem_symmDiff.mp h with hp|hp
    · exact ⟨b,by simp,Nat.dvd_of_mem_primeFactors hp.1⟩
    · obtain ⟨a,ha,hd⟩ := ih hp.1; exact ⟨a,by simp [ha],hd⟩

-- Equal character supports force every prime in the first shift to divide a fixed integer.
private def modulus (H : ℕ) (l : List ℕ) (n : ℕ) := H.factorial * (l.map (n+·)).prod

private lemma small_support {l : List ℕ} {H b n m p : ℕ} (hb : b ∉ l) (hH : ∀ h ∈ b::l, h ≤ H)
    (hn : 0 < n) (_hm : 0 < m) (heq : supp (b::l) n = supp (b::l) m)
    (hp : p.Prime) (hd : p ∣ n + b) : p ∣ modulus H (b::l) m := by
  by_cases hsmall : p ≤ H
  · exact dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos hsmall) _
  have hnot : p ∉ supp l n := by
    intro h; obtain ⟨j,hj,hdiv⟩ := mem_supp h
    have hdif : b ≠ j := fun e ↦ hb (e ▸ hj)
    have h₁ := hH b (by simp); have h₂ := hH j (by simp [hj])
    rcases lt_or_gt_of_ne hdif with h|h
    · have ht := Nat.dvd_sub hdiv hd
      rw [Nat.add_sub_add_left] at ht
      have := Nat.le_of_dvd (by omega : 0 < j - b) ht; omega
    · have ht := Nat.dvd_sub hd hdiv
      rw [Nat.add_sub_add_left] at ht
      have := Nat.le_of_dvd (by omega : 0 < b - j) ht; omega
  have hsup : p ∈ supp (b::l) m := heq ▸
    (mem_symmDiff.mpr (Or.inl ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩,hnot⟩) : p ∈ supp (b::l) n)
  obtain ⟨j,hj,hdiv⟩ := mem_supp hsup
  exact dvd_mul_of_dvd_right (hdiv.trans (List.dvd_prod (List.mem_map_of_mem (f := (m+·)) hj))) _

private lemma modulus_pos {m : ℕ} (hm : 0 < m) (H : ℕ) (l : List ℕ) : 0 < modulus H l m :=
  Nat.mul_pos (Nat.factorial_pos _) (List.prod_pos fun a h ↦ by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp h; omega)

private lemma modulus_le {m X H : ℕ} (hm : m ≤ X) (l : List ℕ) (hH : ∀ a ∈ l, a ≤ H) :
    modulus H l m ≤ H.factorial * (X + H) ^ l.length := by
  apply Nat.mul_le_mul_left
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (Nat.add_le_add hm (hH _ (by simp))) (ih (fun a ha ↦ hH a (by simp [ha])))

-- The number of squarefree divisors grows more slowly than any fixed positive power.
private lemma subsets_bound (L : ℕ) (M : ℕ) (hM : M ≠ 0) :
    (2 ^ M.primeFactors.card) ^ L ≤ (2 ^ (2 ^ L)) ^ L * M := by
  let s := M.primeFactors.filter (· < 2 ^ L)
  let t := M.primeFactors.filter (fun p ↦ ¬ p < 2 ^ L)
  have hsc : s.card ≤ 2 ^ L := by
    simpa using card_le_card (show s ⊆ range (2 ^ L) from
      fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2)
  have ht : (2 ^ L) ^ t.card ≤ M := calc
    _ = ∏ _p ∈ t, 2 ^ L := by simp
    _ ≤ ∏ p ∈ t, p := prod_le_prod (fun p hp ↦ not_lt.mp (mem_filter.mp hp).2)
    _ ≤ M := Nat.le_of_dvd (Nat.pos_of_ne_zero hM)
      ((prod_dvd_prod_of_subset t _ id (filter_subset ..)).trans (Nat.prod_primeFactors_dvd _))
  have hcard := card_filter_add_card_filter_not (s := M.primeFactors) (· < 2 ^ L)
  change s.card + t.card = _ at hcard
  rw [← hcard,pow_add,mul_pow]
  apply Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide) hsc) _)
  rwa [← pow_mul, mul_comm t.card, pow_mul]

private lemma collision_bound (b H : ℕ) (l : List ℕ) (hb : b ∉ l) (hH : ∀ h ∈ b::l, h ≤ H) :
    ∃ C : ℕ, ∀ j : ℕ, 1 ≤ j → H ≤ j ^ 16 → ∀ m ∈ Ioc 0 (j ^ 16),
      ((Ioc 0 (j ^ 16)).filter (fun n ↦ supp (b::l) n = supp (b::l) m)).card ≤ C * j ^ 12 := by
  classical
  let k := (b::l).length
  let L := 4 * k
  let D := (2 ^ (2 ^ L)) ^ L * H.factorial * 2 ^ k
  have hk : 0 < k := Nat.succ_pos _
  have hL : 0 < L := Nat.mul_pos (by decide) hk
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨3 * D, fun j hj hjH m hm ↦ ?_⟩
  let M := modulus H (b::l) m
  have hM := modulus_pos (mem_Ioc.mp hm).1 H (b::l)
  have hm' : M ≤ H.factorial * (2 * j ^ 16) ^ k := (modulus_le (mem_Ioc.mp hm).2 _ hH).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hs : 2 ^ M.primeFactors.card ≤ D * j ^ 4 := by
    apply (Nat.pow_le_pow_iff_left hL.ne').mp
    refine (subsets_bound L M hM.ne').trans ((Nat.mul_le_mul_left _ hm').trans ?_)
    rw [mul_pow,mul_pow]; dsimp [D]
    have hpow : (j ^ 4) ^ L = (j ^ 16) ^ k := by rw [← pow_mul,← pow_mul]; congr 1; dsimp [L]; ring
    rw [hpow]; calc
      _ = D * (j ^ 16) ^ k := by dsimp [D]; ring
      _ ≤ D ^ L * (j ^ 16) ^ k := Nat.mul_le_mul_right _ (Nat.le_self_pow hL.ne' _)
  let U := ((Icc 1 (2 * j ^ 8)) ×ˢ M.primeFactors.powerset).image
    (fun z : ℕ × Finset ℕ ↦ z.1 ^ 2 * z.2.prod id - b)
  have hsub : ((Ioc 0 (j ^ 16)).filter (fun n ↦ supp (b::l) n = supp (b::l) m)) ⊆ U := by
    intro n hn; obtain ⟨hn,he⟩ := mem_filter.mp hn
    have hnp := (mem_Ioc.mp hn).1; have hnX := (mem_Ioc.mp hn).2
    obtain ⟨v,w,hv,hw,hrep,hsq⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < n + b by omega)
    apply mem_image.mpr
    refine ⟨(w,v.primeFactors),mem_product.mpr ⟨mem_Icc.mpr ⟨hw,?_⟩,mem_powerset.mpr ?_⟩,?_⟩
    · have hnb : n + b ≤ 2 * j ^ 16 := by have := hH b (by simp); omega
      have hw₂ : w ^ 2 ≤ n + b := hrep ▸ Nat.le_mul_of_pos_right _ hv
      have he₁ : (2 * j ^ 8) ^ 2 = 4 * j ^ 16 := by ring
      change w ≤ 2 * j ^ 8
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      rw [he₁]; omega
    · intro p hp
      have hpv := Nat.dvd_of_mem_primeFactors hp
      have hpn : p ∣ n + b := hrep ▸ dvd_mul_of_dvd_right hpv _
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        small_support hb hH hnp (mem_Ioc.mp hm).1 he (Nat.prime_of_mem_primeFactors hp) hpn,hM.ne'⟩
    · simp only [id_eq,Nat.prod_primeFactors_of_squarefree hsq,hrep]; omega
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel,card_powerset]
  exact (Nat.mul_le_mul_left _ hs).trans (by
    nlinarith only [Nat.zero_le (D * j ^ 12),
      show (2 * j ^ 8) * (D * j ^ 4) = 2 * D * j ^ 12 by ring])

private instance : MeasurableSingletonClass ℤˣ where
  measurableSet_singleton x := by
    have hc : Measurable (fun u : ℤˣ ↦ (u : ℤ)) := measurable_iff_comap_le.2 le_rfl
    have he : ({x} : Set ℤˣ) = (fun u : ℤˣ ↦ (u : ℤ)) ⁻¹' {(x : ℤ)} := by
      ext u; simp [Units.ext_iff]
    rw [he]; exact hc (measurableSet_singleton _)

private abbrev Ω := ℕ → ℤˣ
open MetaMathlibExt.RandomMultiplicativeFunction
private abbrev μ : Measure Ω := Measure.infinitePi (fun _ : ℕ ↦ rademacherMeasure)
private def val (x : ℤˣ) : ℝ := (x : ℤ)
private def χ (s : Finset ℕ) (w : Ω) : ℝ := ∏ p ∈ s, val (w p)
private lemma abs_val (x : ℤˣ) : |val x| = 1 := by
  rcases Int.units_eq_one_or x with rfl|rfl <;> norm_num [val]
private lemma abs_chi (s : Finset ℕ) (w : Ω) : |χ s w|=1 := by simp [χ,abs_prod,abs_val]
private lemma val_meas : Measurable val := measurable_of_countable val
private lemma chi_meas (s : Finset ℕ) : Measurable (χ s) :=
  Finset.measurable_prod _ (fun p _ ↦ val_meas.comp (measurable_pi_apply p))
private lemma chi_int (s : Finset ℕ) : Integrable (χ s) μ :=
  (integrable_const (1 : ℝ)).mono' (chi_meas s).aestronglyMeasurable
    (.of_forall fun w ↦ (abs_chi s w).le)
private lemma mean_val : ∫ x, val x ∂rademacherMeasure = 0 := by
  have hint : Integrable val rademacherMeasure :=
    (integrable_const (1 : ℝ)).mono' val_meas.aestronglyMeasurable
      (.of_forall fun w ↦ (abs_val w).le)
  rw [integral_fintype hint]
  have h : (univ : Finset ℤˣ) = {1,-1} := by
    ext u; rcases Int.units_eq_one_or u with rfl|rfl <;> simp
  rw [h]; simp [Measure.real,rademacherMeasure_singleton,val]
private lemma mean_chi (s : Finset ℕ) : ∫ w, χ s w ∂μ = if s=∅ then 1 else 0 := by
  classical
  by_cases h : s=∅
  · simp [h,χ]
  · have : Nonempty ↥s := (nonempty_iff_ne_empty.mpr h).to_subtype
    let F (y : s → ℤˣ) := ∏ i, val (y i)
    have hm : Measurable F :=
      Finset.measurable_prod _ (fun p _ ↦ val_meas.comp (measurable_pi_apply p))
    have e (w : Ω) : χ s w = F (s.restrict w) := (prod_attach s (fun i ↦ val (w i))).symm
    simp_rw [e]
    rw [integral_restrict_infinitePi _ hm.aestronglyMeasurable,ite_eq_right h]
    unfold F; rw [integral_fintype_prod_eq_prod]; simp [mean_val,h]

private lemma chi_mul (s t : Finset ℕ) (w : Ω) : χ s w * χ t w = χ (s ∆ t) w := by
  classical
  let a := s∩t
  have hs : s\t = s\a := by ext; simp [a]
  have ht : t\s = t\a := by ext; simp [a]
  have hsq : χ a w * χ a w = 1 := by
    have hh := abs_chi a w
    rcases eq_or_eq_neg_of_abs_eq (show |χ a w| = |(1 : ℝ)| by simpa using hh) with he|he
      <;> rw [he] <;> norm_num
  change _ = ∏ p ∈ s ∆ t, val (w p)
  rw [symmDiff_def,prod_union (by
    exact disjoint_left.mpr fun i hi hj ↦ (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1),hs,ht]
  unfold χ
  rw [← prod_sdiff (show a ⊆ s from inter_subset_left),
    ← prod_sdiff (show a ⊆ t from inter_subset_right)]
  change _ = χ (s\a) w * χ (t\a) w
  change χ (s\a) w * χ a w * (χ (t\a) w * χ a w) = _
  linear_combination χ (s\a) w * χ (t\a) w * hsq

private def sumC (l : List ℕ) (N : ℕ) (w : Ω) := ∑ n ∈ Ioc 0 N, χ (supp l n) w
private def avgC (l : List ℕ) (N : ℕ) (w : Ω) := sumC l N w / N
private lemma avg_meas (l : List ℕ) (N : ℕ) : Measurable (avgC l N) :=
  (Finset.measurable_sum _ (fun n _ ↦ chi_meas (supp l n))).div_const _
private lemma sum_abs (l : List ℕ) (N : ℕ) (w : Ω) : |sumC l N w| ≤ N := by
  simpa [sumC,abs_chi] using (Finset.abs_sum_le_sum_abs (fun n ↦ χ (supp l n) w) (Ioc 0 N))
private lemma avg_abs (l : List ℕ) (N : ℕ) (w : Ω) : |avgC l N w| ≤ 1 := by
  rcases N.eq_zero_or_pos with rfl|h
  · simp [avgC]
  · simpa only [avgC,abs_div,abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N),
      div_le_one (by exact_mod_cast h : (0 : ℝ)<N)] using sum_abs l N w
private lemma avg_sq_int (l : List ℕ) (N : ℕ) : Integrable (fun w ↦ (avgC l N w) ^ 2) μ :=
  (integrable_const (1 : ℝ)).mono' ((avg_meas l N).pow_const 2).aestronglyMeasurable
    (.of_forall fun w ↦ by
    rw [Real.norm_eq_abs,abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (avg_abs l N w) 2)
private lemma moment_id (l : List ℕ) (N : ℕ) :
    ∫ w, (sumC l N w) ^ 2 ∂μ =
      ∑ m ∈ Ioc 0 N, (((Ioc 0 N).filter (fun n ↦ supp l n = supp l m)).card : ℝ) := by
  classical
  have he (w : Ω) : (sumC l N w) ^ 2 = ∑ m ∈ Ioc 0 N, ∑ n ∈ Ioc 0 N, χ (supp l n ∆ supp l m) w := by
    simp only [sumC,pow_two,sum_mul,mul_sum,← chi_mul]
  simp_rw [he]
  rw [integral_finsetSum _ (fun m _ ↦ integrable_finsetSum _ fun n _ ↦ chi_int _)]
  apply sum_congr rfl; intro m _
  rw [integral_finsetSum _ (fun n _ ↦ chi_int _)]
  simp [mean_chi]

private lemma sample_ae (b : ℕ) (l : List ℕ) (hb : b ∉ l) :
    ∀ᵐ w ∂μ, Tendsto (fun j : ℕ ↦ (avgC (b::l) (j ^ 16) w) ^ 2) atTop (𝓝 0) := by
  let H := (b::l).sum
  have hH : ∀ i ∈ b::l, i ≤ H := List.single_le_sum (fun _ _ ↦ Nat.zero_le _)
  obtain ⟨C,hC⟩ := collision_bound b H l hb hH
  let f (j : ℕ) (w : Ω) := (avgC (b::l) (j ^ 16) w) ^ 2
  have hmeas (j) : Measurable (f j) := (avg_meas ..).pow_const 2
  have hint (j) : Integrable (f j) μ := avg_sq_int ..
  have hpos (j w) : 0 ≤ f j w := sq_nonneg _
  have hi (j) : 0 ≤ ∫ w, f j w ∂μ := integral_nonneg (hpos _)
  have hs : Summable (fun j ↦ ∫ w, f j w ∂μ) := by
    have hconv := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)).mul_left (C : ℝ)
    apply hconv.of_norm_bounded_eventually_nat
    filter_upwards [eventually_ge_atTop (max H 1)] with j hj
    have hj₁ : 0 < j := by omega
    have hjH : H ≤ j ^ 16 := (show H ≤ j by omega).trans (Nat.le_self_pow (by decide) _)
    have hbound := sum_le_sum (s := Ioc 0 (j ^ 16))
      (fun m hm ↦ Nat.cast_le (α := ℝ) |>.mpr (hC j hj₁ hjH m hm))
    simp only [Finset.sum_const, Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_mul] at hbound
    rw [Real.norm_eq_abs,abs_of_nonneg (hi j)]
    simp only [f,avgC,div_pow,integral_div,moment_id,Nat.cast_pow]
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ _ := hbound
      _ = _ := by field_simp
  have hlt : (∫⁻ w, ∑' j, ENNReal.ofReal (f j w) ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun j ↦ (hmeas j).ennreal_ofReal.aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hint _) (.of_forall (hpos _))]
    rw [← ENNReal.ofReal_tsum_of_nonneg hi hs]; exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum fun j ↦ (hmeas j).ennreal_ofReal) hlt] with w hw
  have h := (ENNReal.summable_toReal hw.ne).tendsto_atTop_zero
  simpa only [ENNReal.toReal_ofReal (hpos _ _)] using h

private lemma tail_bound (l : List ℕ) (w : Ω) {a b : ℕ} (hab : a ≤ b) :
    |∑ n ∈ Ioc a b, χ (supp l n) w| ≤ (b : ℝ) - a := calc
  _ ≤ ∑ n ∈ Ioc a b, |χ (supp l n) w| := Finset.abs_sum_le_sum_abs ..
  _ = _ := by simp [abs_chi,Nat.cast_sub hab]

-- Extend cancellation from the sixteenth powers to all cutoffs.
private lemma interpolate (l : List ℕ) (w : Ω)
    (hs : Tendsto (fun j : ℕ ↦ (avgC l (j ^ 16) w) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun N ↦ avgC l N w) atTop (𝓝 0) := by
  let J := Nat.nthRoot 16
  have hJ : Tendsto J atTop atTop := tendsto_atTop.mpr (fun b ↦ by
    filter_upwards [eventually_ge_atTop (b ^ 16)] with N hn
    exact (Nat.le_nthRoot_iff (by decide : 16≠0)).mpr hn)
  have habs : Tendsto (fun j : ℕ ↦ |avgC l (j ^ 16) w|) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using (Real.continuous_sqrt.tendsto 0).comp hs
  have herr : Tendsto (fun j : ℕ ↦ (1 + (1 : ℝ) / j) ^ 16 - 1) atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).pow 16).sub_const 1
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) _ (by simpa using (habs.add herr).comp hJ)
  filter_upwards [hJ.eventually_ge_atTop 1] with N h₁
  let j := J N
  have hle : j ^ 16 ≤ N := Nat.pow_nthRoot_le (.inl (by decide))
  have hlt : N < (j + 1) ^ 16 := Nat.lt_pow_nthRoot_add_one (by decide) _
  have hj : 0 < (j : ℝ) := by exact_mod_cast h₁
  have hp : (0 : ℝ) < (j ^ 16 : ℕ) := by exact_mod_cast pow_pos (show 0 < j from h₁) 16
  have hle' : ((j ^ 16 : ℕ) : ℝ) ≤ N := by exact_mod_cast hle
  have hn : (0 : ℝ)<N := hp.trans_le hle'
  have tail := tail_bound l w hle
  have hh := sum_Ioc_consecutive (fun n ↦ χ (supp l n) w) (Nat.zero_le (j ^ 16)) hle
  have hab : |sumC l N w| ≤ |sumC l (j ^ 16) w| + ((N : ℝ) - (j ^ 16 : ℕ)) := by
    change sumC l (j ^ 16) w + _ = sumC l N w at hh
    rw [← hh]; exact (abs_add_le ..).trans (add_le_add le_rfl tail)
  change ‖avgC l N w‖ ≤ |avgC l (j ^ 16) w| + ((1 + (j : ℝ)⁻¹) ^ 16 - 1)
  rw [← one_div]
  simp only [avgC,Real.norm_eq_abs,abs_div,abs_of_pos hn,abs_of_pos hp]
  calc
    _ ≤ |sumC l (j ^ 16) w|/N + ((N : ℝ) - (j ^ 16 : ℕ)) / N := by rw [← add_div]; gcongr
    _ ≤ |sumC l (j ^ 16) w|/(j ^ 16 : ℕ) + ((N : ℝ) - (j ^ 16 : ℕ)) / (j ^ 16 : ℕ) := by gcongr
    _ ≤ _ := by
      apply add_le_add le_rfl
      have hi : (N : ℝ) ≤ ((j : ℝ) + 1) ^ 16 := by exact_mod_cast hlt.le
      rw [show 1 + 1 / (j : ℝ) = (j + 1) / (j : ℝ) by field_simp,div_pow]
      push_cast
      field_simp; linarith

private def primesOf (w : Ω) : Set ℕ := {p | p.Prime ∧ w p = -1}

private lemma parity_chi (w : Ω) {n : ℕ} (hn : 0 < n) :
    (divisorParity (primesOf w) n : ℝ) = χ n.primeFactors w := by
  classical
  have hset : {a | a ∈ primesOf w ∧ a ∣ n} =
      (↑(n.primeFactors.filter (fun p ↦ w p = -1)) : Set ℕ) := by
    ext p; simp [primesOf,Nat.mem_primeFactors,hn.ne',and_assoc,and_comm]
  have hv (p : ℕ) : val (w p) = if w p = -1 then -1 else 1 := by
    rcases Int.units_eq_one_or (w p) with h|h <;> simp [h,val]
  rw [divisorParity,hset,Set.ncard_coe_finset]; push_cast
  simp only [χ,hv,prod_ite,prod_const,one_pow,mul_one]

private lemma prod_eq_chi (w : Ω) {n : ℕ} (hn : 0 < n) (l : List ℕ) :
    (l.map (fun j ↦ (divisorParity (primesOf w) (n + j) : ℝ))).prod = χ (supp l n) w := by
  induction l with
  | nil => simp [supp,χ]
  | cons a l ih => rw [List.map_cons,List.prod_cons,parity_chi _ (by omega),ih,chi_mul]; rfl

/--
There is a set $A$ of pairwise coprime integers $a \ge 2$ such that for every $k \ge 1$ and all
distinct natural numbers $h_1, \dots, h_k$,
$\frac1X \sum_{n=1}^{X} \pi_A(n + h_1) \cdots \pi_A(n + h_k) \to 0$ as $X \to \infty$, where
$\pi_A(n) = (-1)^{\#\{a \in A : a \mid n\}}$.

This answers the second question of [AimPL Problem 7.2](exists-coprime-set-with-vanishing-correl.md)
in the affirmative. Klurman, Mangerel and Teräväinen (2026) prove the stronger statement that, for
every set $P$ of primes of relative density $0$ with $\sum_{p \in P} 1/p = \infty$ and all distinct
$h_1, \dots, h_k$,
$\frac1x \sum_{n \le x} (-1)^{\omega_P(n + h_1)} \cdots (-1)^{\omega_P(n + h_k)} \to 0$,
where $\omega_P(n)$ is the number of primes of $P$ dividing $n$ (arXiv:2304.05344v2, Theorem 2.1,
p. 5); they note that this settles the problem in a strong form (§2.1).

Source: AimPL: Sarnak's conjecture, Problem 7.2, http://aimpl.org/sarnakconjecture/7/
(remark: settled by the preprint arXiv:2304.05344 for suitable sets of primes); resolution: O.
Klurman, A. P. Mangerel and J. Teräväinen, On Elliott's conjecture and applications, Proc. London
Math. Soc. 133 (2026), arXiv:2304.05344, Theorem 2.1: for f(n) = (-1)^{ω_P(n)}, P a set of primes of
relative density 0 in the primes with Σ_{p∈P} 1/p = ∞, and a_i h_j ≠ a_j h_i for i ≠ j, (1/x)
Σ_{n≤x} f(a_1 n + h_1) ⋯ f(a_k n + h_k) → 0; Section 2.1 presents it as settling de la Rue's AIM
Problem 7.2, and the AimPL remark cites the preprint, https://doi.org/10.1112/plms.70205.
-/
public theorem existsCoprimeSetWithVanishingCorrelations_holds :
    existsCoprimeSetWithVanishingCorrelations := by
  classical
  have ha : ∀ᵐ w ∂μ, ∀ b : ℕ, ∀ l : List ℕ, b ∉ l →
      Tendsto (fun N ↦ avgC (b::l) N w) atTop (𝓝 0) := by
    apply ae_all_iff.mpr; intro b; apply ae_all_iff.mpr; intro l
    by_cases hb : b ∈ l
    · exact .of_forall fun _ h ↦ (h hb).elim
    · filter_upwards [sample_ae b l hb] with w hw; exact fun _ ↦ interpolate _ _ hw
  obtain ⟨w,hw⟩ := ha.exists
  refine ⟨primesOf w,fun p hp ↦ hp.1.two_le,
    fun p hp q hq he ↦ (Nat.coprime_primes hp.1 hq.1).mpr he, ?_⟩
  intro k h hk hh
  let l := List.ofFn h
  have hl : l.Nodup := List.nodup_ofFn.mpr hh
  have hlim : Tendsto (fun N ↦ avgC l N w) atTop (𝓝 0) := by
    cases he : l with
    | nil => have hlen := congrArg List.length he; simp [l] at hlen; omega
    | cons b t => apply hw b t; rw [he] at hl; exact hl.notMem
  apply hlim.congr
  intro N
  unfold avgC sumC
  push_cast
  congr 1
  rw [← Icc_add_one_left_eq_Ioc]
  apply sum_congr rfl; intro n hn
  have H := prod_eq_chi w (mem_Icc.mp hn).1 l
  simpa only [l, List.map_ofFn, Function.comp_def, List.prod_ofFn] using H.symm

end
end MathlibExt.NumberTheory.DivisorParityCorrelationsAIMAnalyticNumberTheoryProblem40Wanted
