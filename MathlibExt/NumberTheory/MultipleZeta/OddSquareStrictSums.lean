/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.NumberTheory.MultipleZeta.Series

import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.PNat.Basic
import MathlibExt.NumberTheory.MultipleZeta.Convergence

/-!
# Nested sums of reciprocal odd squares

For every natural number `k`, the sum of the products of reciprocal odd squares over strictly
ordered `k`-tuples of positive indices is `(π / 2) ^ (2 * k) / (2 * k)!`. The empty tuple gives
`1` at `k = 0`, as in the convention used in the source's proof.

The proof uses the cosine product obtained by separating the odd factors in Euler's sine product.
Grouping its expansion by the cardinality of the chosen finite subset gives the even Taylor
coefficients of cosine.

For weakly decreasing `k`-tuples of positive indices, the sum is the even secant coefficient
scaled by `(π / 2) ^ (2 * k)`, including the empty tuple when `k = 0`. Grouping by the union of
a strict and a weak tuple gives the elementary/complete homogeneous convolution. Its signed
coefficients cancel at positive degrees, just as the coefficients of `cos x * (cos x)⁻¹` do
near zero.

## References

* Serge Iovleff, *About Some Nested Sums of Reciprocal Squared Numbers*, INTEGERS 26 (2026),
  Article A114, Theorem 1 (first equality, pp. 3–5), Corollary 2 (pp. 5–6),
  and the elementary/complete homogeneous relation (1), p. 2.
* Leonhard Euler, *Introductio in analysin infinitorum*, vol. I, Marcum-Michaelem Bousquet & Socios
  (1748), Chapter IX, §158, for the trigonometric product formulas.
-/

open Filter Finset FormalMultilinearSeries
open scoped ENNReal Topology

namespace MetaMathlibExt

namespace OddSquareStrictSums

private noncomputable def oddWeight (n : ℕ) : ℝ := ((2 * (n : ℝ) + 1) ^ 2)⁻¹

private lemma oddWeight_natPred (m : ℕ+) :
    ((2 * ((m : ℕ) : ℝ) - 1) ^ 2)⁻¹ = oddWeight m.natPred := by
  have hm : (m.natPred : ℝ) + 1 = ((m : ℕ) : ℝ) := by exact_mod_cast m.natPred_add_one
  unfold oddWeight
  rw [show 2 * ((m : ℕ) : ℝ) - 1 = 2 * (m.natPred : ℝ) + 1 by linarith]

private noncomputable def subsetSum (k : ℕ) : ℝ :=
  ∑' s : {s : Finset ℕ // s.card = k}, ∏ n ∈ s.1, oddWeight n

private lemma summable_oddWeight : Summable oddWeight := by
  have h := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  have hinj : Function.Injective (fun n : ℕ => 2 * n + 1) :=
    (add_left_injective 1).comp (mul_right_injective₀ (by decide))
  change Summable (fun n : ℕ => ((2 * (n : ℝ) + 1) ^ 2)⁻¹)
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] using h.comp_injective hinj

private lemma hasProd_sineFactors {x : ℝ} (hx : x ≠ 0) :
    HasProd (fun n : ℕ => 1 - x ^ 2 / ((n : ℝ) + 1) ^ 2)
      (Real.sin (Real.pi * x) / (Real.pi * x)) := by
  have hs : Summable (fun n : ℕ => -(x ^ 2 / ((n : ℝ) + 1) ^ 2)) := by
    apply Summable.of_norm
    simpa only [norm_neg, Nat.cast_one] using summable_pow_div_add (x ^ 2) 2 1 (by decide)
  have hp : Multipliable (fun n : ℕ => 1 - x ^ 2 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [sub_eq_add_neg] using Real.multipliable_one_add_of_summable hs
  apply hp.hasProd_iff_tendsto_nat.mpr
  have hxπ := mul_ne_zero Real.pi_ne_zero hx
  simpa only [← mul_assoc, inv_mul_cancel₀ hxπ, one_mul, div_eq_inv_mul] using
    (Real.tendsto_euler_sin_prod x).const_mul (Real.pi * x)⁻¹

private lemma odd_product_value {x a : ℝ} (hx : |x| ≤ 1)
    (ha : HasProd (fun n => 1 + (-(x ^ 2)) * oddWeight n) a) :
    a = Real.cos (Real.pi / 2 * x) := by
  by_cases hx₀ : x = 0
  · subst x
    simpa using (by simpa using ha : HasProd (fun _ : ℕ => (1 : ℝ)) a).unique hasProd_one
  have hx₂ : x / 2 ≠ 0 := div_ne_zero hx₀ (by norm_num)
  have hEven : HasProd (fun n : ℕ => 1 - x ^ 2 / (((2 * n + 1 : ℕ) : ℝ) + 1) ^ 2)
      (Real.sin (Real.pi * (x / 2)) / (Real.pi * (x / 2))) := by
    apply (hasProd_sineFactors hx₂).congr_fun
    intro n
    rw [show (((2 * n + 1 : ℕ) : ℝ) + 1) = 2 * ((n : ℝ) + 1) by push_cast; ring,
      mul_pow, div_pow, div_div]
  have hOdd : HasProd (fun n : ℕ => 1 - x ^ 2 / (((2 * n : ℕ) : ℝ) + 1) ^ 2) a := by
    apply ha.congr_fun
    intro n
    simp only [oddWeight, Nat.cast_mul, Nat.cast_ofNat, sub_eq_add_neg, div_eq_mul_inv, neg_mul]
  have hf : a * (Real.sin (Real.pi * (x / 2)) / (Real.pi * (x / 2))) =
      Real.sin (Real.pi * x) / (Real.pi * x) :=
    (hOdd.even_mul_odd hEven).unique (hasProd_sineFactors hx₀)
  have harg : Real.pi * (x / 2) ≠ 0 := mul_ne_zero Real.pi_ne_zero hx₂
  have hsin : Real.sin (Real.pi * (x / 2)) ≠ 0 := by
    have habs : |Real.pi * (x / 2)| < Real.pi := by
      rw [abs_mul, abs_of_nonneg Real.pi_pos.le, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos).trans_eq (mul_one _)
    obtain ⟨hl, hu⟩ := abs_lt.mp habs
    exact (Real.sin_eq_zero_iff_of_lt_of_lt hl hu).ne.mpr harg
  apply mul_right_cancel₀ (div_ne_zero hsin harg)
  rw [hf, show Real.pi * x = 2 * (Real.pi * (x / 2)) by ring, Real.sin_two_mul]
  rw [show Real.pi / 2 * x = Real.pi * (x / 2) by ring]
  field_simp

private lemma hasSum_subsetSum_cos {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun k : ℕ => ((-1 : ℝ) ^ k * subsetSum k) * x ^ (2 * k))
      (Real.cos (Real.pi / 2 * x)) := by
  let f (n : ℕ) := -(x ^ 2) * oddWeight n
  have hS : Summable (fun s : Finset ℕ => ∏ n ∈ s, f n) :=
    summable_finsetProd_of_summable_norm (summable_oddWeight.mul_left (-(x ^ 2))).norm
  have hP : HasProd (fun n => 1 + f n) (∑' s : Finset ℕ, ∏ n ∈ s, f n) :=
    hasProd_one_add_of_hasSum_prod hS.hasSum
  have hcos := odd_product_value hx hP
  rw [← hcos]
  refine (hS.hasSum.tsum_fiberwise Finset.card).congr_fun fun k => ?_
  change ((-1 : ℝ) ^ k * subsetSum k) * x ^ (2 * k) =
    ∑' s : {s : Finset ℕ // s.card = k}, ∏ n ∈ s.1, f n
  rw [subsetSum, mul_right_comm, ← tsum_mul_left]
  refine tsum_congr fun s => ?_
  have hpow : (-(x ^ 2)) ^ k = (-1 : ℝ) ^ k * x ^ (2 * k) := by
    rw [pow_mul, ← mul_pow, neg_one_mul]
  simp only [f, Finset.prod_mul_distrib, Finset.prod_const, s.2, hpow]

private noncomputable def evenCoeffs (c : ℕ → ℝ) : ℕ → ℝ :=
  Function.extend (fun k => 2 * k) c 0

private lemma evenCoeffs_two_mul (c : ℕ → ℝ) (k : ℕ) : evenCoeffs c (2 * k) = c k :=
  (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0)).extend_apply c 0 k

private lemma hasSum_evenCoeffs {c : ℕ → ℝ} {x a : ℝ}
    (h : HasSum (fun k => c k * x ^ (2 * k)) a) :
    HasSum (fun n => evenCoeffs c n * x ^ n) a := by
  have hi : Function.Injective (fun k : ℕ => 2 * k) := mul_right_injective₀ (by decide)
  refine ((hasSum_extend_zero hi).2 h).congr_fun fun n => ?_
  by_cases hn : ∃ k, 2 * k = n
  · obtain ⟨k, rfl⟩ := hn
    simp only [evenCoeffs_two_mul, hi.extend_apply]
  · simp only [evenCoeffs, Function.extend_apply' _ _ _ hn, Pi.zero_apply, zero_mul]

private lemma hasFPowerSeriesAt_of_hasSum_unit {c : ℕ → ℝ} {f : ℝ → ℝ}
    (h : ∀ x : ℝ, |x| ≤ 1 → HasSum (fun n => c n * x ^ n) (f x)) :
    HasFPowerSeriesAt f (ofScalars ℝ c) 0 := by
  have h₁ : Summable c := by simpa using (h 1 (by norm_num)).summable
  have hRadius : (1 : ℝ≥0∞) ≤ (ofScalars ℝ c).radius := by
    simpa only [ENNReal.coe_one] using
      (ofScalars ℝ c).le_radius_of_summable (r := 1) (by simpa using h₁.norm)
  have hp := (ofScalars ℝ c).hasFPowerSeriesOnBall (zero_lt_one.trans_le hRadius)
  apply hp.hasFPowerSeriesAt.congr
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (zero_lt_one : (0 : ℝ) < 1)] with x hx
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
  change ofScalarsSum c x = f x
  simpa only [ofScalars_sum_eq, smul_eq_mul] using (h x hx.le).tsum_eq

private lemma subsetSum_eq (k : ℕ) : subsetSum k = (Real.pi / 2) ^ (2 * k) / (2 * k).factorial := by
  let a : ℕ → ℝ := fun k => (-1) ^ k * subsetSum k
  let b : ℕ → ℝ := fun k => (-1) ^ k * (Real.pi / 2) ^ (2 * k) / (2 * k).factorial
  have ha : HasFPowerSeriesAt (fun x => Real.cos (Real.pi / 2 * x))
      (ofScalars ℝ (evenCoeffs a)) 0 :=
    hasFPowerSeriesAt_of_hasSum_unit fun _ hx => hasSum_evenCoeffs (hasSum_subsetSum_cos hx)
  have hb : HasFPowerSeriesAt (fun x => Real.cos (Real.pi / 2 * x))
      (ofScalars ℝ (evenCoeffs b)) 0 := by
    apply hasFPowerSeriesAt_of_hasSum_unit
    intro x _
    refine hasSum_evenCoeffs ((Real.hasSum_cos (Real.pi / 2 * x)).congr_fun fun j => ?_)
    simp only [b, mul_pow]
    ring
  have hab := congrFun (ofScalars_series_injective ℝ ℝ (ha.eq_formalMultilinearSeries hb)) (2 * k)
  simp only [evenCoeffs_two_mul, a, b] at hab
  apply mul_left_cancel₀ (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0))
  simpa [mul_div_assoc] using hab

private def finsetOfTuple {k : ℕ} (m : MultipleZeta.StrictDecreasingTuple k) :
    {s : Finset ℕ // s.card = k} :=
  ⟨Finset.univ.image (PNat.natPred ∘ m.toFun), by
    rw [Finset.card_image_of_injective _ (PNat.natPred_injective.comp m.strictAnti_toFun.injective),
      Finset.card_univ, Fintype.card_fin]⟩

private noncomputable def tupleEquiv (k : ℕ) :
    MultipleZeta.StrictDecreasingTuple k ≃ {s : Finset ℕ // s.card = k} where
  toFun := finsetOfTuple
  invFun s := MultipleZeta.StrictDecreasingTuple.ofFun
    (fun j => (s.1.orderEmbOfFin s.2 j.rev).succPNat)
    (Nat.succPNat_strictMono.comp_strictAnti
      ((s.1.orderEmbOfFin s.2).strictMono.comp_strictAnti Fin.rev_strictAnti))
  left_inv m := by
    have hmono : StrictMono (fun j : Fin k => (m.toFun j.rev).natPred) :=
      fun _ _ hij => PNat.natPred_strictMono (m.strictAnti_toFun (Fin.rev_strictAnti hij))
    have he := Finset.orderEmbOfFin_unique (finsetOfTuple m).2
      (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j.rev)) hmono
    apply MultipleZeta.StrictDecreasingTuple.ext_toFun
    rw [MultipleZeta.StrictDecreasingTuple.toFun_ofFun]
    funext j
    rw [← congrFun he j.rev, Fin.rev_rev, Function.comp_apply, PNat.succPNat_natPred]
  right_inv s := by
    apply Subtype.ext
    refine Finset.eq_of_subset_of_card_le ?_ (s.2.trans_le (finsetOfTuple _).2.ge)
    intro n hn
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
    change ((MultipleZeta.StrictDecreasingTuple.ofFun
      (fun j => (s.1.orderEmbOfFin s.2 j.rev).succPNat) _).toFun j).natPred ∈ s.1
    rw [MultipleZeta.StrictDecreasingTuple.toFun_ofFun, Nat.natPred_succPNat]
    exact Finset.orderEmbOfFin_mem _ _ _

private lemma tsum_tuple_eq_subsetSum (k : ℕ) :
    ∑' m : MultipleZeta.StrictDecreasingTuple k,
        ∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹ = subsetSum k := by
  rw [subsetSum, ← (tupleEquiv k).tsum_eq]
  refine tsum_congr fun m => ?_
  change (∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹) =
    ∏ n ∈ Finset.univ.image (PNat.natPred ∘ m.toFun), oddWeight n
  rw [Finset.prod_image (PNat.natPred_injective.comp m.strictAnti_toFun.injective).injOn]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact oddWeight_natPred (m.toFun j)

end OddSquareStrictSums

/-- **Strictly nested sums of reciprocal odd squares.** For every natural number $k$,
$$\sum_{i_1 > i_2 > \cdots > i_k \ge 1} \prod_{j=1}^{k} \frac{1}{(2 i_j - 1)^2} =
\frac{(\pi/2)^{2k}}{(2k)!},$$
where the sum runs over all strictly decreasing $k$-tuples $(i_1, \ldots, i_k)$ of positive
integers. For $k = 0$ the sum has the single empty term and both sides equal $1$.

The source states the identity for $k > 0$; the case $k = 0$ is included here.

Source: Serge Iovleff, *About Some Nested Sums of Reciprocal Squared Numbers*, INTEGERS 26
(2026), Article A114, Corollary 2. -/
public theorem tsum_strictDecreasing_prod_inv_odd_sq_eq (k : ℕ) :
    ∑' m : MultipleZeta.StrictDecreasingTuple k,
        ∏ j, ((2 * ((m.1 j : ℕ) : ℝ) - 1) ^ 2)⁻¹ =
      (Real.pi / 2) ^ (2 * k) / (2 * k).factorial := by
  cases k with
  | zero =>
    rw [tsum_eq_single MultipleZeta.StrictDecreasingTuple.empty]
    · simp
    · intro m hm
      exact (hm m.eq_empty).elim
  | succ k =>
    simpa only [MultipleZeta.StrictDecreasingTuple.toFun_eq_val,
      OddSquareStrictSums.subsetSum_eq] using OddSquareStrictSums.tsum_tuple_eq_subsetSum (k + 1)

namespace OddSquareStrictSums

private def multisetOfWeak {k : ℕ} (m : MultipleZeta.WeaklyDecreasingTuple k) :
    {s : Multiset ℕ // s.card = k} :=
  ⟨List.ofFn (fun j => (m.toFun j).natPred), by simp⟩

private def sortedEntries {k : ℕ} (s : {s : Multiset ℕ // s.card = k})
    (j : Fin k) : ℕ+ :=
  ((s.1.sort (· ≥ ·))[j.val]'(by simp [s.2])).succPNat

private theorem sortedEntries_antitone {k : ℕ} (s : {s : Multiset ℕ // s.card = k}) :
    Antitone (sortedEntries s) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with h | rfl
  · have hs := Multiset.pairwise_sort s.1 (· ≥ ·)
    exact Nat.succPNat_strictMono.monotone (List.pairwise_iff_getElem.mp hs _ _ _ _ h)
  · rfl

private def weakOfMultiset {k : ℕ} (s : {s : Multiset ℕ // s.card = k}) :
    MultipleZeta.WeaklyDecreasingTuple k :=
  MultipleZeta.WeaklyDecreasingTuple.ofFun (sortedEntries s) (sortedEntries_antitone s)

private lemma ofFn_weakOfMultiset {k : ℕ} (s : {s : Multiset ℕ // s.card = k}) :
    List.ofFn (fun j => ((weakOfMultiset s).toFun j).natPred) = s.1.sort (· ≥ ·) := by
  have hentries : (weakOfMultiset s).toFun = sortedEntries s :=
    MultipleZeta.WeaklyDecreasingTuple.toFun_ofFun _ _
  rw [hentries]
  apply List.ext_getElem (by simp [s.2])
  intro i _ _
  rw [List.getElem_ofFn]
  exact Nat.natPred_succPNat _

private def weakEquiv (k : ℕ) :
    MultipleZeta.WeaklyDecreasingTuple k ≃ {s : Multiset ℕ // s.card = k} where
  toFun := multisetOfWeak
  invFun := weakOfMultiset
  left_inv m := by
    have hpair : (List.ofFn (fun j => (m.toFun j).natPred)).Pairwise (· ≥ ·) :=
      List.pairwise_ofFn.mpr fun i j hij =>
        PNat.natPred_strictMono.monotone (m.antitone_toFun hij.le)
    have hsort : (multisetOfWeak m).1.sort (· ≥ ·) = List.ofFn (fun j => (m.toFun j).natPred) :=
      List.Perm.eq_of_pairwise' (Multiset.pairwise_sort _ _) hpair
        (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _))
    have hlist := (ofFn_weakOfMultiset (multisetOfWeak m)).trans hsort
    apply MultipleZeta.WeaklyDecreasingTuple.ext_toFun
    funext j
    apply PNat.natPred_injective
    have h := congrArg (fun l : List ℕ => l[j.val]?) hlist
    simpa [List.getElem?_ofFn, j.isLt] using h
  right_inv s := by
    apply Subtype.ext
    change (List.ofFn (fun j => ((weakOfMultiset s).toFun j).natPred) : Multiset ℕ) = s.1
    rw [ofFn_weakOfMultiset, Multiset.sort_eq]

private noncomputable def multisetWeight (s : Multiset ℕ) : ℝ := (s.map oddWeight).prod

private noncomputable def multisetSum (k : ℕ) : ℝ :=
  ∑' s : {s : Multiset ℕ // s.card = k}, multisetWeight s.1

private lemma oddWeight_nonneg (n : ℕ) : 0 ≤ oddWeight n := by
  unfold oddWeight
  positivity

private lemma multisetWeight_ofFn {k : ℕ} (m : Fin k → ℕ) :
    multisetWeight (List.ofFn m) = ∏ j, oddWeight (m j) := by
  rw [multisetWeight, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

private lemma weak_sum_eq_multisetSum (k : ℕ) :
    ∑' m : MultipleZeta.WeaklyDecreasingTuple k,
        ∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹ = multisetSum k := by
  rw [multisetSum, ← (weakEquiv k).tsum_eq]
  refine tsum_congr fun m => ?_
  change (∏ j, ((2 * ((m.toFun j : ℕ) : ℝ) - 1) ^ 2)⁻¹) =
    multisetWeight (List.ofFn (fun j => (m.toFun j).natPred))
  rw [multisetWeight_ofFn]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact oddWeight_natPred (m.toFun j)

private lemma summable_multisetWeight (k : ℕ) :
    Summable (fun s : {s : Multiset ℕ // s.card = k} => multisetWeight s.1) := by
  rw [← (weakEquiv k).summable_iff]
  have hi : Function.Injective (fun m : MultipleZeta.WeaklyDecreasingTuple k =>
      fun j => (m.toFun j).natPred) := fun m n h =>
    MultipleZeta.WeaklyDecreasingTuple.ext_toFun
      (funext fun j => PNat.natPred_injective (congrFun h j))
  refine ((MultipleZeta.summable_prod_fin oddWeight summable_oddWeight
    oddWeight_nonneg k).comp_injective hi).congr fun m => ?_
  exact (multisetWeight_ofFn _).symm

private lemma multisetWeight_nonneg (s : Multiset ℕ) : 0 ≤ multisetWeight s := by
  refine Multiset.prod_nonneg ?_
  intro x hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
  exact oddWeight_nonneg i

private abbrev Splits (k : ℕ) :=
  {p : Finset ℕ × Multiset ℕ // p.1.card + p.2.card = k}

private def splitEquiv (k : ℕ) :
    (Σ j : Fin (k + 1), {s : Finset ℕ // s.card = j} ×
      {m : Multiset ℕ // m.card = k - j}) ≃ Splits k where
  toFun p := ⟨(p.2.1.1, p.2.2.1), by
    have hj := p.1.isLt
    change p.2.1.1.card + p.2.2.1.card = k
    rw [p.2.1.2, p.2.2.2]
    omega⟩
  invFun p := ⟨⟨p.1.1.card, by have := p.2; omega⟩, ⟨p.1.1, rfl⟩,
    ⟨p.1.2, by
      change p.1.2.card = k - p.1.1.card
      have := p.2
      omega⟩⟩
  left_inv := by
    rintro ⟨⟨j, hj⟩, ⟨s, hs⟩, ⟨m, hm⟩⟩
    dsimp at hs
    subst j
    rfl
  right_inv p := rfl

private def mergeSplit {k : ℕ} (p : Splits k) : {s : Multiset ℕ // s.card = k} :=
  ⟨p.1.1.val + p.1.2, by simpa only [Multiset.card_add, Finset.card_def] using p.2⟩

private noncomputable def fiberEquiv {k : ℕ} (s : {s : Multiset ℕ // s.card = k}) :
    {p : Splits k // mergeSplit p = s} ≃ ↥s.1.toFinset.powerset where
  toFun p := ⟨p.1.1.1, by
    have hs := congrArg Subtype.val p.2
    change p.1.1.1.val + p.1.1.2 = s.1 at hs
    rw [Finset.mem_powerset, ← hs]
    intro i hi
    exact Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hi))⟩
  invFun t := by
    have hle : t.1.val ≤ s.1 := by
      rw [Finset.val_le_iff_val_subset]
      intro i hi
      exact Multiset.mem_toFinset.mp (Finset.mem_powerset.mp t.2 hi)
    have hsum : t.1.val + (s.1 - t.1.val) = s.1 := by
      rw [add_comm, Multiset.sub_add_cancel hle]
    refine ⟨⟨(t.1, s.1 - t.1.val), ?_⟩, Subtype.ext hsum⟩
    simpa only [Multiset.card_add, Finset.card_def, s.2] using congrArg Multiset.card hsum
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change (p.1.1.1, s.1 - p.1.1.1.val) = p.1.1
    apply Prod.ext
    · rfl
    have hs := congrArg Subtype.val p.2
    change p.1.1.1.val + p.1.1.2 = s.1 at hs
    change s.1 - p.1.1.1.val = p.1.1.2
    rw [← hs, add_comm, Multiset.add_sub_cancel_right]
  right_inv _ := rfl

private noncomputable def splitWeight {k : ℕ} (p : Splits k) : ℝ :=
  (-1 : ℝ) ^ p.1.1.card * (∏ i ∈ p.1.1, oddWeight i) * multisetWeight p.1.2

private lemma summable_splitComponents (j k : ℕ) :
    Summable (fun p : {s : Finset ℕ // s.card = j} × {m : Multiset ℕ // m.card = k} =>
      (∏ i ∈ p.1.1, oddWeight i) * multisetWeight p.2.1) := by
  have hs := (summable_finsetProd_of_summable_norm summable_oddWeight.norm).comp_injective
    (Subtype.val_injective (p := fun s : Finset ℕ => s.card = j))
  exact hs.mul_of_nonneg (summable_multisetWeight k)
    (fun _ => Finset.prod_nonneg fun i _ => oddWeight_nonneg i)
    (fun m => multisetWeight_nonneg m.1)

private lemma summable_splitWeight (k : ℕ) : Summable (splitWeight (k := k)) := by
  rw [← (splitEquiv k).summable_iff]
  apply Summable.of_norm
  have h : ∀ (p : (Σ j : Fin (k + 1), {s : Finset ℕ // s.card = j} ×
      {m : Multiset ℕ // m.card = k - j})),
      ‖splitWeight (splitEquiv k p)‖ = (∏ i ∈ p.2.1.1, oddWeight i) * multisetWeight p.2.2.1 := by
    intro p
    simp [splitWeight, splitEquiv, abs_of_nonneg (multisetWeight_nonneg _),
      abs_of_nonneg (oddWeight_nonneg _)]
  simp only [Function.comp_apply, h]
  exact (summable_sigma_of_nonneg fun _ => mul_nonneg
    (Finset.prod_nonneg fun i _ => oddWeight_nonneg i) (multisetWeight_nonneg _)).2
    ⟨fun j => summable_splitComponents j (k - j), (hasSum_fintype _).summable⟩

private lemma tsum_splitWeight (k : ℕ) :
    ∑' p : Splits k, splitWeight p =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * subsetSum j * multisetSum (k - j) := by
  have hs := (splitEquiv k).summable_iff.mpr (summable_splitWeight k)
  simp only [Function.comp_def] at hs
  rw [← (splitEquiv k).tsum_eq, hs.tsum_sigma, tsum_fintype, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold subsetSum multisetSum
  have hs := (summable_finsetProd_of_summable_norm summable_oddWeight.norm).comp_injective
    (Subtype.val_injective (p := fun s : Finset ℕ => s.card = j))
  simp only [Function.comp_def] at hs
  rw [mul_assoc, hs.tsum_mul_tsum (summable_multisetWeight (k - j)) (summable_splitComponents _ _),
    ← tsum_mul_left]
  refine tsum_congr fun p => ?_
  change (-1 : ℝ) ^ p.1.1.card * (∏ i ∈ p.1.1, oddWeight i) * multisetWeight p.2.1 =
    (-1 : ℝ) ^ (j : ℕ) * ((∏ i ∈ p.1.1, oddWeight i) * multisetWeight p.2.1)
  rw [p.1.2, mul_assoc]

private lemma inverse_multisetSum (k : ℕ) (hk : 0 < k) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * subsetSum j * multisetSum (k - j) = 0 := by
  classical
  rw [← tsum_splitWeight]
  have h := (summable_splitWeight k).hasSum.tsum_fiberwise (@mergeSplit k)
  rw [← h.tsum_eq]
  change (∑' s : {s : Multiset ℕ // s.card = k},
    ∑' p : {p : Splits k // mergeSplit p = s}, splitWeight p.1) = 0
  suffices ∀ s : {s : Multiset ℕ // s.card = k},
      (∑' p : {p : Splits k // mergeSplit p = s}, splitWeight p.1) = 0 from
    (tsum_congr this).trans tsum_zero
  intro s
  rw [← (fiberEquiv s).symm.tsum_eq, tsum_fintype]
  have hf (t : ↥s.1.toFinset.powerset) :
      splitWeight ((fiberEquiv s).symm t).1 = (-1 : ℝ) ^ t.1.card * multisetWeight s.1 := by
    let p := (fiberEquiv s).symm t
    have hp := congrArg Subtype.val p.2
    change p.1.1.1.val + p.1.1.2 = s.1 at hp
    change (-1 : ℝ) ^ t.1.card * (∏ i ∈ p.1.1.1, oddWeight i) * multisetWeight p.1.1.2 = _
    have hw : multisetWeight s.1 =
        (∏ i ∈ p.1.1.1, oddWeight i) * multisetWeight p.1.1.2 := by
      unfold multisetWeight
      rw [← hp, Multiset.map_add, Multiset.prod_add, Finset.prod_eq_multiset_prod]
    rw [hw, mul_assoc]
  simp_rw [hf]
  rw [← Finset.sum_mul, Finset.univ_eq_attach,
    Finset.sum_attach _ (fun t : Finset ℕ => (-1 : ℝ) ^ t.card)]
  have hne : s.1.toFinset.Nonempty := by
    by_contra! he
    have hz : s.1 = 0 := by simpa using he
    have := s.2
    rw [hz, Multiset.card_zero] at this
    omega
  have hpow : (∑ m ∈ s.1.toFinset.powerset, (-1 : ℝ) ^ m.card) = 0 := by
    exact_mod_cast Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
  rw [hpow, zero_mul]

private noncomputable def secCoeff (k : ℕ) : ℝ :=
  (Real.pi / 2) ^ (2 * k) * iteratedDeriv (2 * k) (fun x => (Real.cos x)⁻¹) 0 /
    (2 * k).factorial

-- The even Leibniz formula for cos(x) · sec(x) = 1, normalized by the factorial.
private lemma inverse_secCoeff (k : ℕ) (hk : 0 < k) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * subsetSum j * secCoeff (k - j) = 0 := by
  let sec : ℝ → ℝ := fun x => (Real.cos x)⁻¹
  let term (i : ℕ) : ℝ :=
    (2 * k).choose i * iteratedDeriv i Real.cos 0 * iteratedDeriv (2 * k - i) sec 0
  let scale : ℝ := (Real.pi / 2) ^ (2 * k) / (2 * k).factorial
  have hcos : Real.cos 0 ≠ 0 := by simp
  have hmul : (Real.cos * sec) =ᶠ[𝓝 0] (fun _ => 1) := by
    filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hcos] with x hx
    exact mul_inv_cancel₀ hx
  have hzero : (∑ i ∈ Finset.range (2 * k + 1), term i) = 0 := by
    calc
      _ = iteratedDeriv (2 * k) (Real.cos * sec) 0 :=
        (iteratedDeriv_mul Real.contDiff_cos.contDiffAt
          (Real.contDiff_cos.contDiffAt.inv hcos)).symm
      _ = iteratedDeriv (2 * k) (fun _ : ℝ => (1 : ℝ)) 0 := hmul.iteratedDeriv_eq _
      _ = 0 := by simp [iteratedDeriv_const, show k ≠ 0 by omega]
  have heven : (∑ i ∈ (Finset.range (2 * k + 1)).filter (fun i => i % 2 = 0), term i) = 0 := by
    rw [Finset.sum_filter_of_ne, hzero]
    intro i _ hi
    by_contra! hodd
    have hi' : i = 2 * (i / 2) + 1 := by omega
    apply hi
    rw [show term i = (2 * k).choose i * iteratedDeriv i Real.cos 0 *
      iteratedDeriv (2 * k - i) sec 0 from rfl, hi', Real.iteratedDeriv_odd_cos]
    simp
  have hsum : (∑ j ∈ Finset.range (k + 1), term (2 * j)) = 0 := by
    rw [← heven]
    refine Finset.sum_nbij (fun j : ℕ => 2 * j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_filter] at hj ⊢
      omega
    · intro a _ b _ h
      change 2 * a = 2 * b at h
      omega
    · intro i hi
      have hi' : i ∈ (Finset.range (2 * k + 1)).filter (fun i => i % 2 = 0) := hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi'
      refine ⟨i / 2, Finset.mem_range.mpr (by omega), ?_⟩
      change 2 * (i / 2) = i
      omega
  calc
    _ = ∑ j ∈ Finset.range (k + 1), scale * term (2 * j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := by simpa using hj
      have hf (d : ℕ) : ((d.factorial : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero d
      have hp : (Real.pi / 2) ^ (2 * j) * (Real.pi / 2) ^ (2 * (k - j)) =
          (Real.pi / 2) ^ (2 * k) := by rw [← pow_add]; congr 1; omega
      simp only [subsetSum_eq, secCoeff, scale, term, Real.iteratedDeriv_even_cos,
        Pi.mul_apply, Pi.pow_apply, Pi.neg_apply, Pi.one_apply, Real.cos_zero, mul_one]
      rw [Nat.cast_choose ℝ (by omega : 2 * j ≤ 2 * k), ← Nat.mul_sub]
      change (-1 : ℝ) ^ j * ((Real.pi / 2) ^ (2 * j) / (2 * j).factorial) *
        ((Real.pi / 2) ^ (2 * (k - j)) * iteratedDeriv (2 * (k - j)) sec 0 /
          (2 * (k - j)).factorial) = _
      calc
        _ = (-1 : ℝ) ^ j * ((Real.pi / 2) ^ (2 * j) * (Real.pi / 2) ^ (2 * (k - j))) *
            iteratedDeriv (2 * (k - j)) sec 0 /
            ((2 * j).factorial * ((2 * (k - j)).factorial : ℝ)) := by
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        _ = _ := by rw [hp]; field_simp [hf]
    _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]

private lemma multisetSum_eq_secCoeff (k : ℕ) : multisetSum k = secCoeff k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · rw [← weak_sum_eq_multisetSum, tsum_eq_single MultipleZeta.WeaklyDecreasingTuple.empty]
      · simp [secCoeff]
      · intro m hm
        exact (hm m.eq_empty).elim
    · have hleft := inverse_multisetSum k hk
      have hright := inverse_secCoeff k hk
      rw [Finset.sum_range_succ', subsetSum_eq 0] at hleft hright
      simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        Nat.sub_zero] at hleft hright
      have hrest : (∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * subsetSum (j + 1) *
          multisetSum (k - (j + 1))) =
          ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * subsetSum (j + 1) *
            secCoeff (k - (j + 1)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ih _ (by omega)]
      linarith

end OddSquareStrictSums

/-- **Nested sums of reciprocal odd squares.** For every natural number $k$,
$$\sum_{i_1 \ge i_2 \ge \cdots \ge i_k \ge 1} \prod_{j=1}^{k} \frac{1}{(2 i_j - 1)^2} =
\frac{(\pi/2)^{2k} E^*_{2k}}{(2k)!},$$
where the sum runs over all weakly decreasing $k$-tuples $(i_1, \ldots, i_k)$ of positive integers
and $E^*_{2k} = \sec^{(2k)}(0)$ is the $2k$-th derivative at $0$ of $\sec x = 1/\cos x$ (the Euler
zig number, OEIS A000364). For $k = 0$ the sum has the single empty term and both sides equal $1$.

The source also claims that the sum equals $(\pi/4)\,\beta(2k+1)$, where $\beta$ is Dirichlet's beta
function; this is false as printed and is not stated here: at $k = 0$ the sum is $1$ but
$(\pi/4)\,\beta(1) = \pi^2/16$, and at $k = 1$ it is $\pi^2/8$ but $(\pi/4)\,\beta(3) = \pi^4/128$
(the correct factor is $4/\pi$).

Source: Serge Iovleff, *About Some Nested Sums of Reciprocal Squared Numbers*, INTEGERS 26
(2026), Article A114, Theorem 1. -/
public theorem tsum_weaklyDecreasing_prod_inv_odd_sq_eq (k : ℕ) :
    ∑' m : MultipleZeta.WeaklyDecreasingTuple k,
        ∏ j, ((2 * ((m.1 j : ℕ) : ℝ) - 1) ^ 2)⁻¹ =
      (Real.pi / 2) ^ (2 * k) * iteratedDeriv (2 * k) (fun x => (Real.cos x)⁻¹) 0 /
        (2 * k).factorial := by
  simpa only [MultipleZeta.WeaklyDecreasingTuple.toFun_eq_val, OddSquareStrictSums.secCoeff,
    OddSquareStrictSums.multisetSum_eq_secCoeff] using OddSquareStrictSums.weak_sum_eq_multisetSum k

end MetaMathlibExt
