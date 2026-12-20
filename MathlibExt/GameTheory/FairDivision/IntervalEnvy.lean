/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.RobertsonWebb
import MathlibExt.Analysis.Convex.KKM
import MathlibExt.GameTheory.FairDivision.RentalHarmony
import Mathlib.Probability.CDF
import MathlibExt.Probability.CdfContinuityPoints
import MathlibExt.GameTheory.FairDivision.CutAndChoose

/-! # Exact envy-free interval partitions of a cake -/

public section

open Convexity Finset MeasureTheory ProbabilityTheory Set
open MathlibExt.GameTheory.FairDivision.RobertsonWebb

namespace MathlibExt.GameTheory.FairDivision.IntervalEnvy

private abbrev Idx (n : ℕ) := Fin (n + 1)
private abbrev Parts (n : ℕ) := StdSimplex ℝ (Idx n)

-- A continuous row of near-favorite choices for each player, zero on zero-length pieces.
-- KKM balances column sums; the resulting doubly stochastic support contains an assignment.
private theorem approximate {n : ℕ} (u : Parts n → Idx n → Idx n → ℝ)
    (hc : ∀ i j, Continuous (fun x => u x i j))
    (hz : ∀ (x : Parts n) i j, x.weights j = 0 → u x i j = 0)
    (hp : ∀ x i, ∃ j, 0 < u x i j) {ε : ℝ} (hε : 0 < ε) :
    ∃ x σ, ∀ i j, u x i j ≤ u x i ((σ : Equiv.Perm (Idx n)) i) + ε := by
  classical
  let best (i : Idx n) (x : Parts n) := Finset.univ.sup' univ_nonempty (u x i)
  have hbest (i) : Continuous (best i) := Continuous.finset_sup'_apply _ (fun j _ => hc i j)
  have le_best x i j : u x i j ≤ best i x := le_sup' _ (mem_univ j)
  let w (x : Parts n) i j := x.weights j * max 0 (u x i j + ε - best i x)
  have hw i j : Continuous (fun x => w x i j) :=
    (StdSimplex.continuous_weights_apply ℝ j).mul (continuous_const.max
      (((hc i j).add continuous_const).sub (hbest i)))
  have nn x i j : 0 ≤ w x i j := mul_nonneg (x.weights_nonneg j) (le_max_left ..)
  have pos x i : 0 < ∑ j, w x i j := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (u x i) univ_nonempty
    obtain ⟨k, hk⟩ := hp x i
    have hj' := hk.trans_le (hj k (mem_univ _))
    have len : 0 < x.weights j := lt_of_le_of_ne (x.weights_nonneg j)
      (fun e => hj'.ne' (hz x i j e.symm))
    have eq : best i x = u x i j := (sup'_le _ _ hj).antisymm (le_best ..)
    apply sum_pos' (fun l _ => nn x i l) ⟨j, mem_univ _, ?_⟩
    exact mul_pos len (lt_max_of_lt_right (by linarith [eq]))
  let M x i j := w x i j / ∑ k, w x i k
  have hM i j : Continuous (fun x => M x i j) :=
    (hw i j).div (by fun_prop (disch := solve | apply hw)) (fun x => (pos x i).ne')
  have nonneg x i j : 0 ≤ M x i j := div_nonneg (nn ..) (pos x i).le
  have row x i : ∑ j, M x i j = 1 := by
    simp only [M, div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ (pos x i).ne']
  let load x j := ∑ i, M x i j
  have total x : ∑ j, load x j = (Fintype.card (Idx n) : ℝ) := by
    simp only [load, sum_comm (f := fun j i => M x i j), row, sum_const, card_univ, nsmul_eq_mul,
      mul_one]
  obtain ⟨x, cols⟩ := MathlibExt.Analysis.Convex.KKM.kkm_lemma (n := n)
    (fun j => {x | 1 ≤ load x j})
    (fun j => isClosed_le continuous_const (by dsimp [load]; fun_prop (disch := solve | apply hM)))
    (fun x => by
      obtain ⟨j, _, mx⟩ := Finset.exists_max_image Finset.univ (load x) univ_nonempty
      have one : 1 ≤ load x j := by
        by_contra! h
        have hlt := sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Idx n))) univ_nonempty
          (fun k _ => (mx k (mem_univ _)).trans_lt h)
        simp [total] at hlt
      refine ⟨j, lt_of_le_of_ne (x.weights_nonneg j) (fun e => ?_), one⟩
      have eq : load x j = 0 := by simp [load, M, w, ← e]
      linarith)
  have col (j) : load x j = 1 := by
    have eq : ∑ _ : Idx n, (1 : ℝ) = ∑ k, load x k := by simp [total]
    exact ((sum_eq_sum_iff_of_le (fun k _ => cols k)).1 eq j (mem_univ _)).symm
  obtain ⟨σ, hσ⟩ := RentalHarmony.exists_perm_pos_of_doublyStochastic (M x) (nonneg x) (row x) col
  refine ⟨x, σ, fun i j => ?_⟩
  have raw := (div_pos_iff_of_pos_right (pos x i)).1 (hσ i)
  have gap : 0 < max 0 (u x i (σ i) + ε - best i x) :=
    pos_of_mul_pos_right raw (x.weights_nonneg _)
  have bound := (lt_max_iff.mp gap).resolve_left (lt_irrefl _)
  linarith [le_best x i j]

-- Compactness in the lengths and a finite choice among permutations.
private theorem exact_of_approx {n : ℕ} (u : Parts n → Idx n → Idx n → ℝ)
    (hc : ∀ i j, Continuous (fun x => u x i j))
    (ha : ∀ ε : ℝ, 0 < ε → ∃ x σ, ∀ i j, u x i j ≤ u x i ((σ : Equiv.Perm (Idx n)) i) + ε) :
    ∃ x σ, ∀ i j, u x i j ≤ u x i ((σ : Equiv.Perm (Idx n)) i) := by
  classical
  let loss (σ : Equiv.Perm (Idx n)) (x : Parts n) :=
    Finset.univ.sup' univ_nonempty (fun ij : Idx n × Idx n => u x ij.1 ij.2 - u x ij.1 (σ ij.1))
  have hcont σ : Continuous (loss σ) :=
    Continuous.finset_sup'_apply _ (fun ij _ => (hc ..).sub (hc ..))
  have minim σ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty : (Set.univ : Set (Parts n)).Nonempty) (hcont σ).continuousOn
  choose x _ hx using minim
  obtain ⟨σ, _, hσ⟩ := Finset.exists_min_image Finset.univ (fun τ => loss τ (x τ)) univ_nonempty
  have bound : loss σ (x σ) ≤ 0 := by
    by_contra! hp
    obtain ⟨y, τ, hy⟩ := ha _ (half_pos hp)
    have he : loss τ y ≤ loss σ (x σ) / 2 := (sup'_le_iff ..).2
      (fun ij _ => sub_le_iff_le_add'.2 (hy ..))
    have low := (hσ τ (mem_univ _)).trans ((hx τ) (Set.mem_univ y))
    linarith
  exact ⟨x σ, σ, fun i j => sub_nonpos.mp (((sup'_le_iff ..).1 bound) (i, j) (mem_univ _))⟩

-- The simplex weights are interval lengths in their order along the cake.
private noncomputable def endpoint {n : ℕ} (x : Parts n) (k : ℕ) : ℝ :=
  ∑ j : Idx n with j.val < k, x.weights j

private theorem endpoint_next {n : ℕ} (x : Parts n) (j : Idx n) :
    endpoint x (j.val + 1) = endpoint x j.val + x.weights j := by
  have eq : (Finset.univ.filter (fun i : Idx n => i.val < j.val + 1)) =
      insert j (Finset.univ.filter (fun i : Idx n => i.val < j.val)) := by
    apply Finset.ext
    intro i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and, Fin.ext_iff]
    omega
  unfold endpoint
  rw [eq, sum_insert (by simp), add_comm]

private theorem endpoint_bounds {n : ℕ} (x : Parts n) (k : ℕ) :
    endpoint x k ∈ Set.Icc 0 1 := by
  refine ⟨sum_nonneg (fun i _ => x.weights_nonneg i), ?_⟩
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ => x.weights_nonneg i)).trans
    x.total_of_fintype.le

private theorem endpoint_cont (n k : ℕ) : Continuous (fun x : Parts n => endpoint x k) := by
  unfold endpoint
  fun_prop

-- Null singletons ensure continuity as cut positions vary, including at the endpoints.
private theorem eval_interval (V : RWValuation) {a b : ℝ} (hab : a ≤ b) :
    V.eval a b = cdf V.measure b - cdf V.measure a := by
  have := V.probability
  change (V.measure (Set.Ioc a b)).toReal = _
  rw [MathlibExt.Probability.CdfContinuityPoints.measure_Ioc_eq_ofReal_cdf,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf V.measure).mono hab))]

/-- **An exact envy-free division into consecutive intervals.**
Suppose there are $n+1$ players, where $n$ is a nonnegative integer. Each values the unit
cake by a probability measure on the real line supported on $[0,1]$, with no mass at points
(so its cumulative value function is continuous but need not increase strictly). There are cuts
$0=c_0<\cdots<c_{n+1}=1$ and a permutation $\sigma$ assigning
piece $\sigma(i)$ to player $i$, such that $i$ values this piece at least as highly as every
piece $j$. Piece $j$ runs from $c_j$ to $c_{j+1}$; for valuation we use $(c_j,c_{j+1}]$.
Assigning the left endpoint of the cake to the first interval makes the partition cover the
whole cake without changing any value. The conclusion includes a single player and allows
ties between different pieces.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author's draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§11.1.1, Corollary 11.1.8, pp. 197–198. For normalized cake valuations with continuous,
strictly increasing cumulative values, the book proves existence of an exactly envy-free
interval partition. W. Stromquist, *Envy-free cake divisions cannot be found by finite
protocols*, Electron. J. Combin. 15 (2008), #R11, §1 (not read; unverified), states existence of
an envy-free division into single intervals for arbitrary nonatomic probability measures on
$[0,1]$, crediting Stromquist (1980) and Su (1999). W. Stromquist, *How to cut a cake fairly*,
Amer. Math. Monthly 87 (1980), 640–644, Theorem, p. 642, assumes that no player prefers an empty
piece, so every piece it assigns is nonempty and the cuts are strictly increasing. -/
theorem exists_envyFree_interval_partition (n : ℕ) (V : Fin (n + 1) → RWValuation) :
    ∃ (c : Fin (n + 2) → ℝ) (σ : Equiv.Perm (Fin (n + 1))),
      c 0 = 0 ∧ c (Fin.last (n + 1)) = 1 ∧ StrictMono c ∧ ∀ i j : Fin (n + 1),
        (V i).eval (c j.castSucc) (c j.succ) ≤ (V i).eval (c (σ i).castSucc) (c (σ i).succ) := by
  classical
  let u (x : Parts n) (i j : Idx n) :=
    (V i).eval (endpoint x j.val) (endpoint x (j.val + 1))
  have add (x : Parts n) (i j : Idx n) := (V i).eval_add_eval (endpoint_bounds x j.val).1
    (show endpoint x j.val ≤ endpoint x (j.val + 1) by rw [endpoint_next]; simp [x.weights_nonneg])
  have diff (x : Parts n) (i j : Idx n) : u x i j =
      cdf (V i).measure (endpoint x (j.val + 1)) - cdf (V i).measure (endpoint x j.val) :=
    eval_interval _ (by rw [endpoint_next]; simp [x.weights_nonneg])
  have hc (i j : Idx n) : Continuous (fun x => u x i j) := by
    have := (V i).probability
    have := (V i).nullSingleton
    have cdfcont : Continuous (cdf (V i).measure) := continuous_iff_continuousAt.mpr fun t =>
      (MathlibExt.Probability.CdfContinuityPoints.continuousAt_cdf_iff_measure_singleton_eq_zero
        _ _).2 (NullSingletonClass.measure_singleton t)
    simp_rw [diff]
    exact (cdfcont.comp (endpoint_cont ..)).sub (cdfcont.comp (endpoint_cont ..))
  have hz x i j (h : x.weights j = 0) : u x i j = 0 := by simp [diff, endpoint_next, h]
  have last (x : Parts n) : endpoint x (n + 1) = 1 := by
    change (∑ j : Idx n with j.val < n + 1, x.weights j) = 1
    rw [Finset.filter_true_of_mem (fun (j : Idx n) _ => j.isLt)]
    exact x.total_of_fintype
  have hp (x : Parts n) (i : Idx n) : ∃ j, 0 < u x i j := by
    let F k := (V i).eval 0 (endpoint x k)
    have total : ∑ j, u x i j = 1 := calc
      _ = ∑ j : Idx n, (F (j.val + 1) - F j.val) := by
        apply sum_congr rfl
        intro j _
        dsimp [F, u]; linarith [add x i j]
      _ = F (n + 1) - F 0 := (Fin.sum_univ_eq_sum_range _ _).trans (sum_range_sub ..)
      _ = 1 := by
        simp [F, last, show endpoint x 0 = 0 by simp [endpoint], (V i).eval_zero_one]
        simp [RWValuation.eval]
    obtain ⟨j, _, hj⟩ := exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
      (g := u x i) (by simp [total])
    exact ⟨j, hj⟩
  obtain ⟨x, σ, best⟩ := exact_of_approx u hc (fun _ h => approximate u hc hz hp h)
  refine ⟨fun j => endpoint x j.val, σ, by simp [endpoint], last x, ?_, best⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    change endpoint x j.val < endpoint x (j.val + 1)
    rw [endpoint_next]
    obtain ⟨i, rfl⟩ := σ.surjective j
    obtain ⟨k, hk⟩ := hp x i
    have h := hk.trans_le (best i k)
    have hn : x.weights (σ i) ≠ 0 := fun eq => h.ne' (hz x i _ eq)
    linarith [lt_of_le_of_ne (x.weights_nonneg _) hn.symm]

end MathlibExt.GameTheory.FairDivision.IntervalEnvy
