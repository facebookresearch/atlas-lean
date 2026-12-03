/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IteratedMultiplayerDilemma
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-determinant strategies in multiplayer social dilemmas

In the iterated game of `n ≥ 2` players with stage payoffs `a j` for a cooperator and `b j` for
a defector when `j` co-players cooperate, a memory-one strategy `p = (p_{C,j}; p_{D,j})` is a
zero-determinant (ZD) strategy with baseline `l`, slope `s` and convergence factor `φ ≠ 0`
(`IsZeroDeterminant`) when

`p_{C,j} = 1 + φ ((1 - s)(l - a_j) - (n - j - 1)/(n - 1) (b_{j+1} - a_j))`,
`p_{D,j} = φ ((1 - s)(l - b_j) + j/(n - 1) (b_j - a_{j-1}))`.

Equivalently `p - p^Rep = φ (s g^i - g^{-i} + (1 - s) l 1)`, where `g^i` is the focal player's
stage payoff and `g^{-i}` her co-players' average stage payoff in each state `(S, j)`
(`IsZeroDeterminant.sub_ite_eq`). With Akin's lemma
(`IteratedMultiplayerDilemma.sum_range_akin`) this gives, against any behaviour strategies of the
co-players, `|π_{-i}(N) - s π_i(N) - (1 - s) l| ≤ 1 / (|φ| N)` for the mean payoffs over the
first `N` rounds, and so `π_{-i} = s π_i + (1 - s) l` for the long-run payoffs.

## Main results

* `zeroDeterminant_payoff_relations`: ZD strategies enforce the linear relation, in the limit and
  with the rate `1 / (|φ| N)`; equal baselines and slopes give every player the payoff `l`; and
  in the linear public goods game proportional Tit-for-Tat, ALLD and ALLC are ZD strategies and
  extortionate and generous ZD strategies guarantee `π_i ≥ π_{-i}` and `π_i ≤ π_{-i}`.

## References

* C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, "Evolutionary performance of zero-determinant
  strategies in multiplayer games", J. Theor. Biol. 374 (2015), 115–124, Section 2.2, Eqs. (1)–(2)
  and Table 2. https://doi.org/10.1016/j.jtbi.2015.03.032
* C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, "Cooperation and control in multiplayer social
  dilemmas", Proc. Natl. Acad. Sci. USA 111 (2014), 16425–16430, Eqs. 1–5 and 7.
  https://doi.org/10.1073/pnas.1407887111
-/

@[expose] public section

namespace Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy

open Finset Filter Topology
open Domains.Biology.Ecology.IteratedMultiplayerDilemma

variable {n : ℕ}

/-- **Zero-determinant strategy of a multiplayer dilemma.** For stage payoffs `a j` of a
cooperator and `b j` of a defector with `j` cooperating co-players, the memory-one strategy `p`
(read as `p S j`, with `S = true` for `C` and `S = false` for `D`) is a zero-determinant
strategy of the `n`-player game with baseline `l`, slope `s` and convergence factor `φ` when
`φ ≠ 0` and, for every `j < n`,
`p_{C,j} = 1 + φ ((1 - s)(l - a_j) - (n - j - 1)/(n - 1) (b_{j+1} - a_j))` and
`p_{D,j} = φ ((1 - s)(l - b_j) + j/(n - 1) (b_j - a_{j-1}))`. Here `j - 1` is truncated
subtraction, which only occurs with the coefficient `j = 0`, and `x / 0 = 0`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, J. Theor. Biol. 374 (2015), 115–124,
Eq. (1). -/
def IsZeroDeterminant (n : ℕ) (a b : ℕ → ℝ) (p : Bool → ℕ → ℝ) (l s φ : ℝ) : Prop :=
  φ ≠ 0 ∧ ∀ j < n,
    p true j = 1 + φ * ((1 - s) * (l - a j) -
      ((n : ℝ) - j - 1) / ((n : ℝ) - 1) * (b (j + 1) - a j)) ∧
    p false j = φ * ((1 - s) * (l - b j) + (j : ℝ) / ((n : ℝ) - 1) * (b j - a (j - 1)))

private theorem sub_one_ne_zero (hn : 2 ≤ n) : (n : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/- The vector form of a zero-determinant strategy, at a profile `x`:
`p - p^Rep = φ (s g^i - g^{-i} + (1 - s) l)`, where `g^i` is player `i`'s stage payoff and
`g^{-i}` her co-players' average stage payoff. -/
theorem IsZeroDeterminant.sub_ite_eq {a b : ℕ → ℝ} {p : Bool → ℕ → ℝ} {l s φ : ℝ} (hn : 2 ≤ n)
    (hp : IsZeroDeterminant n a b p l s φ) (x : Fin n → Bool) (i : Fin n) :
    p (x i) (numCoopOthers x i) - (if x i = true then 1 else 0) =
      φ * (s * stagePayoff a b x i -
        (∑ k ∈ univ.erase i, stagePayoff a b x k) / ((n : ℝ) - 1) + (1 - s) * l) := by
  have hn1 := sub_one_ne_zero hn
  obtain ⟨hC, hD⟩ := hp.2 _ (numCoopOthers_lt x i)
  rw [sum_erase_stagePayoff]
  unfold stagePayoff
  cases hx : x i
  · simp only [Bool.false_eq_true, ↓reduceIte, sub_zero]
    rw [hD]
    field_simp
    ring
  · simp only [↓reduceIte]
    rw [hC]
    field_simp
    ring

section Enforcement

variable {a b : ℕ → ℝ} {p : Bool → ℕ → ℝ} {l s φ : ℝ}

/- Summed over the first `N` rounds, the zero-determinant identity reads
`φ (s A_i - (∑_{k ≠ i} A_k) / (n - 1) + N (1 - s) l) = q(N) - q(0)`, where
`A_k = N · meanPayoff a b σ N k` and `q(t)` is the probability that `i` cooperates in round
`t`. -/
theorem IsZeroDeterminant.mul_meanPayoff_eq (hn : 2 ≤ n) (hp : IsZeroDeterminant n a b p l s φ)
    {i : Fin n} (σ : Fin n → Strategy n) (hσ : IsMemoryOne i p (σ i)) (N : ℕ) :
    φ * (s * (N * meanPayoff a b σ N i) -
        (∑ k ∈ univ.erase i, N * meanPayoff a b σ N k) / ((n : ℝ) - 1) + N * ((1 - s) * l)) =
      coopProb σ N i - coopProb σ 0 i := by
  have hmean (k : Fin n) : (N : ℝ) * meanPayoff a b σ N k =
      ∑ t ∈ range N, ∑ x, outcomeDist σ t x * stagePayoff a b x k := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [meanPayoff]
    · rw [meanPayoff, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hN.ne'), one_mul]
  have hround (t : ℕ) : ∑ x, outcomeDist σ t x *
      (p (x i) (numCoopOthers x i) - if x i = true then 1 else 0) =
      φ * (s * ∑ x, outcomeDist σ t x * stagePayoff a b x i -
        (∑ k ∈ univ.erase i, ∑ x, outcomeDist σ t x * stagePayoff a b x k) / ((n : ℝ) - 1) +
          (1 - s) * l) := by
    have hsplit (x : Fin n → Bool) : outcomeDist σ t x *
        (p (x i) (numCoopOthers x i) - if x i = true then 1 else 0) =
        φ * s * (outcomeDist σ t x * stagePayoff a b x i) -
          φ / ((n : ℝ) - 1) * (outcomeDist σ t x * ∑ k ∈ univ.erase i, stagePayoff a b x k) +
          φ * (1 - s) * l * outcomeDist σ t x := by
      rw [hp.sub_ite_eq hn]
      ring
    have hswap : ∑ x, outcomeDist σ t x * ∑ k ∈ univ.erase i, stagePayoff a b x k =
        ∑ k ∈ univ.erase i, ∑ x, outcomeDist σ t x * stagePayoff a b x k := by
      rw [sum_comm (s := univ.erase i) (t := univ)]
      exact sum_congr rfl fun x _ => mul_sum _ _ _
    rw [sum_congr rfl fun x _ => hsplit x, sum_add_distrib, sum_sub_distrib, ← mul_sum,
      ← mul_sum, ← mul_sum, hswap, sum_outcomeDist]
    ring
  have hsum (B : ℕ → Fin n → ℝ) : ∑ t ∈ range N, φ * (s * B t i -
      (∑ k ∈ univ.erase i, B t k) / ((n : ℝ) - 1) + (1 - s) * l) =
      φ * (s * ∑ t ∈ range N, B t i -
        (∑ k ∈ univ.erase i, ∑ t ∈ range N, B t k) / ((n : ℝ) - 1) + N * ((1 - s) * l)) := by
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_div,
      sum_comm (s := range N) (t := univ.erase i), sum_const, card_range, nsmul_eq_mul]
  simp only [hmean]
  rw [← sum_range_akin σ hσ N]
  simp only [hround]
  exact (hsum fun t k => ∑ x, outcomeDist σ t x * stagePayoff a b x k).symm

/- **The enforced payoff relation, with its rate.** Against any behaviour strategies of the
co-players, the mean payoffs over the first `N ≥ 1` rounds satisfy
`|π_{-i}(N) - (s π_i(N) + (1 - s) l)| ≤ 1 / (|φ| N)`. -/
theorem IsZeroDeterminant.abs_coplayer_sub_le (hn : 2 ≤ n) (hp : IsZeroDeterminant n a b p l s φ)
    {i : Fin n} (σ : Fin n → Strategy n) (hσ : IsMemoryOne i p (σ i)) {N : ℕ} (hN : 0 < N) :
    |(∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
        (s * meanPayoff a b σ N i + (1 - s) * l)| ≤ 1 / (|φ| * N) := by
  have hid := hp.mul_meanPayoff_eq hn σ hσ N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hφ : 0 < |φ| := abs_pos.2 hp.1
  have hq := coopProb_mem σ N i
  have hq0 := coopProb_mem σ 0 i
  have hΔ : |coopProb σ N i - coopProb σ 0 i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hq.1, hq.2, hq0.1, hq0.2]
  set D := (∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
    (s * meanPayoff a b σ N i + (1 - s) * l) with hD
  have hDeq : φ * N * D = -(coopProb σ N i - coopProb σ 0 i) := by
    rw [← hid, ← mul_sum, hD]
    ring
  have habs : |D| * (|φ| * N) = |coopProb σ N i - coopProb σ 0 i| := by
    rw [← abs_neg (coopProb σ N i - coopProb σ 0 i), ← hDeq, abs_mul, abs_mul,
      abs_of_pos hN']
    ring
  rw [le_div_iff₀ (mul_pos hφ hN'), habs]
  exact hΔ

/- **The enforced payoff relation for long-run payoffs.** If every player's mean payoff converges,
the limits satisfy `π_{-i} = s π_i + (1 - s) l`. -/
theorem IsZeroDeterminant.coplayer_eq_of_tendsto (hn : 2 ≤ n)
    (hp : IsZeroDeterminant n a b p l s φ) {i : Fin n} (σ : Fin n → Strategy n)
    (hσ : IsMemoryOne i p (σ i)) {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) :
    (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) = s * π i + (1 - s) * l := by
  have hlim : Tendsto (fun N => (∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
      (s * meanPayoff a b σ N i + (1 - s) * l)) atTop
      (𝓝 ((∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) - (s * π i + (1 - s) * l))) :=
    ((tendsto_finsetSum _ fun k _ => hπ k).div_const _).sub
      (((hπ i).const_mul s).add_const _)
  have hzero : Tendsto (fun N => (∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
      (s * meanPayoff a b σ N i + (1 - s) * l)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun N : ℕ => 1 / (|φ| * (N : ℝ))) atTop (𝓝 0) := by
      have h := tendsto_const_div_atTop_nhds_zero_nat (1 / |φ|)
      simpa only [div_div] using h
    have hev : ∀ᶠ N in atTop,
        ‖(∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
          (s * meanPayoff a b σ N i + (1 - s) * l)‖ ≤ 1 / (|φ| * (N : ℝ)) := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      rw [Real.norm_eq_abs]
      exact hp.abs_coplayer_sub_le hn σ hσ hN
    exact squeeze_zero_norm' hev hbound
  have := tendsto_nhds_unique hlim hzero
  linarith

/- **Equal baselines.** If every player uses a zero-determinant strategy with the same baseline
`l` and slope `s`, where `s ≠ 1` and `(n - 1) s ≠ -1`, and every player's mean payoff converges,
then every limit is `l`. -/
theorem IsZeroDeterminant.eq_baseline_of_tendsto (hn : 2 ≤ n) (hs₁ : s ≠ 1)
    (hs₂ : ((n : ℝ) - 1) * s ≠ -1) {p : Fin n → Bool → ℕ → ℝ} {φ : Fin n → ℝ}
    (hp : ∀ k, IsZeroDeterminant n a b (p k) l s (φ k)) (σ : Fin n → Strategy n)
    (hσ : ∀ k, IsMemoryOne k (p k) (σ k)) {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) (k : Fin n) :
    π k = l := by
  have hn1 := sub_one_ne_zero hn
  set S := ∑ m, π m with hS
  have hrel (m : Fin n) : S - π m = ((n : ℝ) - 1) * (s * π m + (1 - s) * l) := by
    have h := (hp m).coplayer_eq_of_tendsto hn σ (hσ m) hπ
    rw [div_eq_iff hn1] at h
    rw [hS, ← add_sum_erase _ _ (mem_univ m), h]
    ring
  have hsum : ∑ m, (S - π m) = ∑ m, ((n : ℝ) - 1) * (s * π m + (1 - s) * l) :=
    sum_congr rfl fun m _ => hrel m
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, sum_const, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ← hS] at hsum
  have hSl : S = n * l := by
    have h0 : ((n : ℝ) - 1) * (1 - s) * (S - n * l) = 0 := by linear_combination hsum
    have h1 : ((n : ℝ) - 1) * (1 - s) ≠ 0 := mul_ne_zero hn1 (sub_ne_zero.2 (Ne.symm hs₁))
    have := (mul_eq_zero.1 h0).resolve_left h1
    linarith
  have h2 : (1 + ((n : ℝ) - 1) * s) * (π k - l) = 0 := by
    linear_combination -(hrel k) + hSl
  have h3 : 1 + ((n : ℝ) - 1) * s ≠ 0 := by
    intro h
    exact hs₂ (by linarith)
  have := (mul_eq_zero.1 h2).resolve_left h3
  linarith

end Enforcement

/-! ### The linear public goods game -/

section PublicGoods

variable {r c : ℝ}

/- Proportional Tit-for-Tat `p_{C,j} = p_{D,j} = j / (n - 1)` is a zero-determinant strategy of
the linear public goods game with slope `1`, convergence factor `1 / c` and any baseline. -/
theorem isZeroDeterminant_proportionalTitForTat (hn : 2 ≤ n) (hc : c ≠ 0) (l : ℝ) :
    IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c)
      (fun _ j => (j : ℝ) / ((n : ℝ) - 1)) l 1 (1 / c) := by
  have hn1 := sub_one_ne_zero hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  refine ⟨one_div_ne_zero hc, fun j _ => ⟨?_, ?_⟩⟩
  · simp only [publicGoodsA, publicGoodsB]
    push_cast
    field_simp
    ring
  · rcases j with _ | j
    · simp
    · simp only [publicGoodsA, publicGoodsB, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/- The slope `((n - 1) r - n) / ((n - 1) r)` of ALLD and ALLC in the linear public goods
game. -/
private theorem one_sub_slope (hn : 2 ≤ n) (hr : r ≠ 0) :
    1 - (((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r) = n / (((n : ℝ) - 1) * r) := by
  have hn1 := sub_one_ne_zero hn
  field_simp
  ring

/- ALLD is a zero-determinant strategy of the linear public goods game with baseline `0`, slope
`((n - 1) r - n) / ((n - 1) r)` and convergence factor `(n - 1) r / (c n (r - 1))`. -/
theorem isZeroDeterminant_allD (hn : 2 ≤ n) (hc : c ≠ 0) (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) :
    IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 0) 0
      ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
      (((n : ℝ) - 1) * r / (c * n * (r - 1))) := by
  have hn1 := sub_one_ne_zero hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr₁
  refine ⟨div_ne_zero (mul_ne_zero hn1 hr₀) (mul_ne_zero (mul_ne_zero hc hn0) hr1),
    fun j _ => ⟨?_, ?_⟩⟩
  · rw [one_sub_slope hn hr₀]
    simp only [publicGoodsA, publicGoodsB]
    push_cast
    field_simp
    ring
  · rw [one_sub_slope hn hr₀]
    rcases j with _ | j
    · simp [publicGoodsB]
    · simp only [publicGoodsA, publicGoodsB, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/- ALLC is a zero-determinant strategy of the linear public goods game with baseline `r c - c`,
slope `((n - 1) r - n) / ((n - 1) r)` and convergence factor `(n - 1) r / (c n (r - 1))`. -/
theorem isZeroDeterminant_allC (hn : 2 ≤ n) (hc : c ≠ 0) (hr₀ : r ≠ 0) (hr₁ : r ≠ 1) :
    IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 1) (r * c - c)
      ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
      (((n : ℝ) - 1) * r / (c * n * (r - 1))) := by
  have hn1 := sub_one_ne_zero hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.2 hr₁
  refine ⟨div_ne_zero (mul_ne_zero hn1 hr₀) (mul_ne_zero (mul_ne_zero hc hn0) hr1),
    fun j _ => ⟨?_, ?_⟩⟩
  · rw [one_sub_slope hn hr₀]
    simp only [publicGoodsA, publicGoodsB]
    push_cast
    field_simp
    ring
  · rw [one_sub_slope hn hr₀]
    rcases j with _ | j
    · simp only [publicGoodsA, publicGoodsB]
      push_cast
      field_simp
      ring
    · simp only [publicGoodsA, publicGoodsB, Nat.add_sub_cancel]
      push_cast
      field_simp
      ring

/- The players' total long-run payoff in the linear public goods game lies in
`[0, n (r - 1) c]`. -/
private theorem sum_limit_mem (hc : 0 < c) (hr : 1 < r) (σ : Fin n → Strategy n)
    {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k)
      atTop (𝓝 (π k))) :
    ∑ k, π k ∈ Set.Icc 0 (n * ((r - 1) * c)) := by
  have hlim := tendsto_finsetSum univ fun k (_ : k ∈ univ) => hπ k
  exact isClosed_Icc.mem_of_tendsto hlim (Eventually.of_forall fun N =>
    sum_meanPayoff_publicGoods_mem σ hc.le hr.le N)

/- **Extortionate strategies.** In the linear public goods game with `c > 0` and `r > 1`, a
player using a zero-determinant strategy with baseline `0` and slope `0 < s < 1` earns at least
her co-players' average long-run payoff, whatever they do. -/
theorem IsZeroDeterminant.coplayer_le_of_extortionate (hn : 2 ≤ n) (hc : 0 < c) (hr : 1 < r)
    {p : Bool → ℕ → ℝ} {s φ : ℝ}
    (hp : IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p 0 s φ)
    (hs₀ : 0 < s) (hs₁ : s < 1) {i : Fin n} (σ : Fin n → Strategy n) (hσ : IsMemoryOne i p (σ i))
    {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k)
      atTop (𝓝 (π k))) :
    (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) ≤ π i := by
  have hn1 := sub_one_ne_zero hn
  have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrel := hp.coplayer_eq_of_tendsto hn σ hσ hπ
  simp only [mul_zero, add_zero] at hrel
  have htot := (sum_limit_mem hc hr σ hπ).1
  rw [← add_sum_erase _ _ (mem_univ i)] at htot
  have hsum : ∑ k ∈ univ.erase i, π k = ((n : ℝ) - 1) * (s * π i) := by
    rw [div_eq_iff hn1] at hrel
    rw [hrel]
    ring
  rw [hsum] at htot
  have hk : 0 < 1 + ((n : ℝ) - 1) * s := by nlinarith
  have hpos : 0 ≤ π i := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) hk
    linarith
  rw [hrel]
  nlinarith

/- **Generous strategies.** In the linear public goods game with `c > 0` and `r > 1`, a player
using a zero-determinant strategy with baseline `r c - c` and slope `0 < s < 1` earns at most
her co-players' average long-run payoff, whatever they do. -/
theorem IsZeroDeterminant.le_coplayer_of_generous (hn : 2 ≤ n) (hc : 0 < c) (hr : 1 < r)
    {p : Bool → ℕ → ℝ} {s φ : ℝ}
    (hp : IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p (r * c - c) s φ)
    (hs₀ : 0 < s) (hs₁ : s < 1) {i : Fin n} (σ : Fin n → Strategy n) (hσ : IsMemoryOne i p (σ i))
    {π : Fin n → ℝ}
    (hπ : ∀ k, Tendsto (fun N => meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k)
      atTop (𝓝 (π k))) :
    π i ≤ (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) := by
  have hn1 := sub_one_ne_zero hn
  have hn1' : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hrel := hp.coplayer_eq_of_tendsto hn σ hσ hπ
  have htot := (sum_limit_mem hc hr σ hπ).2
  rw [← add_sum_erase _ _ (mem_univ i)] at htot
  have hsum : ∑ k ∈ univ.erase i, π k =
      ((n : ℝ) - 1) * (s * π i + (1 - s) * (r * c - c)) := by
    rw [div_eq_iff hn1] at hrel
    rw [hrel]
    ring
  rw [hsum] at htot
  have hk : 0 < 1 + ((n : ℝ) - 1) * s := by nlinarith
  have hle : π i ≤ r * c - c := by
    by_contra h
    have := mul_pos (sub_pos.2 (not_le.1 h)) hk
    nlinarith
  rw [hrel]
  nlinarith

end PublicGoods

/-- **Zero-determinant strategies in multiplayer social dilemmas.** Let `n ≥ 2` players play the
iterated game with stage payoffs `a j` for a cooperator and `b j` for a defector when `j`
co-players cooperate, and write `π_k(N)` for player `k`'s mean payoff over the first `N` rounds
(`meanPayoff`) and `π_{-i}(N) = (∑_{k ≠ i} π_k(N)) / (n - 1)`.

1. If `p` is a zero-determinant strategy with baseline `l`, slope `s` and convergence factor `φ`
  (`IsZeroDeterminant`), player `i` uses it (`IsMemoryOne`) and the other players use any
  behaviour strategies, then `|π_{-i}(N) - (s π_i(N) + (1 - s) l)| ≤ 1 / (|φ| N)` for every
  `N ≥ 1`; and if every `π_k(N)` converges to some `π_k`, then
  `(∑_{k ≠ i} π_k) / (n - 1) = s π_i + (1 - s) l`.
2. If every player `k` uses a zero-determinant strategy with the same baseline `l` and slope
  `s`, where `s ≠ 1` and `(n - 1) s ≠ -1`, and every `π_k(N)` converges to some `π_k`, then
  every `π_k` is `l`.
3. In the linear public goods game, `a j = r c (j + 1) / n - c` and `b j = r c j / n` with
  `c > 0` and `r > 1`: the payoffs form a social dilemma (`IsSocialDilemma`); proportional
  Tit-for-Tat, `p_{C,j} = p_{D,j} = j / (n - 1)`, is a zero-determinant strategy with slope `1`,
  convergence factor `1 / c` and any baseline, and if player `i` uses it and every `π_k(N)`
  converges to some `π_k`, then `(∑_{k ≠ i} π_k) / (n - 1) = π_i`; under the same convergence,
  a player using a zero-determinant strategy with baseline `0` and slope `0 < s < 1` has
  `π_i ≥ (∑_{k ≠ i} π_k) / (n - 1)`, and one using a zero-determinant strategy with baseline
  `r c - c` and slope `0 < s < 1` has `π_i ≤ (∑_{k ≠ i} π_k) / (n - 1)`; and ALLD (all
  entries `0`) and ALLC (all entries `1`) are zero-determinant strategies with slope
  `((n - 1) r - n) / ((n - 1) r)`, convergence factor `(n - 1) r / (c n (r - 1))` and baselines
  `0` and `r c - c`.

Source: C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, J. Theor. Biol. 374 (2015), 115–124,
Section 2.2, Eqs. (1)–(2) and Table 2; C. Hilbe, B. Wu, A. Traulsen and M. A. Nowak, Proc. Natl.
Acad. Sci. USA 111 (2014), 16425–16430, Eqs. 1–5 and 7. -/
theorem zeroDeterminant_payoff_relations (hn : 2 ≤ n) :
    (∀ (a b : ℕ → ℝ) (p : Bool → ℕ → ℝ) (l s φ : ℝ), IsZeroDeterminant n a b p l s φ →
      ∀ (i : Fin n) (σ : Fin n → Strategy n), IsMemoryOne i p (σ i) →
        (∀ N : ℕ, 0 < N →
          |(∑ k ∈ univ.erase i, meanPayoff a b σ N k) / ((n : ℝ) - 1) -
            (s * meanPayoff a b σ N i + (1 - s) * l)| ≤ 1 / (|φ| * N)) ∧
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) →
          (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) = s * π i + (1 - s) * l) ∧
    (∀ (a b : ℕ → ℝ) (p : Fin n → Bool → ℕ → ℝ) (l s : ℝ) (φ : Fin n → ℝ), s ≠ 1 →
      ((n : ℝ) - 1) * s ≠ -1 → (∀ k, IsZeroDeterminant n a b (p k) l s (φ k)) →
      ∀ σ : Fin n → Strategy n, (∀ k, IsMemoryOne k (p k) (σ k)) →
      ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N => meanPayoff a b σ N k) atTop (𝓝 (π k))) →
        ∀ k, π k = l) ∧
    ∀ r c : ℝ, 0 < c → 1 < r →
      IsSocialDilemma n (publicGoodsA n r c) (publicGoodsB n r c) ∧
      (∀ l, IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c)
        (fun _ j => (j : ℝ) / ((n : ℝ) - 1)) l 1 (1 / c)) ∧
      (∀ (i : Fin n) (σ : Fin n → Strategy n),
        IsMemoryOne i (fun _ j => (j : ℝ) / ((n : ℝ) - 1)) (σ i) →
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N =>
          meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k) atTop (𝓝 (π k))) →
          (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) = π i) ∧
      (∀ (p : Bool → ℕ → ℝ) (s φ : ℝ),
        IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p 0 s φ → 0 < s → s < 1 →
        ∀ (i : Fin n) (σ : Fin n → Strategy n), IsMemoryOne i p (σ i) →
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N =>
          meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k) atTop (𝓝 (π k))) →
          (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1) ≤ π i) ∧
      (∀ (p : Bool → ℕ → ℝ) (s φ : ℝ),
        IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) p (r * c - c) s φ →
        0 < s → s < 1 →
        ∀ (i : Fin n) (σ : Fin n → Strategy n), IsMemoryOne i p (σ i) →
        ∀ π : Fin n → ℝ, (∀ k, Tendsto (fun N =>
          meanPayoff (publicGoodsA n r c) (publicGoodsB n r c) σ N k) atTop (𝓝 (π k))) →
          π i ≤ (∑ k ∈ univ.erase i, π k) / ((n : ℝ) - 1)) ∧
      IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 0) 0
        ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
        (((n : ℝ) - 1) * r / (c * n * (r - 1))) ∧
      IsZeroDeterminant n (publicGoodsA n r c) (publicGoodsB n r c) (fun _ _ => 1) (r * c - c)
        ((((n : ℝ) - 1) * r - n) / (((n : ℝ) - 1) * r))
        (((n : ℝ) - 1) * r / (c * n * (r - 1))) := by
  refine ⟨fun a b p l s φ hp i σ hσ =>
      ⟨fun N hN => hp.abs_coplayer_sub_le hn σ hσ hN, fun π hπ =>
        hp.coplayer_eq_of_tendsto hn σ hσ hπ⟩,
    fun a b p l s φ hs₁ hs₂ hp σ hσ π hπ k => IsZeroDeterminant.eq_baseline_of_tendsto hn hs₁ hs₂
      hp σ hσ hπ k,
    fun r c hc hr => ⟨isSocialDilemma_publicGoods (by omega) hc hr,
      fun l => isZeroDeterminant_proportionalTitForTat hn hc.ne' l, fun i σ hσ π hπ => ?_,
      fun p s φ hp hs₀ hs₁ i σ hσ π hπ => hp.coplayer_le_of_extortionate hn hc hr hs₀ hs₁ σ hσ hπ,
      fun p s φ hp hs₀ hs₁ i σ hσ π hπ => hp.le_coplayer_of_generous hn hc hr hs₀ hs₁ σ hσ hπ,
      isZeroDeterminant_allD hn hc.ne' (by linarith) hr.ne',
      isZeroDeterminant_allC hn hc.ne' (by linarith) hr.ne'⟩⟩
  have h := (isZeroDeterminant_proportionalTitForTat hn hc.ne' 0).coplayer_eq_of_tendsto
    hn σ hσ hπ
  simpa using h

end Domains.Biology.Ecology.MultiplayerZeroDeterminantStrategy
