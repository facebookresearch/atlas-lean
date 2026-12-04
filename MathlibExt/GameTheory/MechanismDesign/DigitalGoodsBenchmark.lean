/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Digital-goods benchmarks: prior-free and prior-independent approximation

A seller of a digital good (unlimited supply, zero marginal cost) faces bidders `ι` with bids
`b : ι → ℝ`. Posting one price `p` to everybody sells to every bidder with `p ≤ b j` (a bid equal
to the price buys) and earns `p` times that number (`priceRevenue`).

* `benchmark k b` is the larger of `0` (the outside option of selling nothing) and the revenues
  of single posted prices that sell to at least `k` bidders, so it is `0` when fewer than `k`
  bidders exist or every such price yields negative revenue: `F = benchmark 1` and
  `F⁽²⁾ = benchmark 2` of Hartline and Karlin. `isGreatest_benchmark` proves that it is the
  greatest element of `{0}` together with the revenues of *all* real prices selling to at least
  `k` bidders, not only bid prices, and `priceRevenue_le_benchmark` is the comparison used for
  any single price. For the bids `(9, 4, 4)`, `F⁽²⁾ = 12` while the welfare is `17`.
* A *prior-free* `β`-approximation bounds a benchmark pointwise by `β` times the expected
  revenue of a mechanism (`IsPriorFreeApprox`). A benchmark is *normalized* for a family of
  priors and a class of mechanisms if under each prior its expectation is at least the expected
  revenue of every mechanism in the class (`IsNormalized`, Hartline–Johnsen–Li Definition 4).
  A *prior-independent* `β`-approximation uses one mechanism for all priors in the family and
  satisfies `E_F[R'] ≤ β · E_F[R]` for every mechanism `R'` in the class
  (`IsPriorIndependentApprox`). `IsPriorFreeApprox.isPriorIndependentApprox` is the transfer
  (Hartline–Johnsen–Li Proposition 1, after Hartline and Roughgarden 2008) for finitely supported
  priors.
* `benchmark_one_isNormalized`: the benchmark `F` is normalized for every family of priors and
  the class of single posted prices. `benchmark_two_not_isNormalized` shows that `F⁽²⁾` is not,
  under a point mass on `(10, 0)`, so the hypothesis of the transfer is not automatic.
* The converse of the transfer fails: posting the price `1` is a prior-independent
  `1`-approximation for the point mass on `(1, 1)`
  (`priceRevenue_one_isPriorIndependentApprox_point_mass`), but it earns nothing on `(1/2, 1/2)`
  where `F⁽²⁾ = 1`, so it is no prior-free approximation of `F⁽²⁾` for any factor
  (`not_isPriorFreeApprox_priceRevenue_one`).

## References

* J. D. Hartline and A. R. Karlin, "Profit maximization in mechanism design", Chapter 13 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §13.4, Definitions 13.32–13.34.
* J. D. Hartline, A. Johnsen and Y. Li, "Benchmark design and prior-independent optimization",
  arXiv:2001.10157v2, §2, Definitions 2–4 and Proposition 1.
* J. D. Hartline and T. Roughgarden, "Optimal mechanism design and money burning", STOC 2008.
-/

@[expose] public section

namespace MathlibExt.GameTheory.MechanismDesign.DigitalGoods

open Finset

variable {ι : Type*} [Fintype ι]

/-- **Number of buyers at a posted price.** The number of bidders whose bid is at least `p`. -/
noncomputable def winners (b : ι → ℝ) (p : ℝ) : ℕ := by
  classical
  exact #(univ.filter fun j => p ≤ b j)

/-- **Revenue of a single posted price.** Every bidder with `p ≤ bⱼ` buys and pays `p`. -/
noncomputable def priceRevenue (b : ι → ℝ) (p : ℝ) : ℝ :=
  p * winners b p

/-- **Welfare.** The total value `∑ bⱼ` of giving everybody a copy. -/
def welfare (b : ι → ℝ) : ℝ :=
  ∑ j, b j

/-- The candidate revenues: `0` and the revenue of each bid as a price that sells to at least
`k` bidders. -/
noncomputable def candidates (k : ℕ) (b : ι → ℝ) : Finset ℝ := by
  classical
  exact insert 0 ((univ.filter fun i => k ≤ winners b (b i)).image fun i => priceRevenue b (b i))

/-- **The benchmark `F⁽ᵏ⁾`.** The larger of `0` (the outside option of selling nothing) and the
revenues `bᵢ · #{j | bᵢ ≤ bⱼ}` of bid prices that sell to at least `k` bidders. In particular,
this equals `0` when fewer than `k` bidders exist or every such price yields negative revenue. -/
noncomputable def benchmark (k : ℕ) (b : ι → ℝ) : ℝ :=
  (candidates k b).max' (by classical exact insert_nonempty _ _)

/-- **Optimal single-price revenue `F`.** The larger of `0` and the revenues of bid prices that
sell to at least one bidder (in particular `0` with no bidders or when all bids are negative). -/
noncomputable abbrev optimalPriceRevenue (b : ι → ℝ) : ℝ := benchmark 1 b

/-- **The benchmark `F⁽²⁾`.** The larger of `0` and the revenues of bid prices that sell to at
least two bidders (in particular `0` with fewer than two bidders or when every such price yields
negative revenue). -/
noncomputable abbrev F2 (b : ι → ℝ) : ℝ := benchmark 2 b

theorem winners_eq_sum (b : ι → ℝ) (p : ℝ) :
    (winners b p : ℝ) = ∑ j, if p ≤ b j then 1 else 0 := by
  classical
  unfold winners
  rw [card_filter]
  push_cast
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> rfl

theorem winners_le_card (b : ι → ℝ) (p : ℝ) : winners b p ≤ Fintype.card ι := by
  classical
  exact card_filter_le _ _

theorem winners_antitone (b : ι → ℝ) {p q : ℝ} (h : p ≤ q) : winners b q ≤ winners b p := by
  classical
  exact card_le_card fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact h.trans hj

theorem mem_candidates {k : ℕ} {b : ι → ℝ} {r : ℝ} :
    r ∈ candidates k b ↔ r = 0 ∨ ∃ i, k ≤ winners b (b i) ∧ priceRevenue b (b i) = r := by
  classical
  simp [candidates, eq_comm]

theorem zero_le_benchmark (k : ℕ) (b : ι → ℝ) : 0 ≤ benchmark k b :=
  le_max' _ _ (mem_candidates.mpr (Or.inl rfl))

/-- **Any price with at least `k` buyers earns at most `F⁽ᵏ⁾`.** The price may be any real
number, not only a bid. -/
theorem priceRevenue_le_benchmark {k : ℕ} (b : ι → ℝ) {p : ℝ} (hp : k ≤ winners b p) :
    priceRevenue b p ≤ benchmark k b := by
  classical
  let s := univ.filter fun j => p ≤ b j
  by_cases hs : s.Nonempty
  · obtain ⟨i, hi, hmin⟩ := s.exists_min_image b hs
    have hpi : p ≤ b i := (mem_filter.mp hi).2
    have hsame : winners b (b i) = winners b p := by
      unfold winners
      congr 1
      ext j
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => hpi.trans h, fun h => hmin j (by simp [s, h])⟩
    have hle : priceRevenue b p ≤ priceRevenue b (b i) := by
      unfold priceRevenue
      rw [hsame]
      exact mul_le_mul_of_nonneg_right hpi (Nat.cast_nonneg _)
    exact hle.trans (le_max' _ _ (mem_candidates.mpr (Or.inr ⟨i, hsame ▸ hp, rfl⟩)))
  · have h0 : winners b p = 0 := by
      unfold winners
      exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hs)
    simp only [priceRevenue, h0, Nat.cast_zero, mul_zero]
    exact zero_le_benchmark k b

/-- **`F⁽ᵏ⁾` is the optimal revenue of a single price with at least `k` buyers.** It is the
greatest element of `{0}` together with the revenues `p · #{j | p ≤ bⱼ}` of all real prices
`p` that sell to at least `k` bidders. -/
theorem isGreatest_benchmark (k : ℕ) (b : ι → ℝ) :
    IsGreatest ({0} ∪ {r | ∃ p, k ≤ winners b p ∧ r = priceRevenue b p}) (benchmark k b) := by
  refine ⟨?_, ?_⟩
  · rcases mem_candidates.mp (max'_mem (candidates k b) _) with h | ⟨i, hi, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨b i, hi, h.symm⟩
  · rintro r (hr | ⟨p, hp, rfl⟩)
    · rw [hr]
      exact zero_le_benchmark k b
    · exact priceRevenue_le_benchmark b hp

/-- **Computing the benchmark.** A nonnegative value that is `0` or the revenue of a bid with at
least `k` buyers, and that bounds all bid revenues with at least `k` buyers, is `F⁽ᵏ⁾`. -/
theorem benchmark_eq_of {k : ℕ} {b : ι → ℝ} {r : ℝ} (h0 : 0 ≤ r)
    (hub : ∀ i, k ≤ winners b (b i) → priceRevenue b (b i) ≤ r)
    (hmem : r = 0 ∨ ∃ i, k ≤ winners b (b i) ∧ priceRevenue b (b i) = r) :
    benchmark k b = r := by
  refine le_antisymm (max'_le _ _ _ fun c hc => ?_) (le_max' _ _ (mem_candidates.mpr hmem))
  rcases mem_candidates.mp hc with rfl | ⟨i, hi, rfl⟩
  · exact h0
  · exact hub i hi

theorem benchmark_antitone (b : ι → ℝ) {k l : ℕ} (h : k ≤ l) :
    benchmark l b ≤ benchmark k b := by
  rcases mem_candidates.mp (max'_mem (candidates l b) _) with h0 | ⟨i, hi, he⟩
  · change (candidates l b).max' _ ≤ _
    rw [h0]
    exact zero_le_benchmark k b
  · change (candidates l b).max' _ ≤ _
    rw [← he]
    exact priceRevenue_le_benchmark b (h.trans hi)

/-- **Fewer than `k` bidders: `F⁽ᵏ⁾ = 0`.** -/
theorem benchmark_eq_zero_of_card_lt {k : ℕ} (b : ι → ℝ) (h : Fintype.card ι < k) :
    benchmark k b = 0 :=
  benchmark_eq_of le_rfl (fun i hi => absurd (hi.trans (winners_le_card b (b i))) (not_le.mpr h))
    (Or.inl rfl)

/-- **`F⁽²⁾` with two bidders.** For nonnegative bids it is twice the lower bid. -/
theorem F2_fin_two {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : F2 ![x, y] = 2 * min x y := by
  have hw (p : ℝ) : (winners ![x, y] p : ℝ) =
      (if p ≤ x then 1 else 0) + (if p ≤ y then 1 else 0) := by
    rw [winners_eq_sum, Fin.sum_univ_two]
    rfl
  have hw2 (p : ℝ) : 2 ≤ winners ![x, y] p ↔ p ≤ x ∧ p ≤ y := by
    rw [← Nat.cast_le (α := ℝ), hw]
    by_cases h1 : p ≤ x <;> by_cases h2 : p ≤ y <;> norm_num [h1, h2]
  have hrev (p : ℝ) (h : p ≤ x ∧ p ≤ y) : priceRevenue ![x, y] p = 2 * p := by
    rw [priceRevenue, hw, ite_eq_left h.1, ite_eq_left h.2]
    ring
  have hmin : min x y ≤ x ∧ min x y ≤ y := ⟨min_le_left _ _, min_le_right _ _⟩
  apply benchmark_eq_of (by positivity)
  · intro i hi
    have h := (hw2 _).mp hi
    rw [hrev _ h]
    have : ![x, y] i ≤ min x y := le_min h.1 h.2
    linarith
  · right
    rcases le_total x y with hxy | hxy
    · refine ⟨0, (hw2 _).mpr ⟨le_rfl, hxy⟩, ?_⟩
      change priceRevenue ![x, y] x = _
      rw [hrev _ ⟨le_rfl, hxy⟩, min_eq_left hxy]
    · refine ⟨1, (hw2 _).mpr ⟨hxy, le_rfl⟩, ?_⟩
      change priceRevenue ![x, y] y = _
      rw [hrev _ ⟨hxy, le_rfl⟩, min_eq_right hxy]

/-! ## Prior-free and prior-independent approximation -/

/-- **A finitely supported prior** on profiles `Θ`: nonnegative weights vanishing outside a
finite support and summing to one on it. -/
structure FinitePrior (Θ : Type*) where
  /-- The support of the prior. -/
  support : Finset Θ
  /-- The probability of each profile. -/
  weight : Θ → ℝ
  /-- Probabilities are nonnegative. -/
  weight_nonneg : ∀ θ, 0 ≤ weight θ
  /-- Probabilities vanish outside the support. -/
  weight_eq_zero_of_notMem : ∀ θ, θ ∉ support → weight θ = 0
  /-- Probabilities on the support sum to one. -/
  sum_weight : ∑ θ ∈ support, weight θ = 1

namespace FinitePrior

variable {Θ : Type*}

/-- **Expectation** of `f` under the prior. -/
def expect (F : FinitePrior Θ) (f : Θ → ℝ) : ℝ :=
  ∑ θ ∈ F.support, F.weight θ * f θ

theorem expect_mono (F : FinitePrior Θ) {f g : Θ → ℝ} (h : ∀ θ ∈ F.support, f θ ≤ g θ) :
    F.expect f ≤ F.expect g :=
  sum_le_sum fun θ hθ => mul_le_mul_of_nonneg_left (h θ hθ) (F.weight_nonneg θ)

theorem expect_const_mul (F : FinitePrior Θ) (c : ℝ) (f : Θ → ℝ) :
    F.expect (fun θ => c * f θ) = c * F.expect f := by
  unfold expect
  rw [mul_sum]
  exact sum_congr rfl fun θ _ => by ring

/-- **Point mass** at a profile. -/
def pure [DecidableEq Θ] (θ₀ : Θ) : FinitePrior Θ where
  support := {θ₀}
  weight θ := if θ = θ₀ then 1 else 0
  weight_nonneg θ := by split_ifs <;> norm_num
  weight_eq_zero_of_notMem θ hθ := by
    simp only [mem_singleton] at hθ
    exact ite_eq_right hθ
  sum_weight := by simp

@[simp] theorem expect_pure [DecidableEq Θ] (θ₀ : Θ) (f : Θ → ℝ) :
    (pure θ₀).expect f = f θ₀ := by
  simp [expect, pure]

end FinitePrior

variable {Θ : Type*}

/-- **Prior-free approximation.** On every profile, the benchmark `B` is at most `β` times the
expected revenue `R` of the mechanism (internal randomness already averaged into `R`). -/
def IsPriorFreeApprox (β : ℝ) (B R : Θ → ℝ) : Prop :=
  ∀ θ, B θ ≤ β * R θ

/-- **Normalized benchmark** (Hartline–Johnsen–Li, Definition 4). For each prior `F` in the
family `𝓕`, the expected benchmark is at least the expected revenue of every mechanism in the
class `C`, that is, at least the optimum `OPT_F` over `C`. -/
def IsNormalized (B : Θ → ℝ) (C : Set (Θ → ℝ)) (𝓕 : Set (FinitePrior Θ)) : Prop :=
  ∀ F ∈ 𝓕, ∀ R' ∈ C, F.expect R' ≤ F.expect B

/-- **Prior-independent approximation.** The one mechanism `R`, used without knowing the prior,
satisfies `E_F[R'] ≤ β · E_F[R]` for every mechanism `R'` in `C` and every prior `F` in `𝓕`
(for `β > 0`, at least `1/β` of the expected revenue of every mechanism in `C`). -/
def IsPriorIndependentApprox (β : ℝ) (R : Θ → ℝ) (C : Set (Θ → ℝ))
    (𝓕 : Set (FinitePrior Θ)) : Prop :=
  ∀ F ∈ 𝓕, ∀ R' ∈ C, F.expect R' ≤ β * F.expect R

/-- **Normalized-benchmark transfer** (Hartline–Johnsen–Li, Proposition 1). A prior-free
`β`-approximation of a benchmark that is normalized for `𝓕` and `C` is a prior-independent
`β`-approximation for `𝓕` and `C` (holds for any real `β`, including `β = 0`). -/
theorem IsPriorFreeApprox.isPriorIndependentApprox {β : ℝ} {B R : Θ → ℝ}
    {C : Set (Θ → ℝ)} {𝓕 : Set (FinitePrior Θ)} (hpf : IsPriorFreeApprox β B R)
    (hn : IsNormalized B C 𝓕) : IsPriorIndependentApprox β R C 𝓕 := by
  intro F hF R' hR'
  calc F.expect R' ≤ F.expect B := hn F hF R' hR'
    _ ≤ F.expect fun θ => β * R θ := F.expect_mono fun θ _ => hpf θ
    _ = β * F.expect R := F.expect_const_mul β R

/-- **Single posted prices** as revenue functions on bid profiles. -/
noncomputable def postedPrices : Set ((ι → ℝ) → ℝ) :=
  Set.range fun p : ℝ => fun b => priceRevenue b p

/-- **`F` is normalized for single posted prices**, for every family of priors: it dominates
every posted-price revenue pointwise. -/
theorem benchmark_one_isNormalized (𝓕 : Set (FinitePrior (ι → ℝ))) :
    IsNormalized optimalPriceRevenue (postedPrices (ι := ι)) 𝓕 := by
  rintro F - _ ⟨p, rfl⟩
  refine F.expect_mono fun b _ => ?_
  by_cases hp : 1 ≤ winners b p
  · exact priceRevenue_le_benchmark b hp
  · have h0 : winners b p = 0 := by omega
    simp only [priceRevenue, h0, Nat.cast_zero, mul_zero]
    exact zero_le_benchmark 1 b

/-- **`F⁽²⁾` is not normalized for single posted prices.** Under the point mass on `(10, 0)`
the price `10` earns `10`, while `F⁽²⁾ = 0`. -/
theorem benchmark_two_not_isNormalized :
    ¬ IsNormalized F2 (postedPrices (ι := Fin 2)) {FinitePrior.pure ![10, 0]} := by
  intro h
  have h' := h _ rfl _ ⟨10, rfl⟩
  simp only [FinitePrior.expect_pure] at h'
  rw [F2_fin_two (by norm_num) le_rfl] at h'
  have hw : (winners ![(10 : ℝ), 0] 10 : ℝ) = 1 := by
    classical
    rw [winners_eq_sum, Fin.sum_univ_two]
    norm_num
  rw [priceRevenue, hw] at h'
  norm_num at h'

/-- **Optimality of a fixed price on a matching point mass.** Posting the price `1` is a
prior-independent `1`-approximation for the point mass on `(1, 1)` and the class of single
posted prices. -/
theorem priceRevenue_one_isPriorIndependentApprox_point_mass :
    IsPriorIndependentApprox 1 (fun b : Fin 2 → ℝ => priceRevenue b 1) postedPrices
      {FinitePrior.pure ![1, 1]} := by
  have hw (x y p : ℝ) : (winners ![x, y] p : ℝ) =
      (if p ≤ x then 1 else 0) + (if p ≤ y then 1 else 0) := by
    rw [winners_eq_sum, Fin.sum_univ_two]
    rfl
  rintro F rfl _ ⟨p, rfl⟩
  simp only [FinitePrior.expect_pure, one_mul]
  simp only [priceRevenue, hw]
  by_cases hp : p ≤ 1
  · simp only [hp, ite_true]
    norm_num
    linarith
  · simp [hp]

/-- **No prior-free approximation of `F⁽²⁾` from a fixed price.** For no factor `β` is posting
the price `1` a prior-free `β`-approximation of `F⁽²⁾`: on `(1/2, 1/2)` it sells nothing while
`F⁽²⁾ = 1`. Together with `priceRevenue_one_isPriorIndependentApprox_point_mass`, this shows the
converse of the normalized-benchmark transfer fails: a prior concentrated on an easy profile
does not see the hard one. -/
theorem not_isPriorFreeApprox_priceRevenue_one (β : ℝ) :
    ¬ IsPriorFreeApprox β F2 (fun b : Fin 2 → ℝ => priceRevenue b 1) := by
  have hw (x y p : ℝ) : (winners ![x, y] p : ℝ) =
      (if p ≤ x then 1 else 0) + (if p ≤ y then 1 else 0) := by
    rw [winners_eq_sum, Fin.sum_univ_two]
    rfl
  intro h
  have h' : F2 ![(1 / 2 : ℝ), 1 / 2] ≤ β * priceRevenue ![1 / 2, 1 / 2] 1 := h _
  rw [F2_fin_two (by norm_num) (by norm_num), priceRevenue, hw] at h'
  norm_num at h'

end MathlibExt.GameTheory.MechanismDesign.DigitalGoods
