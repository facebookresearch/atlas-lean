/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

/-!
# How sampling the two other firms changes a purification decision

Each of two opponents either purifies or does not. A third firm pays one unit to purify and all
three incur a further cost of three when fewer than two purify. A shared marginal purification
rate does not specify the firm's best response unless the sampling law is also specified.
-/

@[expose] public noncomputable section

open Convexity Finset

namespace MathlibExt.GameTheory.PurificationThreshold

/-- **Expected savings from purification against two sampled firms.** The input is a probability
law over the four ordered opponent choices: neither purifies, only the second purifies, only the
first purifies, or both purify. The firm compares its expected cost when polluting to its expected
cost when purifying, so positive savings favor purification. No independence of the draws is
assumed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.3.2, pp. 82–85, gives the costs, and Exercise 4.15,
pp. 96–97, asks about population sampling. The general joint law is used here. -/
def saving (q : StdSimplex ℝ (Fin 4)) : ℝ :=
  ∑ i, q.weights i * (![3, 3, 3, 0] i - ![4, 1, 1, 1] i)

private theorem split_formula (q : StdSimplex ℝ (Fin 4)) :
    saving q = 3 * (q.weights 1 + q.weights 2) - 1 := by
  have h := q.total_of_fintype; rw [Fin.sum_univ_four] at h
  simp [saving, Fin.sum_univ_four]; linarith

private def makeLaw {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : a + b + c + d = 1) : StdSimplex ℝ (Fin 4) :=
  StdSimplex.ofWeights ![a, b, c, d] (by intro i; fin_cases i <;> assumption)
    (by simpa [Fin.sum_univ_four] using h)

/-- **Exact range of savings under any dependence with a common marginal.** Suppose both
other firms purify with marginal probability $p\in[0,1]$. A number $s$ is the expected cost
saved by purifying for some joint law with those marginals exactly when
$-1\le s\le6\min(p,1-p)-1$. In fact the two marginals and the savings determine that joint
law uniquely. Thus equal marginal rates do not in general determine a unique best response.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.15, pp. 96–97, asks for a response threshold
when sampling two firms, using the product probabilities in §4.3. The sharp range over joint
laws without independence and uniqueness at a specified saving are proved here. -/
theorem coupling_range (p s : ℝ) :
    (∃! q : StdSimplex ℝ (Fin 4), q.weights 2 + q.weights 3 = p ∧
      q.weights 1 + q.weights 3 = p ∧ saving q = s) ↔ -1 ≤ s ∧ s ≤ 6 * min p (1 - p) - 1 := by
  constructor
  · rintro ⟨q, ⟨h₁, h₂, h₃⟩, _⟩
    have sum := q.total_of_fintype; rw [Fin.sum_univ_four] at sum
    rw [split_formula] at h₃
    have pos (i : Fin 4) : 0 ≤ q.weights i := StdSimplex.weights_nonneg i
    constructor
    · linarith [pos 1, pos 2]
    · rcases min_cases p (1 - p) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith [pos 0, pos 3]
  · rintro ⟨lo, hi⟩
    let t := (s + 1) / 6
    have t0 : 0 ≤ t := by dsimp [t]; linarith
    have t1 : t ≤ p := by dsimp [t]; linarith [min_le_left p (1 - p)]
    have t2 : t ≤ 1 - p := by dsimp [t]; linarith [min_le_right p (1 - p)]
    let q := makeLaw (a := 1 - p - t) (b := t) (c := t) (d := p - t)
      (by linarith) t0 t0 (by linarith) (by ring)
    have weights (i : Fin 4) : q.weights i = ![1 - p - t, t, t, p - t] i := by simp [q, makeLaw]
    refine ⟨q, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [weights, weights]; simp
    · rw [weights, weights]; simp
    · rw [split_formula, weights, weights]; simp [t]; ring
    · rintro r ⟨h₁, h₂, h₃⟩; rw [split_formula] at h₃
      have sr := r.total_of_fintype; rw [Fin.sum_univ_four] at sr
      ext i; rw [weights]; fin_cases i <;> simp [t] <;> linarith

/-- **Observable and attainable savings at a fixed population share.** Given a joint law of
the two firms with the same purification probability $p$, its savings always lie between
$-1$ and $6\min(p,1-p)-1$. Some joint law with those marginals favors purifying strictly
exactly for $1/6<p<5/6$. For any marginal probability, perfectly agreeing opponents make
polluting strictly preferable, so a common marginal alone never guarantees strict purification.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.15, pp. 96–97, asks about two sampled firms using
the independent-draw threshold. The existence and worst-case statements across all dependence
structures with fixed marginals are proved here. -/
theorem possible_strict (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    let marg := fun q : StdSimplex ℝ (Fin 4) => q.weights 2 + q.weights 3 = p ∧
      q.weights 1 + q.weights 3 = p
    (∀ q, marg q → -1 ≤ saving q ∧ saving q ≤ 6 * min p (1 - p) - 1) ∧
      ((∃ q, marg q ∧ 0 < saving q) ↔ 1 / 6 < p ∧ p < 5 / 6) ∧
      ∃ q, marg q ∧ saving q = -1 := by
  intro marg
  have bound (q : StdSimplex ℝ (Fin 4)) (h : marg q) :
      -1 ≤ saving q ∧ saving q ≤ 6 * min p (1 - p) - 1 := by
    obtain ⟨h₁, h₂⟩ := h
    have sum := q.total_of_fintype; rw [Fin.sum_univ_four] at sum
    have pos (i : Fin 4) : 0 ≤ q.weights i := StdSimplex.weights_nonneg i
    rw [split_formula]; constructor
    · linarith [pos 1, pos 2]
    · rcases min_cases p (1 - p) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith [pos 0, pos 3]
  have attain (s : ℝ) (h : -1 ≤ s ∧ s ≤ 6 * min p (1 - p) - 1) : ∃ q, marg q ∧ saving q = s := by
    obtain ⟨q, ⟨h₁, h₂, h₃⟩, _⟩ := (coupling_range p s).2 h; exact ⟨q, ⟨h₁, h₂⟩, h₃⟩
  refine ⟨bound, ⟨?_, ?_⟩, attain (-1) ⟨le_rfl, ?_⟩⟩
  · rintro ⟨q, hq, hs⟩; have := (bound q hq).2
    constructor <;> linarith [min_le_left p (1 - p), min_le_right p (1 - p)]
  · rintro ⟨h₁, h₂⟩
    have z : 1 / 6 < min p (1 - p) := lt_min h₁ (by linarith)
    obtain ⟨q, h, hs⟩ := attain _ ⟨by linarith, le_rfl⟩
    exact ⟨q, h, by linarith⟩
  · have z : 0 ≤ min p (1 - p) := le_min hp.1 (sub_nonneg.mpr hp.2); linarith

/-- **Best response to independent population draws.** When the two opponents purify
independently with common probability $p\in[0,1]$, the third firm saves $6p(1-p)-1$ in
expected cost by purifying. Its best response is strictly purification inside the interval
$|p-1/2|<\sqrt{3}/6$, strictly pollution outside the closed interval, and indifference at
the endpoints.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.15, pp. 96–97, asks for the two strict comparisons;
Example 4.3.2 and equations (4.2)–(4.4), pp. 82–85, supply the cost model and indifference
calculation. The exact saving and equality statement are verified here. -/
theorem independent_threshold (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q : StdSimplex ℝ (Fin 4),
      (∀ i, q.weights i = ![(1 - p) ^ 2, p * (1 - p), p * (1 - p), p ^ 2] i) ∧
      saving q = 6 * p * (1 - p) - 1 ∧
      (0 < saving q ↔ |p - 1 / 2| < Real.sqrt 3 / 6) ∧
      (saving q < 0 ↔ Real.sqrt 3 / 6 < |p - 1 / 2|) ∧
      (saving q = 0 ↔ |p - 1 / 2| = Real.sqrt 3 / 6) := by
  have hp' := sub_nonneg.mpr hp.2
  let q := makeLaw (a := (1 - p) ^ 2) (b := p * (1 - p)) (c := p * (1 - p)) (d := p ^ 2)
    (sq_nonneg _) (mul_nonneg hp.1 hp') (mul_nonneg hp.1 hp') (sq_nonneg _) (by ring)
  have w (i : Fin 4) : q.weights i = ![(1 - p) ^ 2, p * (1 - p), p * (1 - p), p ^ 2] i := by
    simp [q, makeLaw]
  have e : saving q = 6 * p * (1 - p) - 1 := by rw [split_formula, w, w]; simp; ring
  refine ⟨q, w, e, ?_⟩
  have absn := abs_nonneg (p - 1 / 2); have sq := sq_abs (p - 1 / 2)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hr : 0 ≤ Real.sqrt 3 / 6 := by positivity
  constructor
  · rw [← sq_lt_sq₀ absn hr, e]; constructor <;> intro h <;> nlinarith
  constructor
  · rw [← sq_lt_sq₀ hr absn, e]; constructor <;> intro h <;> nlinarith
  · rw [← sq_eq_sq₀ absn hr, e]; constructor <;> intro h <;> nlinarith

/-- **Finite population correction for sampling two distinct firms.** Consider $N≥2$ firms,
of which $k$ purify. When an ordered pair of distinct firms is chosen uniformly, the third
firm's expected savings from purification are $6k(N-k)/(N(N-1))-1$. This exceeds the
independent-draw saving at marginal $k/N$ by $6k(N-k)/(N^2(N-1))$, so the two sampling
models can give different strict best responses at the same proportion.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.15, pp. 96–97, uses the population proportion
in the product-draw threshold. The ordered sampling model without replacement, exact finite
correction, and comparison with independent draws are proved here. -/
theorem without_replacement {N : ℕ} (hN : 2 ≤ N) (S : Finset (Fin N)) :
    let Ω := (univ : Finset (Fin N)).offDiag
    let s := (∑ e ∈ Ω, if ¬(e.1 ∈ S ↔ e.2 ∈ S) then (2 : ℝ) else -1) / Ω.card
    let k := (S.card : ℝ)
    let n := (N : ℝ)
    s = 6 * k * (n - k) / (n * (n - 1)) - 1 ∧
      s - (6 * (k / n) * (1 - k / n) - 1) = 6 * k * (n - k) / (n ^ 2 * (n - 1)) := by
  classical
  intro Ω s k n
  let D := Ω.filter (fun e => ¬(e.1 ∈ S ↔ e.2 ∈ S))
  have decomp : D = (S ×ˢ Sᶜ) ∪ (Sᶜ ×ˢ S) := by
    ext ⟨x, y⟩; simp only [D, Ω, mem_filter, mem_offDiag, mem_univ, true_and,
      mem_union, mem_product, mem_compl]; by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> aesop
  have disj : Disjoint (S ×ˢ Sᶜ) (Sᶜ ×ˢ S) := by
    apply disjoint_left.mpr; intro e h h'; exact (mem_compl.mp (mem_product.mp h').1)
      (mem_product.mp h).1
  have sizes : S.card ≤ N := by simpa using card_le_univ S
  have den : (Ω.card : ℝ) = n * (n - 1) := by
    have h : N ≤ N * N := Nat.le_mul_self N
    simp only [Ω, offDiag_card, card_univ, Fintype.card_fin, Nat.cast_sub h, Nat.cast_mul, n]; ring
  have cnt : (D.card : ℝ) = 2 * k * (n - k) := by
    rw [decomp, card_union_of_disjoint disj, card_product, card_product, card_compl,
      Fintype.card_fin]
    push_cast [sizes]; dsimp [k, n]; ring
  have total : (∑ e ∈ Ω, if ¬(e.1 ∈ S ↔ e.2 ∈ S) then (2 : ℝ) else -1) =
      3 * D.card - Ω.card := by
    have term (e : Fin N × Fin N) : (if ¬(e.1 ∈ S ↔ e.2 ∈ S) then (2 : ℝ) else -1) =
        (if ¬(e.1 ∈ S ↔ e.2 ∈ S) then (3 : ℝ) else 0) - 1 := by split <;> norm_num [*]
    simp_rw [term]; rw [sum_sub_distrib]; simp [D, sum_ite, mul_comm]
  have hn : 1 < n := by dsimp [n]; exact_mod_cast (show 1 < N by omega)
  have hpos : 0 < n := by linarith
  have hdiff : 0 < n - 1 := by linarith
  dsimp only [s]; rw [total, cnt, den]; constructor <;> field_simp <;> ring

end MathlibExt.GameTheory.PurificationThreshold
