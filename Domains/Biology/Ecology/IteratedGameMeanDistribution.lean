/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.ZeroDeterminantStrategyDotProductEqDivPdDet
public import MathlibExt.Analysis.SpecificLimits.DiscountedSum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.Matrix

/-!
# Mean distributions of the iterated prisoner's dilemma

Two players repeat a game in which each either cooperates (`C`) or defects (`D`). The outcome of a
round is indexed `0 = CC`, `1 = CD`, `2 = DC`, `3 = DD`, with player I's action first, as in the
zero-determinant modules (`markovMatrix`, `payoffX`, `payoffY`). A behaviour strategy
(`Strategy`) gives, after every history of earlier outcomes read from the player's own side, a
probability of cooperating: player II reads player I's history with `CD` and `DC` exchanged, so
that the same strategy can be used by either player. Two strategies determine the distribution
`v(t)` of the outcome of round `t` (`outcomeDist`) and, for a real `δ`, the normalized discounted
sum `v = (1 - δ) ∑ₜ δᵗ v(t)` (`discountedDist`), the discounted mean distribution when
`0 ≤ δ < 1`.

A memory-one strategy `(p; p₀)` (`memoryOne`, with `IsStrategy p`) cooperates first with
probability `p₀` and afterwards with probability `p a`, where `a` is the previous outcome. Whatever
the co-player does, the discounted mean distribution satisfies `(δ p - g₀) · v = -(1 - δ) p₀` with
`g₀ = (1, 1, 0, 0)` and `0 ≤ δ < 1`, and every limit `v'` of the Cesàro means of `v(t)` satisfies
`(p - g₀) · v' = 0`; here `δ p - g₀ = pTilde (δ • p)` and `p - g₀ = pTilde p`. For two memory-one
strategies, `v(t + 1) = v(t) M(p, q)` with the Markov matrix `M(p, q) = markovMatrix p q`.

## References

* C. Hilbe, A. Traulsen and K. Sigmund, "Partners or rivals? Strategies for the iterated
  prisoner's dilemma", Games and Economic Behavior 92 (2015), 41–52, Section 2: Definition 1,
  Eqs. (3)–(8) and Lemma 1. https://doi.org/10.1016/j.geb.2015.05.005
-/

@[expose] public section

namespace Domains.Biology.Ecology.IteratedGameMeanDistribution

open Finset Filter Matrix Topology
open WantedExt.Biology.Ecology.ZeroDeterminantStrategyWanted

/-- **Behaviour strategy in the iterated prisoner's dilemma.** A strategy gives, for every round
`t` and every history `h = (a₀, …, a_{t-1})` of the outcomes of the earlier rounds, the probability
`coop t h ∈ [0, 1]` of cooperating in round `t`. Outcomes are indexed `0 = CC`, `1 = CD`,
`2 = DC`, `3 = DD`, with the strategy's own action first.

Source: C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52,
Section 2. -/
structure Strategy where
  /-- The probability of cooperating in round `t` after the history `h`. -/
  coop : (t : ℕ) → (Fin t → Fin 4) → ℝ
  /-- Every cooperation probability lies in `[0, 1]`. -/
  coop_mem : ∀ t h, coop t h ∈ Set.Icc (0 : ℝ) 1

/- A vector of four entries in `[0, 1]` is a memory-one strategy. -/
theorem isStrategy_vecCons {a b c d : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hd : d ∈ Set.Icc (0 : ℝ) 1) : IsStrategy ![a, b, c, d] := by
  intro i
  fin_cases i
  exacts [ha, hb, hc, hd]

/-- **Memory-one strategy in the iterated prisoner's dilemma.** For `p = (p_CC, p_CD, p_DC, p_DD)`
with entries in `[0, 1]` (`IsStrategy p`) and `p₀ ∈ [0, 1]`, `memoryOne p p₀` is the strategy
that cooperates in round `0` with probability `p₀` and in round `t + 1` with probability `p a`,
where `a` is the outcome of round `t`, own action first.

Source: C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52,
Definition 1. -/
def memoryOne (p : Fin 4 → ℝ) (p₀ : ℝ)
    -- For a vector and an initial probability written with the literals `0` and `1`, these two
    -- proofs are found automatically.
    (hp : IsStrategy p := by
      apply isStrategy_vecCons <;>
        first | exact Set.left_mem_Icc.2 zero_le_one | exact Set.right_mem_Icc.2 zero_le_one)
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1 := by
      first | exact Set.left_mem_Icc.2 zero_le_one | exact Set.right_mem_Icc.2 zero_le_one) :
    Strategy where
  coop t h := match t, h with
    | 0, _ => p₀
    | t + 1, h => p (h (Fin.last t))
  coop_mem t h := match t, h with
    | 0, _ => hp₀
    | t + 1, h => hp (h (Fin.last t))

/- The weight of outcome `o` in round `t` after the history `h`, read from player I's side, when
player I uses `σ` and player II uses `τ`: the players act independently, and player II reads the
history with `CD` and `DC` exchanged. -/
def stepProb (σ τ : Strategy) (t : ℕ) (h : Fin t → Fin 4) (o : Fin 4) : ℝ :=
  (if o = 0 ∨ o = 1 then σ.coop t h else 1 - σ.coop t h) *
    (if o = 0 ∨ o = 2 then τ.coop t (Equiv.swap 1 2 ∘ h) else 1 - τ.coop t (Equiv.swap 1 2 ∘ h))

/- The weight of the history `h` of the first `t` rounds: the product of the weights of its
outcomes. -/
def histProb (σ τ : Strategy) : (t : ℕ) → (Fin t → Fin 4) → ℝ
  | 0, _ => 1
  | t + 1, h => histProb σ τ t (Fin.init h) * stepProb σ τ t (Fin.init h) (h (Fin.last t))

/-- **Round outcome distribution of the iterated prisoner's dilemma.** When player I uses `σ` and
player II uses `τ`, `outcomeDist σ τ t o` is the sum, over the histories `h` of the first `t`
rounds, of the weight of `h` times the weight of outcome `o` in round `t` after `h`. In each round
both players act independently: player I cooperates with probability `σ.coop t h` and player II
with probability `τ.coop t h'`, where `h'` is `h` with `CD` and `DC` exchanged; the weight of a
history is the product of the weights of its outcomes. Outcomes are seen from player I's side.

Source: C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52,
Eq. (3). -/
def outcomeDist (σ τ : Strategy) (t : ℕ) (o : Fin 4) : ℝ :=
  ∑ h : Fin t → Fin 4, histProb σ τ t h * stepProb σ τ t h o

/-- **Normalized discounted sum of the round distributions of the iterated prisoner's dilemma.**
For strategies `σ` of player I and `τ` of player II and a real `δ`,
`discountedDist σ τ δ o = (1 - δ) ∑' t, δ ^ t · outcomeDist σ τ t o`, written with the discounted
value `discountedValue`; `∑'` is Mathlib's sum, which is `0` for a family that is not summable.
For `0 ≤ δ < 1` this is what Hilbe, Traulsen and Sigmund call the (Abelian) mean distribution.

Source: C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52,
Eq. (5). -/
noncomputable def discountedDist (σ τ : Strategy) (δ : ℝ) (o : Fin 4) : ℝ :=
  (1 - δ) * MathlibExt.DiscountedSum.discountedValue δ fun t => outcomeDist σ τ t o

/-- **Nice strategy in the iterated prisoner's dilemma.** A strategy is nice when it is never the
first to defect: after every history in which both players cooperated in every round, the empty
history included, it cooperates with probability `1`.

Source: C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52,
Definition 2. -/
def IsNice (σ : Strategy) : Prop :=
  ∀ t (h : Fin t → Fin 4), (∀ i, h i = 0) → σ.coop t h = 1

/- The discounted mean, with the discounted value unfolded. -/
theorem discountedDist_apply (σ τ : Strategy) (δ : ℝ) (o : Fin 4) :
    discountedDist σ τ δ o = (1 - δ) * ∑' t, δ ^ t * outcomeDist σ τ t o := rfl

/-! ### Memory-one strategies -/

section MemoryOne

variable {p : Fin 4 → ℝ} {p₀ : ℝ} (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)

/- A memory-one strategy cooperates first with probability `p₀`. -/
theorem memoryOne_coop_zero (h : Fin 0 → Fin 4) : (memoryOne p p₀ hp hp₀).coop 0 h = p₀ := rfl

/- After the first round, a memory-one strategy reacts to the previous outcome. -/
theorem memoryOne_coop_succ (t : ℕ) (h : Fin (t + 1) → Fin 4) :
    (memoryOne p p₀ hp hp₀).coop (t + 1) h = p (h (Fin.last t)) := rfl

/- A memory-one strategy is nice exactly when `p₀ = p_CC = 1`. -/
theorem isNice_memoryOne_iff : IsNice (memoryOne p p₀ hp hp₀) ↔ p₀ = 1 ∧ p 0 = 1 := by
  constructor
  · intro h
    exact ⟨h 0 Fin.elim0 (fun i => i.elim0), h 1 (fun _ => 0) (fun _ => rfl)⟩
  · rintro ⟨h₀, hCC⟩ t h hh
    cases t with
    | zero => exact h₀
    | succ t => simpa [memoryOne_coop_succ, hh] using hCC

end MemoryOne

/-! ### The play of two strategies -/

section Play

variable (σ τ : Strategy)

private theorem sum_snoc {M : Type*} [AddCommMonoid M] (t : ℕ) (f : (Fin (t + 1) → Fin 4) → M) :
    ∑ h, f h = ∑ h : Fin t → Fin 4, ∑ o, f (Fin.snoc h o) := by
  rw [← (Fin.snocEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

theorem stepProb_nonneg (t : ℕ) (h : Fin t → Fin 4) (o : Fin 4) : 0 ≤ stepProb σ τ t h o := by
  have hσ := σ.coop_mem t h
  have hτ := τ.coop_mem t (Equiv.swap 1 2 ∘ h)
  unfold stepProb
  apply mul_nonneg <;> split_ifs <;> linarith [hσ.1, hσ.2, hτ.1, hτ.2]

theorem sum_stepProb (t : ℕ) (h : Fin t → Fin 4) : ∑ o, stepProb σ τ t h o = 1 := by
  simp [stepProb, Fin.sum_univ_four]
  ring

/- Summing over player II's action gives player I's cooperation probability. -/
theorem stepProb_zero_add_one (t : ℕ) (h : Fin t → Fin 4) :
    stepProb σ τ t h 0 + stepProb σ τ t h 1 = σ.coop t h := by
  simp [stepProb]
  ring

theorem histProb_zero (h : Fin 0 → Fin 4) : histProb σ τ 0 h = 1 := rfl

theorem histProb_snoc (t : ℕ) (h : Fin t → Fin 4) (o : Fin 4) :
    histProb σ τ (t + 1) (Fin.snoc h o) = histProb σ τ t h * stepProb σ τ t h o := by
  simp [histProb]

theorem histProb_nonneg : ∀ (t : ℕ) (h : Fin t → Fin 4), 0 ≤ histProb σ τ t h
  | 0, _ => zero_le_one
  | t + 1, _ => mul_nonneg (histProb_nonneg t _) (stepProb_nonneg σ τ t _ _)

theorem sum_histProb : ∀ t : ℕ, ∑ h : Fin t → Fin 4, histProb σ τ t h = 1
  | 0 => by simp [histProb_zero]
  | t + 1 => by
    rw [sum_snoc]
    simp only [histProb_snoc, ← Finset.mul_sum, sum_stepProb, mul_one]
    exact sum_histProb t

theorem outcomeDist_nonneg (t : ℕ) (o : Fin 4) : 0 ≤ outcomeDist σ τ t o :=
  Finset.sum_nonneg fun h _ => mul_nonneg (histProb_nonneg σ τ t h) (stepProb_nonneg σ τ t h o)

theorem sum_outcomeDist (t : ℕ) : ∑ o, outcomeDist σ τ t o = 1 := by
  unfold outcomeDist
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_stepProb, mul_one]
  exact sum_histProb σ τ t

theorem outcomeDist_le_one (t : ℕ) (o : Fin 4) : outcomeDist σ τ t o ≤ 1 := by
  rw [← sum_outcomeDist σ τ t]
  exact Finset.single_le_sum (fun o _ => outcomeDist_nonneg σ τ t o) (Finset.mem_univ o)

/- Round `t + 1` is reached through a history of `t` rounds followed by one more outcome. -/
theorem outcomeDist_succ (t : ℕ) (o : Fin 4) :
    outcomeDist σ τ (t + 1) o = ∑ h : Fin t → Fin 4, ∑ a, histProb σ τ t h * stepProb σ τ t h a *
      stepProb σ τ (t + 1) (Fin.snoc h a) o := by
  unfold outcomeDist
  rw [sum_snoc]
  simp only [histProb_snoc]

/- Player I cooperates in round `t` with the mean of its cooperation probabilities. -/
theorem outcomeDist_zero_add_one (t : ℕ) :
    outcomeDist σ τ t 0 + outcomeDist σ τ t 1 =
      ∑ h : Fin t → Fin 4, histProb σ τ t h * σ.coop t h := by
  simp only [outcomeDist, ← Finset.sum_add_distrib, ← mul_add, stepProb_zero_add_one]

end Play

/-! ### Exchanging the players -/

section Swap

variable (σ τ : Strategy)

private theorem swap_zero : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide

private theorem swap_or_iff (o : Fin 4) :
    (Equiv.swap (1 : Fin 4) 2 o = 0 ∨ Equiv.swap (1 : Fin 4) 2 o = 1) ↔ (o = 0 ∨ o = 2) := by
  fin_cases o <;> decide

private theorem swap_or_iff' (o : Fin 4) :
    (Equiv.swap (1 : Fin 4) 2 o = 0 ∨ Equiv.swap (1 : Fin 4) 2 o = 2) ↔ (o = 0 ∨ o = 1) := by
  fin_cases o <;> decide

theorem stepProb_swap (t : ℕ) (h : Fin t → Fin 4) (o : Fin 4) :
    stepProb τ σ t h o = stepProb σ τ t (Equiv.swap 1 2 ∘ h) (Equiv.swap 1 2 o) := by
  have hh : Equiv.swap (1 : Fin 4) 2 ∘ (Equiv.swap (1 : Fin 4) 2 ∘ h) = h := by
    ext i
    simp
  simp only [stepProb, swap_or_iff, swap_or_iff', hh]
  ring

theorem histProb_swap : ∀ (t : ℕ) (h : Fin t → Fin 4),
    histProb τ σ t h = histProb σ τ t (Equiv.swap 1 2 ∘ h)
  | 0, _ => rfl
  | t + 1, h => by
    rw [histProb, histProb, histProb_swap t, stepProb_swap]
    rfl

theorem outcomeDist_swap (t : ℕ) (o : Fin 4) :
    outcomeDist τ σ t o = outcomeDist σ τ t (Equiv.swap 1 2 o) := by
  unfold outcomeDist
  exact Fintype.sum_equiv ((Equiv.refl (Fin t)).arrowCongr (Equiv.swap 1 2)) _ _ fun h => by
    rw [histProb_swap, stepProb_swap]
    rfl

theorem discountedDist_swap (δ : ℝ) (o : Fin 4) :
    discountedDist τ σ δ o = discountedDist σ τ δ (Equiv.swap 1 2 o) := by
  simp only [discountedDist_apply, outcomeDist_swap σ τ]

end Swap

/-! ### Discounting -/

section Discounting

variable (σ τ : Strategy) {δ : ℝ}

theorem summable_outcomeDist (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (o : Fin 4) :
    Summable fun t => δ ^ t * outcomeDist σ τ t o :=
  MathlibExt.DiscountedSum.summable_discounted hδ₀ hδ₁ fun t =>
    abs_le.2 ⟨by linarith [outcomeDist_nonneg σ τ t o], outcomeDist_le_one σ τ t o⟩

theorem discountedDist_nonneg (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (o : Fin 4) :
    0 ≤ discountedDist σ τ δ o :=
  mul_nonneg (by linarith) (tsum_nonneg fun t => mul_nonneg (pow_nonneg hδ₀ t)
    (outcomeDist_nonneg σ τ t o))

theorem sum_discountedDist (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) : ∑ o, discountedDist σ τ δ o = 1 := by
  simp only [discountedDist_apply]
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum fun o _ => summable_outcomeDist σ τ hδ₀ hδ₁ o]
  simp only [← Finset.mul_sum, sum_outcomeDist, mul_one, tsum_geometric_of_lt_one hδ₀ hδ₁]
  field_simp [show (1 - δ) ≠ 0 by linarith]

/- When both players are nice, every round ends in mutual cooperation. -/
theorem histProb_of_isNice {σ τ : Strategy} (hσ : IsNice σ) (hτ : IsNice τ) :
    ∀ (t : ℕ) (h : Fin t → Fin 4), histProb σ τ t h = if ∀ i, h i = 0 then 1 else 0
  | 0, h => by simp [histProb_zero]
  | t + 1, h => by
    rw [histProb, histProb_of_isNice hσ hτ t]
    by_cases hi : ∀ i, Fin.init h i = 0
    · have h1 : σ.coop t (Fin.init h) = 1 := hσ t _ hi
      have h2 : τ.coop t (Equiv.swap 1 2 ∘ Fin.init h) = 1 :=
        hτ t _ fun i => by simp [hi i, swap_zero]
      have hall : (∀ i, h i = 0) ↔ h (Fin.last t) = 0 := by
        refine ⟨fun hh => hh _, fun hl i => ?_⟩
        refine Fin.lastCases hl (fun j => ?_) i
        exact hi j
      simp only [hi, implies_true, ite_true, one_mul, hall, stepProb, h1, h2]
      generalize h (Fin.last t) = a
      fin_cases a <;> simp
    · have hall : ¬ ∀ i, h i = 0 := fun hh => hi fun i => hh _
      simp only [hi, hall, ite_false, zero_mul]

theorem outcomeDist_of_isNice {σ τ : Strategy} (hσ : IsNice σ) (hτ : IsNice τ) (t : ℕ)
    (o : Fin 4) : outcomeDist σ τ t o = if o = 0 then 1 else 0 := by
  unfold outcomeDist
  simp only [histProb_of_isNice hσ hτ, ite_mul, one_mul, zero_mul]
  have hsum : ∀ h : Fin t → Fin 4, (∀ i, h i = 0) ↔ h = 0 := fun h => by
    simp [funext_iff]
  simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : σ.coop t 0 = 1 := hσ t 0 fun _ => rfl
  have h2 : τ.coop t (Equiv.swap 1 2 ∘ (0 : Fin t → Fin 4)) = 1 :=
    hτ t _ fun _ => by simp [swap_zero]
  simp only [stepProb, h1, h2]
  fin_cases o <;> simp

theorem discountedDist_of_isNice {σ τ : Strategy} (hσ : IsNice σ) (hτ : IsNice τ)
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (o : Fin 4) :
    discountedDist σ τ δ o = if o = 0 then 1 else 0 := by
  simp only [discountedDist_apply]
  simp only [outcomeDist_of_isNice hσ hτ]
  split_ifs
  · simp only [mul_one, tsum_geometric_of_lt_one hδ₀ hδ₁]
    field_simp [show (1 - δ) ≠ 0 by linarith]
  · simp

/- The dot product of a vector with the discounted mean distribution is the discounted mean of
its dot products with the round distributions (Hilbe, Traulsen and Sigmund 2015, Eq. (4)). -/
theorem dotProduct_discountedDist (σ τ : Strategy) (c : Fin 4 → ℝ) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ₁ : δ < 1) :
    c ⬝ᵥ discountedDist σ τ δ = (1 - δ) * ∑' t, δ ^ t * (c ⬝ᵥ outcomeDist σ τ t) := by
  have hs : ∀ o ∈ (Finset.univ : Finset (Fin 4)),
      Summable fun t => c o * (δ ^ t * outcomeDist σ τ t o) :=
    fun o _ => (summable_outcomeDist σ τ hδ₀ hδ₁ o).mul_left (c o)
  calc c ⬝ᵥ discountedDist σ τ δ = (1 - δ) * ∑ o, ∑' t, c o * (δ ^ t * outcomeDist σ τ t o) := by
        simp only [dotProduct, discountedDist_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Summable.tsum_mul_left _ (summable_outcomeDist σ τ hδ₀ hδ₁ o)]
        ring
    _ = (1 - δ) * ∑' t, ∑ o, c o * (δ ^ t * outcomeDist σ τ t o) := by
        rw [Summable.tsum_finsetSum hs]
    _ = (1 - δ) * ∑' t, δ ^ t * (c ⬝ᵥ outcomeDist σ τ t) := by
        congr 1
        refine tsum_congr fun t => ?_
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => ?_
        ring

end Discounting

/-! ### The memory-one identity -/

section Identity

variable {p : Fin 4 → ℝ} {p₀ : ℝ} (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
  (τ : Strategy)

/- Player I's memory-one strategy cooperates in round `0` with probability `p₀`. -/
theorem memoryOne_cooperation_zero :
    outcomeDist (memoryOne p p₀ hp hp₀) τ 0 0 + outcomeDist (memoryOne p p₀ hp hp₀) τ 0 1 =
      p₀ := by
  rw [outcomeDist_zero_add_one]
  simp [histProb_zero, memoryOne_coop_zero]

/- In round `t + 1` it cooperates with probability `p · v(t)`. -/
theorem memoryOne_cooperation_succ (t : ℕ) :
    outcomeDist (memoryOne p p₀ hp hp₀) τ (t + 1) 0 +
      outcomeDist (memoryOne p p₀ hp hp₀) τ (t + 1) 1 =
      ∑ a, p a * outcomeDist (memoryOne p p₀ hp hp₀) τ t a := by
  rw [outcomeDist_zero_add_one, sum_snoc]
  simp only [histProb_snoc, memoryOne_coop_succ, Fin.snoc_last, outcomeDist, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/- The one-round form of the identity: `(δ p - g₀) · v(t) = δ q(t + 1) - q(t)`, where `q(t)` is
the probability that player I cooperates in round `t`. -/
private theorem pTilde_smul_dotProduct_outcomeDist (δ : ℝ) (t : ℕ) :
    pTilde (δ • p) ⬝ᵥ outcomeDist (memoryOne p p₀ hp hp₀) τ t =
      δ * (outcomeDist (memoryOne p p₀ hp hp₀) τ (t + 1) 0 +
        outcomeDist (memoryOne p p₀ hp hp₀) τ (t + 1) 1) -
      (outcomeDist (memoryOne p p₀ hp hp₀) τ t 0 +
        outcomeDist (memoryOne p p₀ hp hp₀) τ t 1) := by
  rw [memoryOne_cooperation_succ]
  simp [dotProduct, Fin.sum_univ_four, pTilde]
  ring

/- A discounted sum telescopes: for `0 ≤ q ≤ 1`,
`(1 - δ) ∑ₜ δᵗ (δ q(t + 1) - q(t)) = -(1 - δ) q(0)`. -/
private theorem tsum_telescope {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) {q : ℕ → ℝ}
    (hq₀ : ∀ t, 0 ≤ q t) (hq₁ : ∀ t, q t ≤ 1) :
    (1 - δ) * ∑' t, δ ^ t * (δ * q (t + 1) - q t) = -(1 - δ) * q 0 := by
  have hsq : Summable fun t => δ ^ t * q t :=
    MathlibExt.DiscountedSum.summable_discounted hδ₀ hδ₁ fun t =>
      abs_le.2 ⟨by linarith [hq₀ t], hq₁ t⟩
  have hsq' : Summable fun t => δ ^ (t + 1) * q (t + 1) := (summable_nat_add_iff 1).2 hsq
  have hstep : ∀ t, δ ^ t * (δ * q (t + 1) - q t) = δ ^ (t + 1) * q (t + 1) - δ ^ t * q t :=
    fun t => by ring
  rw [tsum_congr hstep, Summable.tsum_sub hsq' hsq, hsq.tsum_eq_zero_add]
  simp only [pow_zero, one_mul]
  ring

private theorem cooperation_mem (t : ℕ) :
    0 ≤ outcomeDist (memoryOne p p₀ hp hp₀) τ t 0 + outcomeDist (memoryOne p p₀ hp hp₀) τ t 1 ∧
      outcomeDist (memoryOne p p₀ hp hp₀) τ t 0 +
        outcomeDist (memoryOne p p₀ hp hp₀) τ t 1 ≤ 1 := by
  have h := sum_outcomeDist (memoryOne p p₀ hp hp₀) τ t
  simp only [Fin.sum_univ_four] at h
  have := outcomeDist_nonneg (memoryOne p p₀ hp hp₀) τ t
  constructor <;> linarith [this 0, this 1, this 2, this 3]

/- **Memory-one identity, discounted.** If player I uses the memory-one strategy `(p; p₀)` and
player II any strategy, then for `0 ≤ δ < 1` the discounted mean distribution `v` satisfies
`(δ p - g₀) · v = -(1 - δ) p₀`, with `g₀ = (1, 1, 0, 0)`; in the zero-determinant notation,
`δ p - g₀ = pTilde (δ • p)` (Hilbe, Traulsen and Sigmund 2015, Lemma 1 (i)). -/
theorem pTilde_smul_dotProduct_discountedDist {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    pTilde (δ • p) ⬝ᵥ discountedDist (memoryOne p p₀ hp hp₀) τ δ = -(1 - δ) * p₀ := by
  rw [dotProduct_discountedDist _ _ _ hδ₀ hδ₁,
    tsum_congr fun t => by rw [pTilde_smul_dotProduct_outcomeDist hp hp₀ τ δ t],
    tsum_telescope hδ₀ hδ₁ (fun t => (cooperation_mem hp hp₀ τ t).1)
      (fun t => (cooperation_mem hp hp₀ τ t).2),
    memoryOne_cooperation_zero hp hp₀ τ]

/- **Memory-one identity, undiscounted.** If player I uses the memory-one strategy `(p; p₀)` and
player II any strategy, and the Cesàro means `(n + 1)⁻¹ ∑_{t ≤ n} v(t)` of the round distributions
converge to `v`, then `(p - g₀) · v = 0`, with `g₀ = (1, 1, 0, 0)` and `p - g₀ = pTilde p`
(Hilbe, Traulsen and Sigmund 2015, Lemma 1 (ii)). -/
theorem pTilde_dotProduct_eq_zero_of_tendsto {v : Fin 4 → ℝ}
    (hv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ •
      ∑ t ∈ range (n + 1), outcomeDist (memoryOne p p₀ hp hp₀) τ t) atTop (𝓝 v)) :
    pTilde p ⬝ᵥ v = 0 := by
  set q : ℕ → ℝ := fun t =>
    outcomeDist (memoryOne p p₀ hp hp₀) τ t 0 + outcomeDist (memoryOne p p₀ hp hp₀) τ t 1 with hq
  have hstep : ∀ t, pTilde p ⬝ᵥ outcomeDist (memoryOne p p₀ hp hp₀) τ t = q (t + 1) - q t := by
    intro t
    have := pTilde_smul_dotProduct_outcomeDist hp hp₀ τ 1 t
    rw [one_smul, one_mul] at this
    exact this
  have hmean : ∀ n : ℕ, pTilde p ⬝ᵥ (((n : ℝ) + 1)⁻¹ •
      ∑ t ∈ range (n + 1), outcomeDist (memoryOne p p₀ hp hp₀) τ t) =
      ((n : ℝ) + 1)⁻¹ * (q (n + 1) - q 0) := by
    intro n
    rw [dotProduct_smul, dotProduct_sum, smul_eq_mul]
    simp only [hstep]
    rw [Finset.sum_range_sub]
  have hlim : Tendsto (fun n : ℕ => pTilde p ⬝ᵥ (((n : ℝ) + 1)⁻¹ •
      ∑ t ∈ range (n + 1), outcomeDist (memoryOne p p₀ hp hp₀) τ t)) atTop
      (𝓝 (pTilde p ⬝ᵥ v)) :=
    ((continuous_const.dotProduct continuous_id).tendsto v).comp hv
  have hzero : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (q (n + 1) - q 0)) atTop (𝓝 0) := by
    have hup := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlow := hup.neg
    rw [neg_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n => ?_) (fun n => ?_) <;>
    · have h₁ := cooperation_mem hp hp₀ τ (n + 1)
      have h₀ := cooperation_mem hp hp₀ τ 0
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hinv : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 hpos
      simp only [hq, one_div]
      nlinarith [h₁.1, h₁.2, h₀.1, h₀.2]
  simp only [hmean] at hlim
  exact tendsto_nhds_unique hlim hzero

end Identity

/-! ### Two memory-one strategies -/

section Markov

variable {p q : Fin 4 → ℝ} {p₀ q₀ : ℝ} (hp : IsStrategy p) (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1)
  (hq : IsStrategy q) (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1)

/- Player II's memory-one vector read in player I's outcome order is `yView q`. -/
private theorem yView_apply_eq (q : Fin 4 → ℝ) (a : Fin 4) : yView q a = q (Equiv.swap 1 2 a) := by
  fin_cases a <;> rfl

/- The first round of two memory-one strategies:
`v(0) = (p₀ q₀, p₀ (1 - q₀), (1 - p₀) q₀, (1 - p₀) (1 - q₀))`. -/
theorem outcomeDist_memoryOne_zero :
    outcomeDist (memoryOne p p₀ hp hp₀) (memoryOne q q₀ hq hq₀) 0 =
      ![p₀ * q₀, p₀ * (1 - q₀), (1 - p₀) * q₀, (1 - p₀) * (1 - q₀)] := by
  ext o
  fin_cases o <;> simp [outcomeDist, histProb_zero, stepProb, memoryOne_coop_zero]

/- Two memory-one strategies play the Markov chain of the zero-determinant modules:
`v(t + 1) = v(t) M(p, q)` with `M(p, q) = markovMatrix p q` (Hilbe, Traulsen and Sigmund 2015,
Eqs. (7)–(8)). -/
theorem outcomeDist_memoryOne_succ (t : ℕ) :
    outcomeDist (memoryOne p p₀ hp hp₀) (memoryOne q q₀ hq hq₀) (t + 1) =
      outcomeDist (memoryOne p p₀ hp hp₀) (memoryOne q q₀ hq hq₀) t ᵥ* markovMatrix p q := by
  ext o
  have hstep : ∀ (h : Fin t → Fin 4) (a : Fin 4),
      stepProb (memoryOne p p₀ hp hp₀) (memoryOne q q₀ hq hq₀) (t + 1) (Fin.snoc h a) o =
        markovMatrix p q a o := by
    intro h a
    simp only [stepProb, memoryOne_coop_succ, Function.comp_apply, Fin.snoc_last, markovMatrix,
      Matrix.of_apply, yView_apply_eq]
  rw [outcomeDist_succ]
  simp only [hstep, vecMul, dotProduct, outcomeDist, Finset.sum_mul]
  exact Finset.sum_comm

end Markov

end Domains.Biology.Ecology.IteratedGameMeanDistribution
