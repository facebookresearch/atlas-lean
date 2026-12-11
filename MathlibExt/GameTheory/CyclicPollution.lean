/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.MixedNashSupport
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Opposite-pair equilibria in the four-firm cyclic game

Opposite positions face the same two neighboring actions. They need not choose the same
lottery. The equilibrium condition for nonalternating profiles constrains two products, not
four identical probabilities.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Example 4.3.9, p. 85, specifies the location-sensitive
game and notes its rotational symmetry. The independent-action equilibrium classification,
expected returns and probability comparisons below are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.CyclicPollution

open Convexity MixedNashExistence Set

/-- **Stage payoff in the four-firm cyclic pollution game.**
Label the four positions cyclically modulo four. Action zero is polluting and one is purifying.
Purification pays minus one. Polluting pays minus three exactly when both adjacent firms also
pollute, and zero otherwise. The opposite firm does not enter this player's payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.3.9, p. 85, gives the four players, their cyclic neighborhoods and
the costs. This function encodes that game using zero-based positions and actions. -/
def payoff (i : Fin 4) (s : Fin 4 → Fin 2) : ℝ :=
  if s i = 0 then (if s (i + 1) = 0 ∧ s (i + 3) = 0 then -3 else 0) else -1

private abbrev Mix := StdSimplex ℝ (Fin 2)
private abbrev p (σ : Fin 4 → Mix) (i : Fin 4) := (σ i).weights 0
private abbrev neighbors (σ : Fin 4 → Mix) (i : Fin 4) := p σ (i + 1) * p σ (i + 3)

private theorem four_sums (f : (Fin 4 → Fin 2) → ℝ) :
    ∑ s, f s = ∑ a, ∑ b, ∑ c, ∑ d, f ![a, b, c, d] := by
  let E : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Fin 4 → Fin 2) := {
    toFun := fun ⟨a, b, c, d⟩ => ![a, b, c, d]
    invFun := fun s => (s 0, s 1, s 2, s 3)
    left_inv := by rintro ⟨a, b, c, d⟩; rfl
    right_inv := by intro s; funext i; fin_cases i <;> rfl }
  rw [← E.sum_comp f]; simp only [Fintype.sum_prod_type]; rfl

private theorem sec (x : Mix) : x.weights 1 = 1 - x.weights 0 := by linarith [x.total_fin_two]

/-- **Expected cyclic payoff against independent opponent lotteries.**
In the four-firm cyclic game, write $p_i$ for the probability that position $i$ pollutes.
Under independent actions, player $i$ receives $-1+p_i(1-3p_{i+1}p_{i-1})$ in expectation.
Purifying costs one; polluting costs three only when both neighbors pollute. Thus the formula
is valid at pure as well as mixed profiles, with indices interpreted modulo four.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.3.9, p. 85, gives the local payoff rule. The product formula for
arbitrary independent, possibly different, lotteries is derived here. -/
theorem expected (σ : Fin 4 → StdSimplex ℝ (Fin 2)) (i : Fin 4) :
    expectedPayoff payoff σ i = -1 + (σ i).weights 0 *
      (1 - 3 * (σ (i + 1)).weights 0 * (σ (i + 3)).weights 0) := by
  fin_cases i <;> norm_num [expectedPayoff, four_sums, Fin.sum_univ_two, Fin.prod_univ_four,
    payoff, sec] <;> ring

/-- **Rotating the positions preserves the cyclic game payoffs.**
Shift all four player labels by $k$ modulo four, leaving the action names unchanged. In the
four-firm game a purifier pays one, and a polluter pays three only if both neighbors also
pollute. Evaluating player $i$ after shifting the input at $j$ to the old action at $j+k$
therefore yields the old payoff at $i+k$. The same equality holds in expectation for any
independent mixed profile. It does not require the four players to use identical lotteries.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.3.9, p. 85, describes pure rotation symmetry and the equal returns
from a common pure action against identical opponent mixtures. The mixed equality under every
rotation for arbitrary, possibly different, opponent lotteries is derived here. -/
theorem rotate_payoff (i k : Fin 4) (s : Fin 4 → Fin 2) (σ : Fin 4 → StdSimplex ℝ (Fin 2)) :
    payoff i (fun j => s (j + k)) = payoff (i + k) s ∧
    expectedPayoff payoff (fun j => σ (j + k)) i = expectedPayoff payoff σ (i + k) := by
  have h₁ : i + 1 + k = i + k + 1 := add_right_comm ..
  have h₃ : i + 3 + k = i + k + 3 := add_right_comm ..
  exact ⟨by simp only [payoff, h₁, h₃], by simp only [expected, h₁, h₃]⟩

private theorem response (σ : Fin 4 → Mix) : IsMixedNash payoff σ ↔ ∀ i,
    (neighbors σ i < 1 / 3 → p σ i = 1) ∧ (1 / 3 < neighbors σ i → p σ i = 0) := by
  have stay (i : Fin 4) (z : Mix) : expectedPayoff payoff (Function.update σ i z) i -
      expectedPayoff payoff σ i = (z.weights 0 - p σ i) * (1 - 3 * neighbors σ i) := by
    have h₁ : i + 1 ≠ i := by fin_cases i <;> decide
    have h₃ : i + 3 ≠ i := by fin_cases i <;> decide
    rw [expected, expected]; simp only [Function.update_self, Function.update_of_ne h₁,
      Function.update_of_ne h₃, p, neighbors]; ring
  constructor
  · intro H i; constructor
    · intro ht; by_contra hn; have he := stay i (.single 0); have h := H i (.single 0)
      simp only [StdSimplex.weights_single, Finsupp.single_eq_same] at he
      have hp := sub_pos.mpr (lt_of_le_of_ne ((σ i).weights_apply_le_one 0) hn)
      nlinarith only [he, h, mul_pos hp (show 0 < 1 - 3 * neighbors σ i by linarith)]
    · intro ht; by_contra hn; have he := stay i (.single 1); have h := H i (.single 1)
      norm_num [StdSimplex.weights_single, Finsupp.single_apply] at he
      have hw := lt_of_le_of_ne ((σ i).nonneg 0) (Ne.symm hn)
      nlinarith only [he, h, mul_pos hw (show 0 < 3 * neighbors σ i - 1 by linarith)]
  · intro H i z; apply sub_nonpos.mp; rw [stay]
    rcases lt_trichotomy (neighbors σ i) (1 / 3) with lt | eq | gt
    · rw [(H i).1 lt]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (z.weights_apply_le_one 0)) (by linarith)
    · rw [eq]; norm_num
    · rw [(H i).2 gt, sub_zero]; exact mul_nonpos_of_nonneg_of_nonpos (z.nonneg 0) (by linarith)

private def rule (x t : ℝ) := (t < 1 / 3 → x = 1) ∧ (1 / 3 < t → x = 0)

private theorem four_rules (σ : Fin 4 → Mix) : IsMixedNash payoff σ ↔
    rule (p σ 0) (p σ 1 * p σ 3) ∧ rule (p σ 1) (p σ 0 * p σ 2) ∧
    rule (p σ 2) (p σ 1 * p σ 3) ∧ rule (p σ 3) (p σ 0 * p σ 2) := by
  rw [response]; change (∀ i, rule (p σ i) (neighbors σ i)) ↔ _
  have en : neighbors σ = ![p σ 1 * p σ 3, p σ 0 * p σ 2, p σ 1 * p σ 3, p σ 0 * p σ 2] := by
    funext i; fin_cases i <;> norm_num [neighbors] <;> ring
  rw [en]; constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩ i; fin_cases i <;> assumption

private theorem solve (a b c d : ℝ) :
    rule a (b * d) ∧ rule b (a * c) ∧ rule c (b * d) ∧ rule d (a * c) ↔
      (a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
        (a * c = 1 / 3 ∧ b * d = 1 / 3) := by
  constructor
  · rintro ⟨A, B, C, D⟩; rcases lt_trichotomy (b * d) (1 / 3) with lt | eq | gt
    · have ha := A.1 lt; have hc := C.1 lt
      have s : 1 / 3 < a * c := by rw [ha, hc]; norm_num
      exact Or.inl ⟨ha, B.2 s, hc, D.2 s⟩
    · right; right; refine ⟨?_, eq⟩
      rcases lt_trichotomy (a * c) (1 / 3) with h | h | h
      · rw [B.1 h, D.1 h] at eq; norm_num at eq
      · exact h
      · rw [B.2 h, D.2 h] at eq; norm_num at eq
    · have ha := A.2 gt; have hc := C.2 gt
      have s : a * c < 1 / 3 := by rw [ha, hc]; norm_num
      exact Or.inr (Or.inl ⟨ha, B.1 s, hc, D.1 s⟩)
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨h, k⟩) <;> norm_num [rule, *]

/-- **All independent Nash equilibria of four location-sensitive firms.**
Let $p_i$ be the probability of pollution at cyclic position $i=0,1,2,3$. Each purifier pays
one; a polluter loses three if and only if both neighbors pollute, and pays nothing otherwise.
A profile is Nash against all unilateral mixed deviations exactly when its pollution weights
alternate $(1,0,1,0)$ or $(0,1,0,1)$, or satisfy $p_0p_2=p_1p_3=1/3$. The two product
equalities include boundary mixtures with a position polluting for certain. In particular
there is no requirement that opposite firms use the same probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.3.9, p. 85, introduces the four-firm game and observes rotation
invariance. It does not classify its equilibria. The exhaustive independent Nash conditions
including asymmetric and boundary mixtures are proved here. -/
theorem nash_iff (σ : Fin 4 → StdSimplex ℝ (Fin 2)) : IsMixedNash payoff σ ↔
    ((σ 0).weights 0 = 1 ∧ (σ 1).weights 0 = 0 ∧ (σ 2).weights 0 = 1 ∧ (σ 3).weights 0 = 0) ∨
    ((σ 0).weights 0 = 0 ∧ (σ 1).weights 0 = 1 ∧ (σ 2).weights 0 = 0 ∧ (σ 3).weights 0 = 1) ∨
    ((σ 0).weights 0 * (σ 2).weights 0 = 1 / 3 ∧ (σ 1).weights 0 * (σ 3).weights 0 = 1 / 3) :=
  (four_rules σ).trans (solve ..)

private noncomputable def coin (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : Mix :=
  .duple 0 1 hr.1 (sub_nonneg.mpr hr.2) (by ring)

private theorem wt (r : ℝ) (hr) : (coin r hr).weights 0 = r := by
  simp [coin, StdSimplex.weights_duple]

private theorem prob_ext {x y : Mix} (h : x.weights 0 = y.weights 0) : x = y := by
  apply StdSimplex.ext; apply Finsupp.ext; intro i
  fin_cases i
  · exact h
  · change x.weights 1 = y.weights 1; rw [sec, sec, h]

private theorem fill (a : ℝ) (ha : a ∈ Icc (1 / 3 : ℝ) 1) :
    (1 / 3) / a ∈ Icc (0 : ℝ) 1 ∧ a * ((1 / 3) / a) = 1 / 3 := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  refine ⟨⟨by positivity, (div_le_iff₀ hp).mpr (by linarith [ha.1])⟩, ?_⟩
  field_simp

/-- **Unique equilibrium completion of two adjacent positive pollution weights.**
In the four-position cyclic game, purifying costs one and polluting costs three only in a
polluting triple centered at oneself. Prescribe pollution probabilities $a,b\in[1/3,1]$ at
adjacent positions zero and one. There is exactly one independent Nash profile with those
weights, with the remaining probabilities $(1/3)/a$ and $(1/3)/b$ at two and three. The two
parameters vary independently and may equal the endpoints. This is an equilibrium of arbitrary
mixed actions, not just of deviations preserving the two opposite-pair products.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.3.9, p. 85, specifies the cyclic game and notes rotational
symmetry. The two-parameter family and uniqueness of each completion are proved here. -/
theorem unique_completion (a b : ℝ) (ha : a ∈ Icc (1 / 3 : ℝ) 1) (hb : b ∈ Icc (1 / 3 : ℝ) 1) :
    ∃! σ : Fin 4 → StdSimplex ℝ (Fin 2), IsMixedNash payoff σ ∧ (σ 0).weights 0 = a ∧
      (σ 1).weights 0 = b := by
  have ap : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have bp : 0 < b := lt_of_lt_of_le (by norm_num) hb.1
  obtain ⟨hc, ac⟩ := fill a ha; obtain ⟨hd, bd⟩ := fill b hb
  let σ : Fin 4 → Mix := ![coin a ⟨ap.le, ha.2⟩, coin b ⟨bp.le, hb.2⟩,
    coin _ hc, coin _ hd]
  have w₀ : p σ 0 = a := wt a ⟨ap.le, ha.2⟩
  have w₁ : p σ 1 = b := wt b ⟨bp.le, hb.2⟩
  have w₂ : p σ 2 = (1 / 3) / a := wt _ hc
  have w₃ : p σ 3 = (1 / 3) / b := wt _ hd
  refine ⟨σ, ⟨(nash_iff σ).mpr (Or.inr (Or.inr ?_)), w₀, w₁⟩, ?_⟩
  · change p σ 0 * p σ 2 = _ ∧ p σ 1 * p σ 3 = _; rw [w₀, w₁, w₂, w₃]; exact ⟨ac, bd⟩
  · rintro τ ⟨hn, h₀, h₁⟩
    rcases (nash_iff τ).mp hn with h | h | ⟨h₂, h₃⟩
    · linarith only [h.2.1, h₁, bp]
    · linarith only [h.1, h₀, ap]
    · rw [h₀] at h₂; rw [h₁] at h₃
      have c := (eq_div_iff ap.ne').mpr (by linarith only [h₂] : p τ 2 * a = 1 / 3)
      have d := (eq_div_iff bp.ne').mpr (by linarith only [h₃] : p τ 3 * b = 1 / 3)
      funext i; apply prob_ext; fin_cases i
      · exact h₀.trans w₀.symm
      · exact h₁.trans w₁.symm
      · exact c.trans w₂.symm
      · exact d.trans w₃.symm

/-- **Only one symmetric lottery is Nash in the cyclic game.**
For the four-firm cycle where a purifier loses one and an unprotected polluter loses three
when both neighbors also pollute, suppose all four players use the same independent lottery.
It is Nash exactly when its probability of pollution is the positive square root of $1/3$.
The asymmetric equilibria are not covered by this symmetric-profile restriction.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.3.9, p. 85, illustrates symmetry under rotation. The exact common
lottery and its uniqueness among symmetric equilibria are proved here from the local payoffs. -/
theorem symmetric_iff (x : StdSimplex ℝ (Fin 2)) : IsMixedNash payoff (fun _ => x) ↔
    x.weights 0 = Real.sqrt (1 / 3) := by
  rw [nash_iff]; have hsq := Real.sq_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ))
  constructor
  · rintro (h | h | h)
    · linarith [h.1, h.2.1]
    · linarith [h.1, h.2.1]
    · exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (x.nonneg 0)).mpr (by linarith [h.1]) |>.symm
  · intro h; right; right; rw [h]; exact ⟨by linarith only [hsq], by linarith only [hsq]⟩

private theorem pair_bounds {a c : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (h : a * c = 1 / 3) : 2 * Real.sqrt (1 / 3) ≤ a + c ∧ a + c ≤ 4 / 3 ∧
      (a + c = 2 * Real.sqrt (1 / 3) ↔ a = c) ∧ (a + c = 4 / 3 ↔ a = 1 ∨ c = 1) := by
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (1 / 3 : ℝ)); have hp := Real.sqrt_nonneg (1 / 3 : ℝ)
  have lower := (sq_le_sq₀ (show 0 ≤ 2 * Real.sqrt (1 / 3) by positivity) (add_nonneg ha.1 hc.1)).mp
    (by nlinarith only [hs, h, sq_nonneg (a - c)])
  have hu := mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hc.2)
  refine ⟨lower, by nlinarith only [h, hu], ?_, ?_⟩
  · constructor
    · intro he; have eq := congrArg (fun z : ℝ => z^2) he
      apply sub_eq_zero.mp; apply sq_eq_zero_iff.mp; nlinarith only [eq, hs, h]
    · rintro rfl; have hr : Real.sqrt (1 / 3) = a :=
        (Real.sqrt_eq_iff_eq_sq (by norm_num) ha.1).mpr (by linarith)
      linarith
  · constructor
    · intro he; have hz : (1 - a) * (1 - c) = 0 := by linarith only [he, h]
      rcases mul_eq_zero.mp hz with h₁ | h₂ <;> grind
    · rintro (rfl | rfl) <;> linarith

/-- **Sharp expected pollution counts on the opposite-pair equilibrium family.**
In the four-firm location-sensitive game, suppose the two pairs of opposite pollution
probabilities each have product $1/3$. Each firm then receives expected payoff $-1$. The
expected number polluting, summed from the four marginal probabilities, lies between
$4\sqrt{1/3}$ and $8/3$. Equality below requires and suffices that the two weights within
each opposite pair coincide. Equality above requires and suffices that each opposite pair
contains a firm polluting for certain. The alternating pure equilibria are not in this family.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Example 4.3.9, p. 85, gives the four-firm local interaction. The bounds,
individual expected returns and equality conditions for this family are proved here. -/
theorem family_counts (σ : Fin 4 → StdSimplex ℝ (Fin 2))
    (he : (σ 0).weights 0 * (σ 2).weights 0 = 1 / 3)
    (ho : (σ 1).weights 0 * (σ 3).weights 0 = 1 / 3) :
    let n := ∑ i, (σ i).weights 0
    (∀ i, expectedPayoff payoff σ i = -1) ∧ 4 * Real.sqrt (1 / 3) ≤ n ∧ n ≤ 8 / 3 ∧
      (n = 4 * Real.sqrt (1 / 3) ↔ (σ 0).weights 0 = (σ 2).weights 0 ∧
        (σ 1).weights 0 = (σ 3).weights 0) ∧
      (n = 8 / 3 ↔ ((σ 0).weights 0 = 1 ∨ (σ 2).weights 0 = 1) ∧
        ((σ 1).weights 0 = 1 ∨ (σ 3).weights 0 = 1)) := by
  have bound (i : Fin 4) : p σ i ∈ Icc (0 : ℝ) 1 := ⟨(σ i).nonneg 0, (σ i).weights_apply_le_one 0⟩
  obtain ⟨l₀, u₀, e₀, f₀⟩ := pair_bounds (bound 0) (bound 2) he
  obtain ⟨l₁, u₁, e₁, f₁⟩ := pair_bounds (bound 1) (bound 3) ho
  dsimp only; rw [Fin.sum_univ_four]; refine ⟨?_, by linarith, by linarith, ?_, ?_⟩
  · have neigh (i : Fin 4) : (σ (i + 1)).weights 0 * (σ (i + 3)).weights 0 = 1 / 3 := by
      fin_cases i
      · exact ho
      · exact (mul_comm _ _).trans he
      · exact (mul_comm _ _).trans ho
      · exact he
    intro i; rw [expected, mul_assoc 3, neigh i]; ring
  · constructor
    · intro h; exact ⟨e₀.mp (by linarith), e₁.mp (by linarith)⟩
    · rintro ⟨h, k⟩; linarith [e₀.mpr h, e₁.mpr k]
  · constructor
    · intro h; exact ⟨f₀.mp (by linarith), f₁.mp (by linarith)⟩
    · rintro ⟨h, k⟩; linarith [f₀.mpr h, f₁.mpr k]

end MathlibExt.GameTheory.CyclicPollution
