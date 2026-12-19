/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Uniform tremble tolerance for a memory-one payoff certificate -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MemoryOneEnforcement

open Finset

/-- **One-step binary action update.** A repeated-play state $i$ records whether the focal
player's last action was one and a signed payoff deviation $g_i$ from the target. With
positive scale $s$, add $s g_i$ to the last action indicator to obtain the conditional
probability of playing one next. This is a probability only when it lies in $[0,1]$.
If the last action was zero an inward deviation is positive; if it was one it is negative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.7, pp. 131–132, describes stage
payoffs and their averages. The memory-one update is defined here. -/
def updateProb {I : Type*} (last : I → Bool) (g : I → ℝ) (s : ℝ) (i : I) :=
  (if last i then 1 else 0) + s * g i

/-- **Sharp probability floor and all admissible scales.** Suppose all signed deviations
point strictly inward. Let $a,b$ be the attained minimum and maximum of their absolute
values, both positive. For a required tremble probability $e≥0$, every next-action
probability lies in $[e,1-e]$ at positive scale $s$ exactly when $e/a≤s≤(1-e)/b$.
The largest feasible tremble floor is $a/(a+b)$; at this floor the only possible scale
is $1/(a+b)$. States need not have equal payoff gaps on either side of the target.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.7, pp. 131–132, concerns
repeated-game payoffs. The update's exact implementation interval is proved here. -/
theorem tolerance {I : Type*} (last : I → Bool) (g : I → ℝ) (l h : I)
    (sign : ∀ i, if last i then g i < 0 else 0 < g i)
    (bounds : ∀ i, |g l| ≤ |g i| ∧ |g i| ≤ |g h|) :
    let a := |g l|; let b := |g h|
    let fits := fun e s : ℝ => 0 < s ∧ ∀ i, updateProb last g s i ∈ Set.Icc e (1 - e)
    (∀ e s : ℝ, 0 < s → (fits e s ↔ e / a ≤ s ∧ s ≤ (1 - e) / b)) ∧
      IsGreatest {e : ℝ | 0 ≤ e ∧ ∃ s, fits e s} (a / (a + b)) ∧
      ∀ s, fits (a / (a + b)) s → s=1 / (a + b) := by
  intro a b fits
  have non i : g i ≠ 0 := by have z := sign i; split_ifs at z <;> grind
  have ap : 0 < a := abs_pos.mpr (non l); have bp : 0 < b := abs_pos.mpr (non h)
  have dp := add_pos ap bp
  have single (e s i) : updateProb last g s i ∈ Set.Icc e (1 - e) ↔
      e ≤ s*|g i| ∧ s*|g i| ≤ 1 - e := by
    have h := sign i
    cases v : last i
    · simp only [v, Bool.false_eq_true, ite_false] at h
      simp [updateProb, v, Set.mem_Icc, abs_of_pos h]
    · simp only [v, ite_true] at h
      simp only [updateProb, v, ite_true, Set.mem_Icc, abs_of_neg h, mul_neg]
      constructor <;> rintro ⟨x, y⟩ <;> constructor <;> linarith
  have criterion e s (sp : 0 < s) : fits e s ↔ e / a ≤ s ∧ s ≤ (1 - e) / b := by
    constructor
    · rintro ⟨_, all⟩; exact ⟨(div_le_iff₀ ap).2 ((single e s l).1 (all l)).1,
        (le_div_iff₀ bp).2 ((single e s h).1 (all h)).2⟩
    · rintro ⟨lo, hi⟩; refine ⟨sp, ?_⟩; intro i; apply (single e s i).2
      exact ⟨((div_le_iff₀ ap).1 lo).trans (mul_le_mul_of_nonneg_left (bounds i).1 sp.le),
        (mul_le_mul_of_nonneg_left (bounds i).2 sp.le).trans ((le_div_iff₀ bp).1 hi)⟩
  have left : (a / (a + b)) / a=1 / (a + b) := by field_simp
  have right : (1 - a / (a + b)) / b=1 / (a + b) := by field_simp; ring
  refine ⟨criterion,
    ⟨⟨(div_pos ap dp).le, 1 / (a + b), (criterion _ _ (by positivity)).2 ?_⟩, ?_⟩, ?_⟩
  · rw [left, right]; exact ⟨le_rfl, le_rfl⟩
  · rintro e ⟨_, s, ok⟩; obtain ⟨lo, hi⟩ := (criterion e s ok.1).1 ok
    have cross := (div_le_div_iff₀ ap bp).1 (lo.trans hi); apply (le_div_iff₀ dp).2; linarith
  · intro s ok; obtain ⟨lo, hi⟩ := (criterion _ s ok.1).1 ok; rw [left] at lo; rw [right] at hi
    exact le_antisymm hi lo

/-- **Finite-horizon enforcement independent of opponent behavior.** Let $z_{ti}$ be the
state probabilities in round $t$, $x_t$ the mean last-action indicator, and $x_{t+1}$ the
mean of the conditional next probabilities. For $T$ rounds the total expected deviation,
times the update scale $s>0$, is exactly $x_T-x_0$. Thus its absolute average is at most
$1/(Ts)$ for $T>0$. Only these consistent one-step marginals are required; the opponent
need not use a stationary strategy or depend only on the preceding state.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.7, pp. 131–132, describes feasible
average stage payoffs. The finite-horizon endpoint identity and bound are proved here. -/
theorem enforce {I : Type*} [Fintype I] (last : I → Bool) (g : I → ℝ) (s : ℝ) (sp : 0 < s)
    (T : ℕ) (pos : 0 < T) (z : ℕ → I → ℝ) (x : ℕ → ℝ) (unit : ∀ t, x t ∈ Set.Icc 0 1)
    (now : ∀ t < T, x t = ∑ i, z t i * (if last i then 1 else 0))
    (later : ∀ t < T, x (t + 1) = ∑ i, z t i * updateProb last g s i) :
    let D := ∑ t ∈ range T,∑ i, z t i * g i
    s * D=x T - x 0 ∧ |D / (T : ℝ)| ≤ 1 / ((T : ℝ) * s) := by
  intro D
  have step t (ht : t<T) : s * (∑ i, z t i * g i) = x (t + 1) - x t := by
    rw [later t ht, now t ht,← sum_sub_distrib, mul_sum]; apply sum_congr rfl; intro i _
    dsimp [updateProb]; ring
  have eq : s * D=x T - x 0 := by
    dsimp [D]; rw [mul_sum]
    exact (sum_congr rfl fun t ht => step t (mem_range.mp ht)).trans (sum_range_sub ..)
  refine ⟨eq, ?_⟩; have tp : (0 : ℝ)<T := by exact_mod_cast pos
  rw [abs_div, abs_of_pos tp, div_le_div_iff₀ tp (mul_pos tp sp)]
  have b : |s * D| ≤ 1 := by
    rw [eq, abs_le]; obtain ⟨h, k⟩ := unit T; obtain ⟨l, m⟩ := unit 0; constructor <;> linarith
  rw [abs_mul, abs_of_pos sp] at b; nlinarith [mul_nonneg tp.le (sub_nonneg.mpr b)]

end MathlibExt.GameTheory.MemoryOneEnforcement
