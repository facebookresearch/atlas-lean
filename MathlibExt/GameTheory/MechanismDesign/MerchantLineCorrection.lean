/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Congestion rent and the capacity payment for a merchant interconnector -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MerchantLineCorrection
open Finset

/-- **Trade value and merchant rent.** In scenario $i$, transferring $x$ units across
an interconnector leaves a price difference $a_i-b_i x$, with $a_i≥0$ and $b_i>0$.
At capacity $k≥0$ competitive use is $x_i=\min(k,a_i/b_i)$. Trade creates area
$a_ix_i-b_ix_i^2/2$ under the marginal gain curve. The merchant collects only the final
price difference on every unit. The pair gives the weighted totals, before construction
costs; weights need not be normalized.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, discusses load costs.
The two-zone interconnector value and capacity rent are defined here. -/
def accounts {I : Type*} [Fintype I] (p a b : I → ℝ) (k : ℝ) :=
  let x := fun i => min k (a i / b i)
  (∑ i, p i * (a i * x i - b i * (x i) ^ 2 / 2),∑ i, p i * x i * (a i - b i * x i))

/-- **The only normalized payment aligning all capacity choices.** A finite collection
of scenarios has nonnegative weights. A payment $t(k)$ depending only on installed
capacity, with $t(0)=0$, gives the same maximizing capacities as total trade value for
*every* nonnegative construction cost schedule if and only if it pays
$D(k)=\sum_i p_i b_i\min(k,a_i/b_i)^2/2$ for every $k≥0$. This is the exact gap between
value and rent. For $0≤k<j$ the correction strictly increases exactly when a positive-mass
scenario would use more than $k$ at unconstrained trade. Beyond saturation private
receipts can vanish even though the normalized value correction remains positive.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 4.4.1, p. 85, gives a congestion
setting. The rent correction and universal implementation test are proved here. -/
theorem implements {I : Type*} [Fintype I] (p a b : I → ℝ) (mass : ∀ i, 0 ≤ p i)
    (spread : ∀ i, 0 ≤ a i) (slope : ∀ i, 0 < b i) :
    let W := fun k => (accounts p a b k).1; let R := fun k => (accounts p a b k).2
    let D := fun k => ∑ i, p i * b i * (min k (a i / b i)) ^ 2 / 2
    let wins := fun (v c : ℝ → ℝ) k => ∀ j ≥ 0, v j - c j ≤ v k - c k
    (∀ k, W k - R k=D k) ∧ (∀ k ≥ 0,∀ j > k, D k ≤ D j ∧
      (D k < D j ↔ ∃ i, 0 < p i ∧ k < a i / b i)) ∧ ∀ t : ℝ → ℝ, t 0=0 →
      ((∀ c : ℝ → ℝ, (∀ j ≥ 0, 0 ≤ c j) → ∀ k ≥ 0, wins W c k ↔ wins (fun j => R j + t j) c k) ↔
        ∀ k ≥ 0, t k=D k) := by
  classical
  intro W R D wins
  have gap k : W k - R k=D k := by
    dsimp [W, R, accounts, D]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _; ring
  have source i := div_nonneg (spread i) (slope i).le
  have zero : D 0=0 := by dsimp [D]; simp [min_eq_left (source _)]
  have val k (nk : 0 ≤ k) : 0 ≤ W k := by
    dsimp [W, accounts]; apply sum_nonneg; intro i _; apply mul_nonneg (mass i)
    let x := min k (a i / b i); have nx : 0 ≤ x := le_min nk (source i)
    have cap := (le_div_iff₀ (slope i)).1 (min_le_right k (a i / b i)); change x * b i ≤ a i at cap
    change 0 ≤ a i * x - b i * x ^ 2 / 2
    nlinarith only [mul_nonneg nx (sub_nonneg.mpr cap), mul_nonneg (slope i).le (sq_nonneg x)]
  refine ⟨gap, ?_, ?_⟩
  · intro k nk j kj
    let x := fun i => min k (a i / b i); let y := fun i => min j (a i / b i)
    let f := fun (z : I → ℝ) i => p i * b i * (z i) ^ 2 / 2
    have nx i : 0 ≤ x i := le_min nk (source i)
    have xy i : x i ≤ y i := min_le_min_right _ kj.le
    have le i : f x i ≤ f y i := by
      dsimp [f]; apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (nx i) ((nx i).trans (xy i))).2 (xy i))
        (mul_nonneg (mass i) (slope i).le)
    change (∑ i, f x i) ≤ (∑ i, f y i) ∧ _
    refine ⟨sum_le_sum (fun i _ => le i),⟨?_, ?_⟩⟩
    · intro gt; by_contra! no
      have same i : f x i=f y i := by
        rcases eq_or_lt_of_le (mass i) with z|pos
        · simp [f,← z]
        · have hi := no i pos; dsimp [x, y, f]; rw [min_eq_right hi, min_eq_right (hi.trans kj.le)]
      exact gt.ne (sum_congr rfl (fun i _ => same i))
    · rintro ⟨i, pos, active⟩; apply sum_lt_sum (fun i _ => le i)
      have lt : x i < y i := by dsimp [x, y]; rw [min_eq_left active.le]; exact lt_min kj active
      refine ⟨i, mem_univ i, ?_⟩; dsimp [f]; apply div_lt_div_of_pos_right _ (by norm_num)
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt (nx i) (by decide)) (mul_pos pos (slope i))
  · intro t t0; constructor
    · intro all k nk
      have owner (x : ℝ) (nx : 0 ≤ x) := (all W val x nx).1 (fun j _ => by simp)
      have low := owner k nk 0 le_rfl; have high := owner 0 le_rfl k nk
      dsimp only at low high; rw [t0] at low high; linarith only [low, high, gap k, gap 0, zero]
    · intro eq c _ k nk
      have pay j (nj : 0 ≤ j) : R j + t j=W j := by rw [eq j nj]; linarith only [gap j]
      dsimp [wins]; apply forall_congr'; intro j
      apply forall_congr'; intro nj; rw [pay j nj, pay k nk]

end MathlibExt.GameTheory.MerchantLineCorrection
