/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Positive rescaling of complete binary consensus games -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ConsensusWeightScaling

open Finset

/-- **Directed binary consensus loss.** A profile is the set $S$ of players choosing one;
all others choose zero. Player $i$ pays its total outgoing disagreement weight, with zero
self-weight. Thus when $i$ is outside $S$ its cost is its weight into $S$; when inside it
pays its remaining outgoing weight. Influence in the two directions need not be equal.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercises 4.20–4.21, pp. 97–98, ask about
weighted consensus and asymmetric influence. This set notation is defined here. -/
def loss {I : Type*} [Fintype I] [DecidableEq I] (w : I → I → ℝ) (i : I) (S : Finset I) :=
  if i ∈ S then (∑ j, w i j) - (∑ j ∈ S, w i j) else ∑ j ∈ S, w i j

/-- **An exact potential after player-specific scaling.** Multiplying player $i$'s loss by
$s_i$ must make its change on each unilateral move equal to the change in one scalar
potential. It suffices to express the switch from zero to one, since reversing the switch
negates both changes. Positive multipliers preserve each player's profitable deviations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercises 4.20–4.21, pp. 97–98, concern exact
potentials for disagreement weights. The rescaled potential condition is defined here. -/
def Potential {I : Type*} [Fintype I] [DecidableEq I] (w : I → I → ℝ) (s : I → ℝ)
    (P : Finset I → ℝ) :=
  ∀ S i, i ∉ S → s i * (loss w i (insert i S) - loss w i S) = P (insert i S) - P S

private theorem flip {I : Type*} [Fintype I] [DecidableEq I] (w : I → I → ℝ) (diag : ∀ i, w i i = 0)
    (S : Finset I) (i : I) (h : i ∉ S) : loss w i (insert i S) - loss w i S =
      (∑ j, w i j) - 2*∑ j ∈ S, w i j := by simp [loss, h, diag, sum_insert]; ring

/-- **Balance criterion for a given rescaling.** The losses scaled by $s_i$ admit an exact
potential exactly when $s_iw_{ij}=s_jw_{ji}$ for every pair. Under balance, one potential is
$\sum_{i∈S}s_i(\sum_j w_{ij}-\sum_{j∈S}w_{ij})$. It counts each disagreement from its active
endpoint. No positivity is needed for this identity itself.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercises 4.20–4.21, pp. 97–98, ask about exact
symmetry. The scaled balance equivalence and potential are proved here. -/
theorem balance {I : Type*} [Fintype I] [DecidableEq I] (w : I → I → ℝ) (diag : ∀ i, w i i = 0)
    (s : I → ℝ) : let P := fun S : Finset I => ∑ i ∈ S, s i * ((∑ j, w i j)-∑ j ∈ S, w i j)
    ((∃ Q, Potential w s Q) ↔ ∀ i j, s i * w i j=s j * w j i) ∧
      ((∀ i j, s i * w i j=s j * w j i) → Potential w s P) := by
  intro P
  have make (bal : ∀ i j, s i * w i j=s j * w j i) : Potential w s P := by
    intro S i no; rw [flip w diag S i no]; dsimp [P]; rw [sum_insert no]; simp_rw [sum_insert no]
    rw [diag, zero_add]
    have sep (j) : s j * ((∑ k, w j k) - (w j i+∑ k ∈ S, w j k)) =
        s j * ((∑ k, w j k)-∑ k ∈ S, w j k) - s i * w i j := by rw [← bal j i]; ring
    simp_rw [sep]; rw [sum_sub_distrib,← mul_sum]; ring
  refine ⟨⟨?_, fun h => ⟨P, make h⟩⟩, make⟩
  rintro ⟨Q, h⟩ i j; by_cases same : i=j
  · subst j; rfl
  · have a := h ∅ i (by simp); have b := h ∅ j (by simp)
    have c := h {i} j (by simp [Ne.symm same]); have d := h {j} i (by simp [same])
    rw [flip w diag _ _ (by simp)] at a b
    rw [flip w diag _ _ (by simp [Ne.symm same])] at c
    rw [flip w diag _ _ (by simp [same])] at d
    have pair : insert j ({i} : Finset I) = insert i {j} := by ext k; simp [or_comm]
    rw [pair] at c
    simp only [insert_empty_eq, sum_empty, sum_singleton, mul_zero, sub_zero] at a b c d
    linarith

/-- **Triangle test and unique normalized multipliers.** Assume every off-diagonal weight
is positive. Choose a root $o$. A positive rescaling exists if and only if
$w_{oi}w_{ij}w_{jo}=w_{io}w_{ji}w_{oj}$ for all $i,j$. When it exists, the unique scaling
with $s_o=1$ has $s_i=w_{oi}/w_{io}$ off the root. Thus rooted triangles alone suffice;
longer directed cycles need not be enumerated.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 4.21, p. 98, asks about asymmetric
weights without rescaling. The rooted triangle criterion and uniqueness are proved here. -/
theorem triangle {I : Type*} [Fintype I] [DecidableEq I] (o : I) (w : I → I → ℝ)
    (diag : ∀ i, w i i = 0) (pos : ∀ i j, i ≠ j → 0 < w i j) :
    let s := fun i => if i=o then 1 else w o i / w i o
    ((∃ t : I → ℝ, (∀ i, 0 < t i) ∧ ∃ P, Potential w t P) ↔
      ∀ i j, w o i * w i j * w j o=w i o * w j i * w o j) ∧
      ∀ t : I → ℝ, t o=1 → (∃ P, Potential w t P) → t=s := by
  intro s
  have recover (t : I → ℝ) (h : ∃ P, Potential w t P) (i) (hi : i ≠ o) : t i=t o * s i := by
    have e := (balance w diag t).1.mp h i o; dsimp [s]; rw [ite_eq_right hi,← mul_div_assoc]
    exact (eq_div_iff (pos _ _ hi).ne').2 e
  constructor
  · constructor
    · rintro ⟨t, nz, h⟩ i j; have bal := (balance w diag t).1.mp h
      apply mul_left_cancel₀ (nz o).ne'; nlinarith [congrArg (· * (w i j * w j o)) (bal o i),
        congrArg (· * (w i o * w j o)) (bal i j), congrArg (· * (w i o * w j i)) (bal j o)]
    · intro test; refine ⟨s, ?_, (balance w diag s).1.mpr ?_⟩
      · intro i; dsimp [s]; split_ifs with eq; · norm_num
        exact div_pos (pos _ _ (Ne.symm eq)) (pos _ _ eq)
      · intro i j; by_cases hi : i=o <;> by_cases hj : j=o
        · subst i; subst j; rfl
        · subst i; simp [s, hj, (pos _ _ hj).ne']
        · subst j; simp [s, hi, (pos _ _ hi).ne']
        · simp only [s, ite_eq_right hi, ite_eq_right hj]
          field_simp [(pos _ _ hi).ne', (pos _ _ hj).ne']; nlinarith [test i j]
  · intro t norm h; funext i; by_cases eq : i=o
    · subst i; simp [s, norm]
    · rw [recover t h i eq, norm, one_mul]

end MathlibExt.GameTheory.ConsensusWeightScaling
