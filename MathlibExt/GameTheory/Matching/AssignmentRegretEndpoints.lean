/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Welfare regret of an assignment with interval valuations -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.AssignmentRegretEndpoints

open Finset

/-- **Welfare regret of a designated assignment.** Finitely many buyers and items share
an index set. A permutation assigns one item to each buyer. At a real valuation matrix $v$,
the regret of $M$ is the largest gain in total valuation from replacing $M$ by another
permutation. The comparison includes $M$ itself, so its regret is nonnegative.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, considers maximum-weight
perfect assignments for nonnegative valuations. The regret objective is defined here. -/
def regret {I : Type*} [Fintype I] [DecidableEq I] (v : I → I → ℝ) (M : Equiv.Perm I) :=
  univ.sup' univ_nonempty (fun N : Equiv.Perm I => ∑ i, (v i (N i) - v i (M i)))

private theorem rival {I : Type*} [Fintype I] [DecidableEq I] (v : I → I → ℝ)
    (M N : Equiv.Perm I) : (∑ i, (v i (N i) - v i (M i))) ≤ regret v M := by
  unfold regret; exact le_sup' (fun P : Equiv.Perm I => ∑ i, (v i (P i) - v i (M i))) (mem_univ N)

/-- **Simultaneously extremal valuation matrices.** Suppose each buyer-item valuation can
vary independently in its own closed interval. Maximizing the chosen entries and minimizing
all remaining entries gives the least regret of the designated assignment across the entire
box. Reversing those choices gives its greatest regret. Both endpoint matrices work for all
rival assignments at once, even when the rival and the designated assignment share matches.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, treats fixed assignment
weights. These exact regret extrema under interval valuations are proved here. -/
theorem endpoints {I : Type*} [Fintype I] [DecidableEq I] (l u : I → I → ℝ)
    (lu : ∀ i j, l i j ≤ u i j) (M : Equiv.Perm I) :
    let edge := fun (a b : I → I → ℝ) i j => if j=M i then a i j else b i j
    let values := {r : ℝ | ∃ v, (∀ i j, v i j ∈ Set.Icc (l i j) (u i j)) ∧ regret v M=r}
    IsLeast values (regret (edge u l) M) ∧ IsGreatest values (regret (edge l u) M) := by
  classical
  intro edge values
  have good (i j) : edge u l i j ∈ Set.Icc (l i j) (u i j) := by
    dsimp [edge]; split_ifs <;> simp [lu]
  have bad (i j) : edge l u i j ∈ Set.Icc (l i j) (u i j) := by
    dsimp [edge]; split_ifs <;> simp [lu]
  have ord (v : I → I → ℝ) (ok : ∀ i j, v i j ∈ Set.Icc (l i j) (u i j)) (N : Equiv.Perm I) (i) :
      edge u l i (N i) - edge u l i (M i) ≤ v i (N i) - v i (M i) ∧
        v i (N i) - v i (M i) ≤ edge l u i (N i) - edge l u i (M i) := by
    by_cases e : N i=M i
    · simp [e]
    · simp only [edge, ite_eq_right e, ite_true]; exact ⟨sub_le_sub (ok ..).1 (ok ..).2,
        sub_le_sub (ok ..).2 (ok ..).1⟩
  refine ⟨⟨⟨edge u l, good, rfl⟩, ?_⟩,⟨⟨edge l u, bad, rfl⟩, ?_⟩⟩
  · rintro _ ⟨v, ok, rfl⟩; apply sup'_le; intro N _
    exact (sum_le_sum fun i _ => (ord v ok N i).1).trans (rival _ M N)
  · rintro _ ⟨v, ok, rfl⟩; apply sup'_le; intro N _
    exact (sum_le_sum fun i _ => (ord v ok N i).2).trans (rival _ M N)

/-- **Uniform uncertainty radius for assignment optimality.** For a finite valuation matrix
$v$ and proposed perfect assignment $M$, every perturbation by independently at most $e≥0$
per entry preserves its optimality exactly when each rival's nominal welfare deficit is at
least $2e$ times the number of changed buyers. Equivalently, divide each distinct rival's
deficit by twice its number of changed buyers and take the least ratio as the cutoff. With
no distinct rivals all radii are allowed; a negative deficit rules out even radius zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Theorem 17.1.1, p. 299, concerns maximizing
assignment welfare. The perturbation threshold is proved here. -/
theorem threshold {I : Type*} [Fintype I] [DecidableEq I] (v : I → I → ℝ) (M : Equiv.Perm I)
    (e : ℝ) (ne : 0 ≤ e) :
    (∀ w : I → I → ℝ, (∀ i j, |w i j - v i j| ≤ e) → regret w M ≤ 0) ↔
      ∀ N : Equiv.Perm I, 2 * e * ((univ.filter fun i => N i ≠ M i).card : ℝ) ≤
        ∑ i, (v i (M i) - v i (N i)) := by
  classical
  let bad := fun i j => if j=M i then v i j - e else v i j + e
  have bb i j : |bad i j - v i j| ≤ e := by dsimp [bad]; split_ifs <;> simp [abs_of_nonneg ne]
  have id (N : Equiv.Perm I) : (∑ i, (bad i (N i) - bad i (M i))) =
      2 * e * ((univ.filter fun i => N i ≠ M i).card : ℝ) - (∑ i, (v i (M i) - v i (N i))) := by
    have one (i) : bad i (N i) - bad i (M i) =
        (if N i ≠ M i then 2 * e else 0) - (v i (M i) - v i (N i)) := by
      by_cases h : N i=M i <;> simp [bad, h]; ring
    simp_rw [one]; rw [sum_sub_distrib, sum_ite]; simp [nsmul_eq_mul, mul_comm]
  constructor
  · intro all N; have ok := all bad bb
    have lo : (∑ i, (bad i (N i) - bad i (M i))) ≤ regret bad M := rival _ M N
    rw [id] at lo; linarith
  · intro h w hw; apply sup'_le; intro N _
    have hi (i) : w i (N i) - w i (M i) ≤ bad i (N i) - bad i (M i) := by
      by_cases eq : N i=M i
      · simp [eq]
      · simp only [bad, ite_eq_right eq, ite_true]
        linarith [(abs_le.mp (hw i (N i))).2, (abs_le.mp (hw i (M i))).1]
    have upper := sum_le_sum (s := univ) fun i _ => hi i
    rw [id] at upper; linarith [h N]

end MathlibExt.GameTheory.AssignmentRegretEndpoints
