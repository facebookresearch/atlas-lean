/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.DecisionTreeReindex
public import CSLibExt.Complexity.BooleanFunctions.QueryMeasures
public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

namespace StatMech.OSSS

open Finset
open scoped BigOperators

open Convexity DecisionTree

private lemma relabel {E : Type*} [Fintype E] [DecidableEq E] (p : ℝ) (e : Equiv.Perm E)
    (T : DecisionTree E) (i : E) : reveal (bernoulliWeight p) (T.reindex e) (e i) =
      reveal (bernoulliWeight p) T i := by
  let a : ConfigSpace E ≃ ConfigSpace E :=
    { toFun := fun x => x ∘ e
      invFun := fun x => x ∘ e.symm
      left_inv := fun _ => by ext; simp
      right_inv := fun _ => by ext; simp }
  unfold reveal expect
  apply Fintype.sum_equiv a; intro x
  have w : weight (bernoulliWeight p) x = weight (bernoulliWeight p) (a x) := by
    exact (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  dsimp only; rw [w]; congr 1
  by_cases h : i ∈ T.queried (restrictConfig e x)
  · have yes := (mem_queried_reindex_iff e e.injective T x i).mpr h
    simp [yes,show i ∈ T.queried (a x) from h]
  · have no := (mem_queried_reindex_iff e e.injective T x i).not.mpr h
    simp [no,show i ∉ T.queried (a x) from h]

/-- **Equal revealment by symmetrization.** Consider an exact randomized decision tree for a
Boolean function on a finite nonempty set of variables, invariant under a finite transitive
permutation group on its variables. Relabel
the tree by an independently sampled uniform group element. It still computes the function on
every input. For identically distributed independent input bits, the probability of reading any
given coordinate is the original sum of reading probabilities divided by the variable count.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 edition, The discussion after Example 8.65, p. 231, describes equalizing revealments.
Exercise 8.37(a), p. 241, asks for an exact tree preserving mean cost with equal
coordinate-query probabilities and suggests randomizing over symmetries. The finite
transitive-group relabeling and the stated binary-input probabilities are proved here. -/
theorem equalize_query_probabilities {E G : Type*} [Fintype E] [Nonempty E] [DecidableEq E]
    [Group G] [Fintype G] (ρ : G →* Equiv.Perm E) (trans : ∀ i j, ∃ g, ρ g i = j)
    (p : Set.Icc (0 : ℝ) 1) (f : ConfigSpace E → Bool) (inv : ∀ g x, f (x ∘ ρ g) = f x)
    (D : StdSimplex ℝ (DecisionTree E)) (ok : ∀ T ∈ D.weights.support, T.Computes f) :
    let q := fun i => D.weights.sum fun T w => w * reveal (bernoulliWeight p.val) T i
    (∀ g T, T ∈ D.weights.support → (T.reindex (ρ g)).Computes f) ∧
      ∀ i, (𝔼 g : G, D.weights.sum fun T w => w * reveal (bernoulliWeight p.val)
        (T.reindex (ρ g)) i) = (∑ j, q j) / Fintype.card E := by
  classical
  intro q
  refine ⟨fun g T ht x => ?_, fun i => ?_⟩
  · exact ((eval_reindex ..).trans (ok T ht _)).trans (inv g x)
  let Q (j : E) := 𝔼 g : G, q ((ρ g).symm j)
  have same (j k : E) : Q j = Q k := by
    obtain ⟨a,rfl⟩ := trans j k
    apply Fintype.expect_equiv (Equiv.mulLeft a); intro g
    change q ((ρ g).symm j) = q ((ρ (a*g)).symm (ρ a j))
    simp [map_mul,Equiv.Perm.mul_def]
  have total : ∑ j, Q j = ∑ j, q j := by
    simp only [Q, ← expect_sum_comm]
    have e (g : G) : (∑ j, q ((ρ g).symm j)) = ∑ j, q j :=
      Fintype.sum_equiv (ρ g).symm _ _ fun _ => rfl
    simp [e]
  have qs (g : G) (T : DecisionTree E) : reveal (bernoulliWeight p.val) (T.reindex (ρ g)) i =
      reveal (bernoulliWeight p.val) T ((ρ g).symm i) := by
    simpa using relabel p.val (ρ g) T ((ρ g).symm i)
  simp only [qs]
  change Q i = _
  rw [← total]; simp_rw [fun j => same j i]; simp

end StatMech.OSSS
