/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Tests for the Poisson mutation likelihood on time-resolved mutation trees, on the star with
root `0` and children `1` and `2` (non-vacuity of the tree and its birth orderings): the exact
likelihood `p = 12 e^{-13}` and log-likelihood `L = log 12 - 13` for rates `(1, 2, 3)`, birth
times `(0, 1, 3)` and sampling time `4`; the sign of the likelihood for the infeasible birth order;
the maximum-likelihood rates `(5/4, 1/3, 1)`, their strict maximality, the zero of `∂L/∂θ_0`
there, and the expected-rate update `(1/2, 0, 0)` that differs from them; and the optimal
likelihood `θ_1 e^{-θ_1 h}` of a leaf's subtree. On the one-node tree: the term `θ_0 e^{-θ_0 H}`
of the root recurrence, the optimal likelihood, an optimal solution (non-vacuity of
`IsOptimalAt`), and the recurrence of item 1 of the stability statement. -/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.PoissonMutationTreeLikelihood

open Real Domains.Biology.CancerGenomics.PoissonMutationTreeLikelihood

/-- The parent map of the star: every node's parent is the root `0`. -/
def starParent : Fin 3 → Fin 3 := fun _ => 0

/-- The star on the nodes `0, 1, 2` with root `0` and children `1` and `2`: a mutation tree
(non-vacuity of `MutationTree`). -/
def star : MutationTree 2 where
  parent := starParent
  parent_zero := rfl
  exists_iterate_parent_eq_zero _ := ⟨1, rfl⟩

/-- The children of the root of the star are `1` and `2`, and the leaves have none. -/
example : star.children 0 = {1, 2} ∧ star.children 1 = ∅ ∧ star.children 2 = ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The orderings with `1` born before `2`. -/
def σ12 : Fin 3 → List (Fin 3) := ![[1, 2], [], []]

/-- The orderings with `2` born before `1`. -/
def σ21 : Fin 3 → List (Fin 3) := ![[2, 1], [], []]

/-- Both orders of the root's children are birth orderings of the star (non-vacuity of
`IsBirthOrdering`), a list missing a child is not, and `d_0 = 2`. -/
example : IsBirthOrdering star σ12 ∧ IsBirthOrdering star σ21 ∧
    ¬ IsBirthOrdering star ![[1], [], []] ∧ (σ12 0).length = (star.children 0).card := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsBirthOrdering IsChildOrdering; decide
  · unfold IsBirthOrdering IsChildOrdering; decide
  · unfold IsBirthOrdering IsChildOrdering; decide
  · decide

/-- The rates `θ = (1, 2, 3)`. -/
noncomputable def θ₀ : Fin 3 → ℝ := ![1, 2, 3]

/-- The birth times `t = (0, 1, 3)`. -/
noncomputable def t₀ : Fin 3 → ℝ := ![0, 1, 3]

/-- For the order `1, 2`, `θ = (1, 2, 3)`, `t = (0, 1, 3)` and `H = 4`:
`p = (1 · 1 · e^{-1}) (1 · 2 · e^{-2}) (1 · e^{-1}) · 2 e^{-6} · 3 e^{-3} = 12 e^{-13}`. -/
theorem likelihood_star : likelihood σ12 θ₀ t₀ 4 = 12 * exp (-13) := by
  have he : exp (-13 : ℝ) = exp (-1) * exp (-2) * exp (-1) * exp (-6) * exp (-3) := by
    rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]; norm_num
  norm_num [likelihood, Fin.prod_univ_succ, cloneFactor, birthPairs, σ12, θ₀, t₀]
  rw [he]
  ring

/-- There `L = 11 + log 2 - 24 + log 2 + log 3 = log 12 - 13`, computed from Eq. 2. -/
theorem logLikelihood_star : logLikelihood σ12 θ₀ t₀ 4 = log 12 - 13 := by
  have h12 : log (12 : ℝ) = log 2 + log 2 + log 3 := by
    rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]; norm_num
  norm_num [logLikelihood, Fin.sum_univ_succ, birthPairs, σ12, θ₀, t₀]
  rw [h12]
  ring

/-- The two computations agree: `log p = L` (item 1 of `poisson_mutation_likelihood`). -/
example : log (likelihood σ12 θ₀ t₀ 4) = logLikelihood σ12 θ₀ t₀ 4 := by
  refine ((poisson_mutation_likelihood σ12 θ₀ t₀ 4).1 ?_ ?_).2
  · intro i; fin_cases i <;> norm_num [θ₀]
  · intro i p hp
    fin_cases i
    · have h : p = (0, 1) ∨ p = (1, 2) := by simpa [σ12, birthPairs] using hp
      rcases h with rfl | rfl <;> norm_num [t₀]
    · simp [σ12, birthPairs] at hp
    · simp [σ12, birthPairs] at hp

/-- With the same times, the order `2, 1` has a negative gap `t_1 - t_2 = -2`, and its formula
value is negative: it is not a probability. -/
example : likelihood σ21 θ₀ t₀ 4 < 0 := by
  norm_num [likelihood, Fin.prod_univ_succ, cloneFactor, birthPairs, σ21, θ₀, t₀]
  positivity

/-- The maximum-likelihood rates are `θ* = (5/4, 1/3, 1)`: `(2 d_i + 1) / (H - t_i)` with
`d = (2, 0, 0)` and `H - t = (4, 3, 1)`. -/
theorem mleRates_star : mleRates σ12 t₀ 4 = ![5 / 4, 1 / 3, 1] := by
  funext i
  fin_cases i <;> norm_num [mleRates, σ12, t₀]

/-- The expected-rate update is `(1/2, 0, 0)`: `d_i / (H - t_i)`. It differs from `θ*` at every
node, and at the leaves it is `0`, not a positive rate. -/
theorem emRates_star : emRates σ12 t₀ 4 = ![1 / 2, 0, 0] := by
  funext i
  fin_cases i <;> norm_num [emRates, σ12, t₀]

example : ∀ i, emRates σ12 t₀ 4 i ≠ mleRates σ12 t₀ 4 i := by
  intro i
  rw [emRates_star, mleRates_star]
  fin_cases i <;> norm_num

private lemma times_lt : ∀ i, t₀ i < 4 := by
  intro i; fin_cases i <;> norm_num [t₀]

/-- `θ*` strictly beats the rates `(1, 2, 3)` (item 4 of `poisson_mutation_likelihood`). -/
example : logLikelihood σ12 θ₀ t₀ 4 < logLikelihood σ12 (mleRates σ12 t₀ 4) t₀ 4 := by
  refine ((poisson_mutation_likelihood σ12 θ₀ t₀ 4).2.2.2.1 times_lt).2 ?_ ?_
  · intro i; fin_cases i <;> norm_num [θ₀]
  · intro h
    have := congrFun h 0
    rw [mleRates_star] at this
    norm_num [θ₀] at this

/-- Replacing `θ*_0 = 5/4` by the expected-rate update `1/2` of the root, with the other rates at
`θ*`, strictly lowers `L`. -/
example : logLikelihood σ12 (Function.update (mleRates σ12 t₀ 4) 0 (1 / 2)) t₀ 4 <
    logLikelihood σ12 (mleRates σ12 t₀ 4) t₀ 4 := by
  refine ((poisson_mutation_likelihood σ12 _ t₀ 4).2.2.2.1 times_lt).2 ?_ ?_
  · intro i
    rw [mleRates_star]
    fin_cases i <;> norm_num [Function.update]
  · intro h
    have := congrFun h 0
    rw [Function.update_self, mleRates_star] at this
    norm_num at this

/-- `∂L/∂θ_0 = t_0 - H + 5 / θ_0` vanishes at `θ*_0 = 5/4` (item 3 of
`poisson_mutation_likelihood`). -/
example : HasDerivAt (fun y => logLikelihood σ12 (Function.update θ₀ 0 y) t₀ 4) 0 (5 / 4) := by
  have h := (poisson_mutation_likelihood σ12 θ₀ t₀ 4).2.2.1 0 (5 / 4) (by norm_num)
  convert h using 1
  norm_num [σ12, t₀]

/-- Iterates of the star's parent map from step `1` on are at the root. -/
private lemma iterate_starParent (m : ℕ) (i : Fin 3) : starParent^[m + 1] i = 0 := by
  rw [Function.iterate_succ_apply']
  rfl

/-- The subtree of the leaf `1` is `{1}`. -/
theorem subtree_one : star.subtree 1 = {1} := by
  ext i
  simp only [MutationTree.subtree, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨m, hm⟩
    cases m with
    | zero => exact hm
    | succ m =>
      have : starParent^[m + 1] i = 0 := iterate_starParent m i
      change starParent^[m + 1] i = 1 at hm
      rw [this] at hm
      exact absurd hm (by decide)
  · rintro rfl
    exact ⟨0, rfl⟩

/-- The optimal likelihood of the leaf `1` at horizon `h ≥ 0` is `θ_1 e^{-θ_1 h}`: its only
feasible time is `t_1 = 0`, and it has no children. -/
theorem optimalLikelihood_leaf (θ : Fin 3 → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    optimalLikelihood star θ 1 h = θ 1 * exp (-(θ 1 * h)) := by
  have hset : {x | ∃ σ t, IsBirthOrdering star σ ∧ IsFeasibleFrom star σ 1 t h ∧
      subtreeLikelihood star σ θ t h 1 = x} = {θ 1 * exp (-(θ 1 * h))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨σ, t, hσ, ⟨ht, -⟩, rfl⟩
      have hnil : σ 1 = [] := by
        rcases hl : σ 1 with _ | ⟨c, l⟩
        · rfl
        · have hc := ((hσ 1).2 c).1 (by rw [hl]; simp)
          have h0 : star.children 1 = ∅ := by decide
          rw [h0] at hc
          simp at hc
      rw [subtreeLikelihood, subtree_one, Finset.prod_singleton, hnil]
      simp [cloneFactor, birthPairs, ht]
    · rintro rfl
      obtain ⟨σ, hσ⟩ := exists_isBirthOrdering star
      have hnil : σ 1 = [] := by
        rcases hl : σ 1 with _ | ⟨c, l⟩
        · rfl
        · have hc := ((hσ 1).2 c).1 (by rw [hl]; simp)
          have h0 : star.children 1 = ∅ := by decide
          rw [h0] at hc
          simp at hc
      refine ⟨σ, fun _ => 0, hσ, ⟨rfl, fun i _ => ⟨le_rfl, hh, fun _ _ => le_rfl⟩⟩, ?_⟩
      rw [subtreeLikelihood, subtree_one, Finset.prod_singleton, hnil]
      simp [cloneFactor, birthPairs]
  rw [optimalLikelihood, hset, csSup_singleton]

/-- For `h < 0` no times are feasible and the optimal likelihood is `sSup ∅ = 0`. -/
example (θ : Fin 3 → ℝ) : optimalLikelihood star θ 1 (-1) = 0 := by
  have hset : {x | ∃ σ t, IsBirthOrdering star σ ∧ IsFeasibleFrom star σ 1 t (-1) ∧
      subtreeLikelihood star σ θ t (-1) 1 = x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨σ, t, -, ⟨ht, hf⟩, -⟩
    have := (hf 1 (by rw [subtree_one]; simp)).2.1
    rw [ht] at this
    norm_num at this
  rw [optimalLikelihood, hset, Real.sSup_empty]

/-- The order `1, 2` with all times `0` is a feasible (degenerate) solution for the whole star at
`H = 4`, where its likelihood is `0`. -/
example : IsFeasibleFrom star σ12 0 (fun _ => 0) 4 ∧ likelihood σ12 θ₀ (fun _ => 0) 4 = 0 := by
  refine ⟨⟨rfl, fun i _ => ⟨le_rfl, by norm_num, fun _ _ => le_rfl⟩⟩, ?_⟩
  simp [likelihood, Fin.prod_univ_three, cloneFactor, birthPairs, σ12]

/-! ### The one-node tree -/

/-- The one-node tree: the root `0` alone (non-vacuity of `MutationTree 0`). -/
def point : MutationTree 0 where
  parent := fun _ => 0
  parent_zero := rfl
  exists_iterate_parent_eq_zero _ := ⟨1, rfl⟩

private lemma children_point : point.children 0 = ∅ := by decide

/-- The term of the root recurrence for the empty ordering at `H ≥ 0` is `θ_0 e^{-θ_0 H}`: the
root has no children, so its only time is `t_0 = 0`. -/
theorem rootRecurrence_point (θ : Fin 1 → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    rootRecurrence point θ [] H = θ 0 * exp (-(θ 0 * H)) := by
  rw [rootRecurrence]
  convert csSup_singleton (θ 0 * exp (-(θ 0 * H))) using 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, children_point, Finset.prod_empty,
    mul_one]
  constructor
  · rintro ⟨t, ht, -, -, rfl⟩
    simp [cloneFactor, birthPairs, ht]
  · rintro rfl
    exact ⟨fun _ => 0, rfl, fun _ _ => le_rfl, hH, by simp [cloneFactor, birthPairs]⟩

/-- The optimal likelihood of the one-node tree at `H ≥ 0` is `θ_0 e^{-θ_0 H}`. -/
theorem optimalLikelihood_point (θ : Fin 1 → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    optimalLikelihood point θ 0 H = θ 0 * exp (-(θ 0 * H)) := by
  rw [optimalLikelihood]
  convert csSup_singleton (θ 0 * exp (-(θ 0 * H))) using 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, t, hσ, ⟨ht, -⟩, rfl⟩
    have hnil : σ 0 = [] := by
      rcases hl : σ 0 with _ | ⟨c, l⟩
      · rfl
      · have hc := ((hσ 0).2 c).1 (by rw [hl]; simp)
        rw [children_point] at hc
        simp at hc
    rw [subtreeLikelihood, point.subtree_zero, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one,
      hnil]
    simp [cloneFactor, birthPairs, ht]
  · rintro rfl
    refine ⟨fun _ => [], fun _ => 0, ?_, ⟨rfl, fun _ _ => ⟨le_rfl, hH, fun _ _ => le_rfl⟩⟩, ?_⟩
    · unfold IsBirthOrdering IsChildOrdering; decide
    · rw [subtreeLikelihood, point.subtree_zero, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
      simp [cloneFactor, birthPairs]

/-- With the empty orderings and the time `t_0 = 0`, the one-node tree is optimal at every
`H ≥ 0` (non-vacuity of `IsOptimalAt`). -/
example (θ : Fin 1 → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    IsOptimalAt point θ 0 H (fun _ => []) (fun _ => 0) := by
  refine ⟨?_, ⟨rfl, fun _ _ => ⟨le_rfl, hH, fun _ _ => le_rfl⟩⟩, ?_⟩
  · unfold IsBirthOrdering IsChildOrdering; decide
  · rw [optimalLikelihood_point θ hH, subtreeLikelihood, point.subtree_zero, Fin.prod_univ_succ,
      Fin.prod_univ_zero, mul_one]
    simp [cloneFactor, birthPairs]

/-- The recurrence of item 1 of the stability statement on the one-node tree: the empty list is
the only ordering of the root's children, and its term of the recurrence is the optimal
likelihood. -/
example (θ : Fin 1 → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    optimalLikelihood point θ 0 H =
      sSup ((fun σ₀ => rootRecurrence point θ σ₀ H) '' {σ₀ | IsChildOrdering point 0 σ₀}) := by
  have hs : {σ₀ | IsChildOrdering point 0 σ₀} = {[]} := by
    ext l
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, hl⟩
      rcases l with _ | ⟨c, l⟩
      · rfl
      · have hc := (hl c).1 (by simp)
        rw [children_point] at hc
        simp at hc
    · rintro rfl
      unfold IsChildOrdering; decide
  simp only [hs, Set.image_singleton, csSup_singleton]
  rw [optimalLikelihood_point θ hH, rootRecurrence_point θ hH]

end DomainsTest.Biology.CancerGenomics.PoissonMutationTreeLikelihood
