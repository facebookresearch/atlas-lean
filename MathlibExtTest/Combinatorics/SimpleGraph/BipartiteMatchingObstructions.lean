/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.BipartiteMatchingObstructions
import MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
import Mathlib.Tactic.NormNum

/-! # Hall obstructions in small bipartite graphs -/

open Finset MeasureTheory Filter Topology
open MathlibExt.Combinatorics.SimpleGraph
open MathlibExt.Combinatorics.BipartiteMatching
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped _root_.unitInterval
namespace MathlibExtTest.BipartiteMatching

private abbrev G := Fin 3 × Fin 3 → Bool
private def stars : G := fun (i, j) ↦ decide ((i = 2) ≠ (j = 2))
private instance matchDec {n : ℕ} (w : Fin n × Fin n → Bool) : Decidable (HasMatching w) :=
  inferInstanceAs (Decidable (∃ e : Equiv.Perm (Fin n), ∀ x, w (x, e x) = true))
private instance isoDec {n : ℕ} (w : Fin n × Fin n → Bool) : Decidable (NoIsolate w) :=
  inferInstanceAs (Decidable ((∀ x, ∃ y, w (x, y) = true) ∧ ∀ y, ∃ x, w (x, y) = true))

-- The two disjoint stars have no perfect matching and have minimum degree one.
-- Neither side has a deficient set of size at most floor(3/2); both have one of size two.
example : NoIsolate stars ∧ ¬ HasMatching stars ∧
    (∀ b (s : Finset (Fin 3)), s.card ≤ 1 → s.card ≤ (neighbors stars b s).card) ∧
    (∀ b, (neighbors stars b {0, 1}).card = 1) := by decide +kernel

example : ¬ ∃ M : (graphOf stars).Subgraph, M.IsPerfectMatching :=
  fun h ↦ (by decide +kernel : ¬ HasMatching stars) ((matching_iff stars).mpr h)

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private noncomputable abbrev μ := randomSubsetLaw (fun _ : Fin 3 × Fin 3 ↦ half)
private lemma uniform (P : G → Prop) [DecidablePred P] :
    μ.real {w | P w} = ((univ.filter P).card : ℝ) / 512 := by
  have atom (w : G) : μ.real {w} = 1 / 512 := by
    rw [randomSubsetLaw_real_singleton]
    have v (e) : (if w e then (half : ℝ) else 1 - half) = 1 / 2 := by
      cases w e <;> norm_num [half]
    simp only [v, prod_const, card_univ, Fintype.card_prod, Fintype.card_fin]; norm_num
  rw [show {w | P w} = (↑(univ.filter P) : Set G) by ext; simp, ← sum_measureReal_singleton]
  simp [atom, div_eq_mul_inv]

private lemma eighteen : (univ.filter fun w : G ↦ NoIsolate w ∧ ¬ HasMatching w).card = 18 := by
  decide +kernel

-- Exact fair-graph mass (18 out of 512 matrices); the finite theorem gives a
-- genuine upper bound, not equality, because its witnesses may overlap.
example : μ.real {w | NoIsolate w ∧ ¬ HasMatching w} = 9 / 256 ∧
    μ.real {w | NoIsolate w ∧ ¬ HasMatching w} ≤ 9 / 32 := by
  constructor
  · rw [uniform, eighteen]; norm_num
  · have h := finite_bound (n := 3) half
    norm_num [half, witnessTerm, Nat.choose] at h; exact h

-- The bound also covers small n and degenerate probabilities, with no division by p.
example (p : I) : (randomSubsetLaw (fun _ : Fin 2 × Fin 2 ↦ p)).real
    {w | NoIsolate w ∧ ¬ HasMatching w} = 0 := by
  apply le_antisymm _ measureReal_nonneg
  simpa using finite_bound (n := 2) p

-- Every real offset can be realized by actual unit-interval probabilities. The
-- comparison concerns the canonical graph perfect-matching event, not connectivity.
example (c : ℝ) : ∃ p : ℕ → I, (∀ᶠ n : ℕ in atTop, (p n : ℝ) = (Real.log n + c) / n) ∧
    Tendsto (fun n : ℕ ↦ let μ := randomSubsetLaw (fun _ : Fin n × Fin n ↦ p n)
      μ.real {w | ∀ v, ∃ u, (graphOf w).Adj v u} -
      μ.real {w | ∃ M : (graphOf w).Subgraph, M.IsPerfectMatching}) atTop (𝓝 0) := by
  obtain ⟨p, hp⟩ :=
    RandomGraphIsolatedVertices.exists_prob_eventually_eq c
  refine ⟨p, hp, ?_⟩
  simpa only [← matching_iff, ← noIsolate_iff] using critical_gap c p
    (RandomGraphIsolatedVertices.tendsto_mul_sub_log_of_eventually_eq c _ hp)

end MathlibExtTest.BipartiteMatching
