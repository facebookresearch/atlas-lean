/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.MutationRecombination
import Mathlib.Tactic.NormNum

/-!
# A two-site test of mutation–recombination convergence

Both letters mutate at unit rate. Substrings are copied at unit rate, including exchanges on
a single site. The limiting law assigns weight one quarter to each of the four genomes.
-/

namespace DomainsTest.Biology.PopulationGenetics.MutationRecombination

open WantedExt.Biology.MutationRecombinationWanted
open Convexity Filter Topology
open scoped BigOperators

private def mutation : Fin 2 → Bool → Bool → ℝ := fun _ _ _ => 1

private def similarity : Similarity Bool 2 := fun _ _ _ => 1

private def pair : Fin 2 → Genome Bool 2 := fun j _ => decide (j = 1)

private lemma stationary_letter_weight (p : StdSimplex ℝ Bool)
    (hp : ∀ b : Bool, ∑ a : Bool, (p.weights a - p.weights b) = 0) (b : Bool) :
    p.weights b = 1 / 2 := by
  have hs := p.total
  change p.weights.sum (fun _ r => r) = 1 at hs
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_bool] at hs
  have he := hp b
  rw [Fintype.sum_bool] at he
  linarith

example :
    ∃ q : StdSimplex ℝ (Genome Bool 2),
      (∀ x, q.weights x = 1 / 4) ∧
      (∀ p : StdSimplex ℝ (Genome Bool 2),
        (∀ x, rhs mutation 1 similarity p.weights x = 0) ↔ p = q) ∧
      (∃ μ : ℝ → StdSimplex ℝ (Genome Bool 2),
        μ 0 = StdSimplex.single (R := ℝ) (fun _ => false) ∧
        IsSolution mutation 1 similarity μ ∧ Tendsto μ atTop (𝓝 q)) ∧
      (∀ N : ℕ, ∃ ρ : StdSimplex ℝ (Population Bool 2 N),
        IsStationary mutation 1 similarity ρ) ∧
      ∀ ρ : (N : ℕ) → StdSimplex ℝ (Population Bool 2 N),
        (∀ N, IsStationary mutation 1 similarity (ρ N)) →
        Tendsto (fun N => deviationProbability (ρ N) q (1 / 8)) atTop (𝓝 0) ∧
        Tendsto (fun N => sampleProbability (ρ N) pair) atTop (𝓝 (1 / 16)) := by
  obtain ⟨q, heq, ⟨qs, hs, hprod⟩, hsol, hconv, hstationary, hlim⟩ :=
    mutation_recombination_global_convergence Bool 2 mutation 1 similarity
      (fun _ _ _ => zero_le_one)
      (fun _ _ _ => Relation.ReflTransGen.single zero_lt_one)
      zero_le_one (fun _ _ _ => zero_le_one) (fun _ _ _ => rfl)
  have hweight (x : Genome Bool 2) : q.weights x = 1 / 4 := by
    rw [hprod]
    have h (i : Fin 2) (b : Bool) : (qs i).weights b = 1 / 2 :=
      stationary_letter_weight (qs i) (fun a => by simpa only [mutation, one_mul] using hs i a) b
    simp only [h, Fin.prod_univ_two]
    norm_num
  obtain ⟨μ, hstart, hμ⟩ := hsol (StdSimplex.single (R := ℝ) (fun _ => false))
  refine ⟨q, hweight, heq, ⟨μ, hstart, hμ, hconv μ hμ⟩, hstationary, fun ρ hρ => ?_⟩
  obtain ⟨hdev, hsample⟩ := hlim ρ hρ
  refine ⟨hdev _ (by norm_num), ?_⟩
  have hs := hsample 2 pair
  rw [Fin.prod_univ_two, hweight, hweight] at hs
  norm_num at hs ⊢
  exact hs

end DomainsTest.Biology.PopulationGenetics.MutationRecombination
