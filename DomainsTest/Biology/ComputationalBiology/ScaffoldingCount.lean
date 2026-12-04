/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ScaffoldingCount

namespace Domains.Biology.ComputationalBiology.ScaffoldingCount

open Finset
open scoped Nat

-- Small values of `f(n, p)` from the closed form: two contigs make one chromosome in `4` ways
-- (one adjacency between any end of one and any end of the other), and three contigs make one
-- chromosome in `3! / 2 · 2 ^ 3 = 24` ways (orders up to reversal, and orientations).
example : scaffoldingCount 2 1 = 4 := by rw [scaffoldingCount_eq]; rfl
example : scaffoldingCount 3 1 = 24 := by rw [scaffoldingCount_eq]; rfl
example : scaffoldingCount 3 2 = 12 := by rw [scaffoldingCount_eq]; rfl
example : scaffoldingCount 4 2 = 144 := by rw [scaffoldingCount_eq]; rfl
example : scaffoldingCount 4 4 = 1 := scaffoldingCount_self 4
example : scaffoldingCount 2 3 = 0 := scaffoldingCount_eq_zero_of_lt (by decide)
example : scaffoldingCount 3 0 = 0 := scaffoldingCount_zero (by decide)

-- The factorial form agrees: `4! / 2! · 2 ^ 2 · C(3, 1) = 144`.
example : scaffoldingCount 4 2 = 4 ! / 2 ! * 2 ^ (4 - 2) * Nat.choose (4 - 1) (2 - 1) :=
  scaffoldingCount_eq_factorial (by decide) (by decide)

-- Reachability in the contig graph stays within a contig.
theorem fst_eq_of_reachable_contigGraph {n : ℕ} {x y : Fin n × Bool}
    (h : (contigGraph n).Reachable x y) : x.1 = y.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h _ ih => exact h.1.trans ih

-- One adjacency between the right end of contig `0` and the left end of contig `1` is a
-- scaffolding of two contigs into one chromosome.
example : IsScaffolding 2 1 {s(((0 : Fin 2), true), ((1 : Fin 2), false))} := by
  have h₀ : Admissible (∅ : Finset (Sym2 (Fin 2 × Bool))) :=
    (isScaffolding_iff.mp (mem_scaffoldings.mp
      (by rw [scaffoldings_self]; exact mem_singleton_self _))).1
  have hr : ¬ (genomeGraph (∅ : Finset (Sym2 (Fin 2 × Bool)))).Reachable
      ((0 : Fin 2), true) ((1 : Fin 2), false) := by
    rw [genomeGraph_empty]
    intro h
    exact absurd (fst_eq_of_reachable_contigGraph h) (by decide)
  have h := (h₀.insert (by simp [IsTelomere]) (by simp [IsTelomere]) hr).1
  rw [isScaffolding_iff]
  exact ⟨by simpa using h, rfl⟩

-- An adjacency joining the two ends of one contig is never part of a scaffolding.
example (p : ℕ) : ¬ IsScaffolding 1 p {s(((0 : Fin 1), false), ((0 : Fin 1), true))} :=
  fun h => h.1 _ _ (mem_singleton_self _) rfl

-- Two adjacencies closing contigs `0` and `1` into a circle are not a scaffolding.
example (p : ℕ) : ¬ IsScaffolding 2 p
    {s(((0 : Fin 2), true), ((1 : Fin 2), false)),
      s(((1 : Fin 2), true), ((0 : Fin 2), false))} := by
  intro h
  obtain ⟨hS, hcard⟩ := isScaffolding_iff.mp h
  have hC := hS.card_add_card_connectedComponent
  have hpos : 0 < Nat.card (genomeGraph
      {s(((0 : Fin 2), true), ((1 : Fin 2), false)),
        s(((1 : Fin 2), true), ((0 : Fin 2), false))}).ConnectedComponent :=
    Nat.card_pos
  have h2 : ({s(((0 : Fin 2), true), ((1 : Fin 2), false)),
      s(((1 : Fin 2), true), ((0 : Fin 2), false))} : Finset (Sym2 (Fin 2 × Bool))).card = 2 := by
    decide
  omega

-- With three contigs and one chromosome, an adjacency between two given contig ends has prior
-- probability `(3 - 1) / (2 · 3 · 2) = 1 / 6`, and two single-gene contigs are joined with
-- probability `4 / 6`.
example : adjacencyProbability 3 1 ((0 : Fin 3), true) ((1 : Fin 3), false) = 1 / 6 := by
  rw [(counting_scaffoldings_and_prior_adjacency_probability.2.2.2.1 3 1 _ _ (by decide)
    (by decide) (by decide)).2.2]
  norm_num

example : adjacencyProbability 3 1 ((0 : Fin 3), true) ((1 : Fin 3), false) =
    (scaffoldingCount 2 1 : ℝ) / scaffoldingCount 3 1 :=
  (counting_scaffoldings_and_prior_adjacency_probability.2.2.2.1 3 1 _ _ (by decide)
    (by decide) (by decide)).2.1

example : geneAdjacencyProbability 3 1 (fun _ => 1) ((0 : Fin 3), 0) ((1 : Fin 3), 0) = 2 / 3 := by
  rw [counting_scaffoldings_and_prior_adjacency_probability.2.2.2.2.1 3 1 (fun _ => 1) 0 1 0 0
    (by decide) (by decide) (by decide) (by decide) (Or.inl rfl) (by decide) (Or.inl rfl)]
  norm_num [rho]

-- A gene at an end of a contig of three genes and a single-gene contig: `ρ = 2`.
example : geneAdjacencyProbability 3 1 ![3, 1, 1] ((0 : Fin 3), 2) ((1 : Fin 3), 0) = 1 / 3 := by
  rw [counting_scaffoldings_and_prior_adjacency_probability.2.2.2.2.1 3 1 ![3, 1, 1] 0 1 2 0
    (by decide) (by decide) (by decide) (by decide) (Or.inr rfl) (by decide) (Or.inl rfl)]
  norm_num [rho]

-- A completely assembled genome: no adjacency between contigs, and the data adjacencies only.
example : adjacencyProbability 2 2 ((0 : Fin 2), true) ((1 : Fin 2), false) = 0 :=
  counting_scaffoldings_and_prior_adjacency_probability.2.2.2.2.2.1 2 _ _

example : geneAdjacencyProbability 2 2 ![3, 1] ((0 : Fin 2), 1) ((0 : Fin 2), 2) = 1 :=
  (counting_scaffoldings_and_prior_adjacency_probability.2.2.2.2.2.2.1 2 ![3, 1] _ _).1
    ⟨rfl, by decide, by decide, Or.inl rfl⟩

example : geneAdjacencyProbability 2 2 ![3, 1] ((0 : Fin 2), 2) ((1 : Fin 2), 0) = 0 :=
  (counting_scaffoldings_and_prior_adjacency_probability.2.2.2.2.2.2.1 2 ![3, 1] _ _).2
    (fun h => absurd h.1 (by decide))

#print axioms counting_scaffoldings_and_prior_adjacency_probability

end Domains.Biology.ComputationalBiology.ScaffoldingCount
