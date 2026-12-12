/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.EndpointMapMultigraph.SpectralApproximation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

namespace EndpointMapMultigraphSpectralApproximationTest

open EndpointMapMultigraph Matrix

private def half : Set.Ioo (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩

-- Two parallel unit edges versus a single unit edge in the opposite orientation.
private def parallelPair : WeightedPresentation (Fin 2) (Fin 2) :=
  ⟨fun _ => 0, fun _ => 1, fun _ => 1, fun _ => zero_le_one⟩

private def singleEdge : WeightedPresentation (Fin 2) Unit :=
  ⟨fun _ => 1, fun _ => 0, fun _ => 1, fun _ => zero_le_one⟩

private theorem single_approximates_pair : singleEdge.IsSpectralApproximation parallelPair half := by
  intro x
  simp only [dotProduct_mulVec_laplacian, parallelPair, singleEdge, half, Fin.sum_univ_two,
    Fintype.sum_unique, one_mul]
  constructor <;> nlinarith [sq_nonneg (x 0 - x 1)]

example : singleEdge.IsCutApproximation parallelPair half :=
  single_approximates_pair.isCutApproximation

-- At {0}, the cut weights are 2 and 1. The forward lower bound is tight, but swapping
-- the graphs would require 2 ≤ 3/2.
example : ¬ parallelPair.IsCutApproximation singleEdge half := by
  intro h
  have upper := (h {0}).2
  norm_num [cut, Finset.sum_filter, parallelPair, singleEdge, half, Fin.sum_univ_two] at upper

-- The edge order in the triangle is 01, 02, 12.
private def triangle (w : Fin 3 → ℝ) (hw : 0 ≤ w) : WeightedPresentation (Fin 3) (Fin 3) :=
  ⟨![0, 0, 1], ![1, 2, 2], w, hw⟩

private def unitTriangle := triangle (fun _ => 1) fun _ => zero_le_one

private def pathInTriangle := triangle ![2, 0, 1] (by intro i; fin_cases i <;> norm_num)

-- Every cut is within the prescribed factors, even where an original edge now has weight zero.
example : pathInTriangle.IsCutApproximation unitTriangle half := by
  intro S
  simp only [unitTriangle, pathInTriangle, triangle, half, cut, Finset.sum_filter,
    Fin.sum_univ_three]
  by_cases h₀ : 0 ∈ S <;> by_cases h₁ : 1 ∈ S <;> by_cases h₂ : 2 ∈ S <;>
    norm_num [h₀, h₁, h₂]

-- The potential (2, -1, 1) is not a cut indicator. Its energies 14 and 22 violate 22 ≤ 21.
example : ¬ pathInTriangle.IsSpectralApproximation unitTriangle half := by
  intro h
  have upper := (h ![2, -1, 1]).2
  norm_num [dotProduct_mulVec_laplacian, unitTriangle, pathInTriangle, triangle, half,
    Fin.sum_univ_three] at upper

-- Weights 2 and 3 in series; the loop of weight 11 at the middle contributes nothing.
private def left : Fin 3 → Fin 3 := ![0, 1, 1]
private def right : Fin 3 → Fin 3 := ![1, 2, 1]
private def weights : Fin 3 → ℝ := ![2, 3, 11]
private def terminals : Finset (Fin 3) := {0, 2}
private def volt (i : terminals) : ℝ := if i.val = 0 then 0 else 1

private theorem positive (e : Fin 3) : 0 < weights e := by fin_cases e <;> norm_num [weights]

private theorem path_connected : (underlyingGraph left right).Connected := by
  have e₀ : (underlyingGraph left right).Adj 0 1 :=
    underlyingGraph_adj_of_ne left right (e := 0) (by decide)
  have e₁ : (underlyingGraph left right).Adj 1 2 :=
    underlyingGraph_adj_of_ne left right (e := 1) (by decide)
  have reach (v : Fin 3) : (underlyingGraph left right).Reachable 1 v := by
    fin_cases v
    · exact e₀.symm.reachable
    · exact .rfl
    · exact e₁.reachable
  exact ⟨fun u v ↦ (reach u).symm.trans (reach v)⟩

-- The variational formula gives 6/5, not the sum of the two conductances. The harmonic
-- interior potential is 3/5 for terminal potentials 0 and 1.
private theorem series_energy :
    volt ⬝ᵥ (schurComplementOnto (laplacian left right weights) terminals *ᵥ volt) = 6 / 5 := by
  have least := schurComplementOnto_energy_isLeast left right weights path_connected positive
    terminals (by decide) volt
  have energy (z : Fin 3 → ℝ) : z ⬝ᵥ (laplacian left right weights *ᵥ z) =
      2 * (z 0 - z 1) ^ 2 + 3 * (z 1 - z 2) ^ 2 := by
    simp [dotProduct_mulVec_laplacian, Fin.sum_univ_three, left, right, weights]
  apply le_antisymm
  · apply least.2; refine ⟨![0, 3 / 5, 1], ?_, ?_⟩
    · rintro ⟨i, hi⟩
      rcases (show i = 0 ∨ i = 2 by simpa [terminals] using hi) with rfl | rfl <;> norm_num [volt]
    · norm_num [energy]
  · obtain ⟨z, hz, eq⟩ := least.1
    have h₀ : z 0 = 0 := hz ⟨0, by decide⟩
    have h₂ : z 2 = 1 := hz ⟨2, by decide⟩
    rw [← eq, energy, h₀, h₂]; nlinarith [sq_nonneg (z 1 - 3 / 5)]

-- At tolerance 1/2 the edgeless candidate violates the lower spectral inequality.
example (h₁ h₂ : Empty → ↥terminals) (w : Empty → ℝ) :
    ¬ IsSpectralVertexSparsifier left right weights terminals h₁ h₂ w (1 / 2) := by
  intro spec
  obtain ⟨_, _, test⟩ := schurComplement_spectralVertexSparsifier left right weights path_connected
    positive terminals (by decide) (by decide) h₁ h₂ w (fun e ↦ e.elim) (1 / 2) (by norm_num)
    (by norm_num)
  have h := (test.mp spec).1.dotProduct_mulVec_nonneg volt
  simp only [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    smul_eq_mul, series_energy] at h
  rw [dotProduct_mulVec_laplacian] at h; norm_num at h

-- When all vertices are terminals the grounded block is empty but still positive definite.
example : ((laplacian left right weights).submatrix
    (Subtype.val : ↥(Finset.univ \ (Finset.univ : Finset (Fin 3))) → Fin 3) Subtype.val).PosDef :=
  nonterminal_laplacian_posDef left right weights path_connected positive _ Finset.univ_nonempty

-- With only one terminal the constant extension has energy zero, even for a nonzero
-- prescribed voltage. The terminal Schur complement need not be positive definite.
example (c : ℝ) :
    let x := fun _ : ↥({0} : Finset (Fin 3)) ↦ c
    x ⬝ᵥ (schurComplementOnto (laplacian left right weights) {0} *ᵥ x) = 0 := by
  let T : Finset (Fin 3) := {0}
  let x := fun _ : T ↦ c
  have least := schurComplementOnto_energy_isLeast left right weights path_connected positive
    T (by simp [T]) x
  apply le_antisymm
  · exact least.2 ⟨fun _ ↦ c, fun _ ↦ rfl, by simp [dotProduct_mulVec_laplacian]⟩
  · obtain ⟨z, _, eq⟩ := least.1
    rw [← eq, dotProduct_mulVec_laplacian]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (positive e).le (sq_nonneg _)

end EndpointMapMultigraphSpectralApproximationTest
