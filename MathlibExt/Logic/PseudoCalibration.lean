/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique
public import Mathlib.Algebra.Module.Pi

/-! # Pseudo-calibration for planted clique: the construction

Edge coordinates of graphs on `Fin n`, edge characters, multilinear monomials, the null and
planted expectations, and the truncated pseudo-calibrated moments.
-/

@[expose] public section

namespace MathlibExt.Logic.PseudoCalibration

open scoped BigOperators

/-- Unordered pairs of distinct vertices. -/
abbrev Edge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- Number of edge coordinates. -/
noncomputable def edgeCount (n : ℕ) : ℕ := Fintype.card (Edge n)

/-- Enumeration of the unordered edge coordinates. -/
noncomputable def edgeAt (n : ℕ) : Fin (edgeCount n) ≃ Edge n :=
  (Fintype.equivFin (Edge n)).symm

/-- Vertices touched by a set of edge coordinates. -/
noncomputable def vertices (n : ℕ) (T : Finset (Fin (edgeCount n))) : Finset (Fin n) :=
  T.biUnion fun i => (edgeAt n i).val.toFinset

/-- Graph encoded by a cube point, with `true` meaning an edge is present. -/
noncomputable def graphOfCube (n : ℕ) (b : BooleanCube.BoolCube (edgeCount n)) :
    SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet {e | ∃ i, (edgeAt n i).val = e ∧ b i = true}

open Classical in
/-- Edge signs are `+1` for present edges and `−1` for absent edges. -/
noncomputable def graphCube (n : ℕ) (G : SimpleGraph (Fin n)) :
    BooleanCube.BoolCube (edgeCount n) :=
  fun i => decide ((edgeAt n i).val ∈ G.edgeSet)

/-- Product of edge signs over `T`. -/
noncomputable def character (n : ℕ) (T : Finset (Fin (edgeCount n)))
    (G : SimpleGraph (Fin n)) : ℝ :=
  BooleanCube.cubeChi (edgeCount n) T (graphCube n G)

/-- Monomials indexing multilinear polynomials of degree at most `d`. -/
abbrev Monomial (n d : ℕ) := {S : Finset (Fin n) // S.card ≤ d}

/-- The monomial `x_S` evaluated at the indicator of `K`. -/
noncomputable def monomialValue (n : ℕ) (S K : Finset (Fin n)) : ℝ :=
  if S ⊆ K then 1 else 0

/-- Evaluation of a multilinear polynomial represented by its monomial coefficients. -/
noncomputable def polynomialValue (n d : ℕ) (a : Monomial n d → ℝ)
    (K : Finset (Fin n)) : ℝ :=
  ∑ S, a S * monomialValue n S.val K

/-- Expectation under the fair random graph law. -/
noncomputable def nullMean (n : ℕ) (f : SimpleGraph (Fin n) → ℝ) : ℝ :=
  ∑ G, ((SimpleGraph.plantedCliqueModel n).nullLaw G).toReal * f G

/-- Expectation for independent inclusion of each vertex with probability `ω / n`, followed
by planting all edges inside the selected set. -/
noncomputable def plantedMean (n : ℕ) (ω : ℝ)
    (f : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) : ℝ :=
  ∑ K : Finset (Fin n),
    (ω / n) ^ K.card * (1 - ω / n) ^ (n - K.card) *
      ∑ G, ((SimpleGraph.plantedCliqueModel n).conditionalLaw K G).toReal * f G K

/-- The coefficient `(ω / n) ^ |V(T) ∪ S|` when `|V(T) ∪ S| ≤ τ`, and `0` otherwise, where
`V(T)` is the vertex set touched by `T`. -/
noncomputable def truncatedCoefficient (n : ℕ) (ω : ℝ) (τ : ℕ)
    (S : Finset (Fin n)) (T : Finset (Fin (edgeCount n))) : ℝ :=
  if (vertices n T ∪ S).card ≤ τ then (ω / n) ^ (vertices n T ∪ S).card else 0

/-- The candidate moment `∑ T, truncatedCoefficient n ω τ S T * character n T G` of the monomial
`x_S`, summed over all sets `T` of edge coordinates. -/
noncomputable def moment (n : ℕ) (ω : ℝ) (τ : ℕ) (S : Finset (Fin n))
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ T, truncatedCoefficient n ω τ S T * character n T G

/-- Linear extension of the candidate moments to multilinear polynomials of degree at most
`d`, represented by their monomial coefficients. -/
noncomputable def pseudoExpectation (n d : ℕ) (ω : ℝ) (τ : ℕ)
    (G : SimpleGraph (Fin n)) : (Monomial n d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ S, moment n ω τ S.val G • LinearMap.proj S

end MathlibExt.Logic.PseudoCalibration
