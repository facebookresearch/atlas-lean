/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCube
public import MathlibExt.Combinatorics.SimpleGraph.PlantedClique
public import Mathlib.Algebra.Module.Pi

/-! # Pseudo-calibration for planted clique -/

@[expose] public section

namespace MathlibExt.Logic.PseudoCalibrationWanted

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
by planting all edges inside the selected set. Valid probability parameters satisfy
`0 < n` and `0 ≤ ω ≤ n`; the subset has expected size `ω`. -/
noncomputable def plantedMean (n : ℕ) (ω : ℝ)
    (f : SimpleGraph (Fin n) → Finset (Fin n) → ℝ) : ℝ :=
  ∑ K : Finset (Fin n),
    (ω / n) ^ K.card * (1 - ω / n) ^ (n - K.card) *
      ∑ G, ((SimpleGraph.plantedCliqueModel n).conditionalLaw K G).toReal * f G K

/-- Fourier coefficient retained precisely when its vertex support meets the cutoff. -/
noncomputable def truncatedCoefficient (n : ℕ) (ω : ℝ) (τ : ℕ)
    (S : Finset (Fin n)) (T : Finset (Fin (edgeCount n))) : ℝ :=
  if (vertices n T ∪ S).card ≤ τ then (ω / n) ^ (vertices n T ∪ S).card else 0

/-- Candidate planted-clique moment reconstructed from its truncated Fourier expansion. -/
noncomputable def moment (n : ℕ) (ω : ℝ) (τ : ℕ) (S : Finset (Fin n))
    (G : SimpleGraph (Fin n)) : ℝ :=
  ∑ T, truncatedCoefficient n ω τ S T * character n T G

/-- Linear extension of the candidate moments to multilinear polynomials of degree at most
`d`, represented by their monomial coefficients. -/
noncomputable def pseudoExpectation (n d : ℕ) (ω : ℝ) (τ : ℕ)
    (G : SimpleGraph (Fin n)) : (Monomial n d → ℝ) →ₗ[ℝ] ℝ :=
  ∑ S, moment n ω τ S.val G • LinearMap.proj S

/-- Pseudo-calibration for planted clique: the reconstructed moments have the normalized
Fourier coefficients of the independent-inclusion planted law on retained terms, and zero
coefficients beyond the vertex cutoff. The planted mixed moment is
`(ω / n) ^ |V(T) ∪ S|`. Consequently the null average of the linear pseudo-expectation fools
every test whose nonzero Fourier terms satisfy `|S| ≤ d` and `|V(T) ∪ S| ≤ τ`.
Here the degree bound is built into `Monomial n d`. The conditions `0 < n` and `0 ≤ ω ≤ n`
ensure that the independent-inclusion law is a probability distribution.

The cutoff counts vertices: a matching touching more than `τ` vertices is excluded regardless
of its edge degree. For `S = ∅`, its averaged truncated moment against its character is zero,
whereas its planted moment is positive when `ω > 0`.

Source: B. Barak, S. B. Hopkins, J. A. Kelner, P. K. Kothari, A. Moitra and A. Potechin,
*A nearly tight sum-of-squares lower bound for the planted clique problem*, SIAM Journal on
Computing 48(2), 2019, https://doi.org/10.1137/17M1138236; arXiv:1604.03084v2, §2.1,
Definition 5.1, Lemmas 5.2–5.3 and Appendix A.1 (with its vertex cutoff).
-/
public theorem_wanted pseudoCalibration (n d τ : ℕ) (ω : ℝ)
    (hn : 0 < n) (hω : 0 ≤ ω) (hωn : ω ≤ n) :
    (∀ (S : Monomial n d) (T : Finset (Fin (edgeCount n))),
      BooleanCube.boolFourierCoeff (edgeCount n)
          (fun b => moment n ω τ S.val (graphOfCube n b)) T =
        (if (vertices n T ∪ S.val).card ≤ τ then
          plantedMean n ω (fun G K => character n T G * monomialValue n S.val K)
        else 0) ∧
      plantedMean n ω (fun G K => character n T G * monomialValue n S.val K) =
        (ω / n) ^ (vertices n T ∪ S.val).card ∧
      nullMean n (fun G => moment n ω τ S.val G * character n T G) =
        truncatedCoefficient n ω τ S.val T) ∧
    (∀ c : Monomial n d → Finset (Fin (edgeCount n)) → ℝ,
      (∀ S T, c S T ≠ 0 → (vertices n T ∪ S.val).card ≤ τ) →
      nullMean n (fun G =>
        pseudoExpectation n d ω τ G (fun S => ∑ T, c S T * character n T G)) =
      plantedMean n ω (fun G K =>
        polynomialValue n d (fun S => ∑ T, c S T * character n T G) K))

end MathlibExt.Logic.PseudoCalibrationWanted
