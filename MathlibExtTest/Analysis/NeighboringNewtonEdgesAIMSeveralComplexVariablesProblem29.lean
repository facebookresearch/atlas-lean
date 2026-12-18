/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

/-!
# Tests for the neighboring-edge counterexample

The refutation supplies a point in the unit ball where the original polynomial has a positive
semidefinite complex Hessian and the union truncation does not, with distinct extreme edges
meeting at a vertex.

Source: AIM workshop Emerging applications of complexity for CR mappings, problem list,
Plurisubharmonic polynomials, https://aimath.org/WWN/crmappings/crmappings.pdf, Problem 2
(B. Stensønes) and its remark; resolution: L. Simon and B. Stensønes, On Newton diagrams of
plurisubharmonic polynomials, J. Geom. Anal. (2018), arXiv:1710.01125, abstract and §4;
Definition 3.1 (Newton diagram, extreme edges), https://doi.org/10.1007/s12220-018-0092-5.
-/

namespace MathlibExtTest.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29

open MathlibExt.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29Wanted
open MetaMathlibExt
open scoped ComplexOrder

example : ∃ (P : MvPolynomial (Fin 4) ℂ) (E₁ E₂ : Set (ℕ × ℕ))
    (x : EuclideanSpace ℂ (Fin 2)),
    IsPlurisubharmonic P ∧ IsExtremeEdge P E₁ ∧ IsExtremeEdge P E₂ ∧
      E₁ ≠ E₂ ∧ (E₁ ∩ E₂).Nonempty ∧ ‖x‖ < 1 ∧
      (complexHessian (fun y => (evalZW P y).re) x).PosSemidef ∧
      ¬ (complexHessian (fun y => (evalZW (truncation P (E₁ ∪ E₂)) y).re) x).PosSemidef := by
  have h := neighboringEdgesTruncationPsh_refuted
  unfold neighboringEdgesTruncationPsh at h
  push Not at h
  obtain ⟨P, E₁, E₂, hP, hE₁, hE₂, hne, hmeet, hbad⟩ := h
  obtain ⟨x, hx, hfail⟩ := hbad 1 (by norm_num)
  exact ⟨P, E₁, E₂, x, hP, hE₁, hE₂, hne, hmeet, hx, hP.2 x, hfail⟩

end MathlibExtTest.Analysis.NeighboringNewtonEdgesAIMSeveralComplexVariablesProblem29
