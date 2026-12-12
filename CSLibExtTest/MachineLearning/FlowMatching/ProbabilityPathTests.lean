/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.FlowMatching.ProbabilityPath

/-!
# Probability-path interface tests

These clients check that the four flow-matching predicates expose their constituent conditions to
downstream modules, including the regularity shared by flow generation and the continuity equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.FlowMatching

variable {d : ℕ}
variable {u ψ ψInv : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

example (h : IsFlow u ψ) : IsAdmissibleVectorField u := h.1

example (h : GeneratesProbabilityPath u ψ ψInv p) : IsFlow u ψ := h.1

example (h : SatisfiesContinuityEquation u p) : IsAdmissibleVectorField u := h.1

example (h : GeneratesProbabilityPath u ψ ψInv p) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Function.LeftInverse (ψInv t) (ψ t) :=
  (h.2.1 t ht).1

example (h : SatisfiesContinuityEquation u p) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.Integrable (p t) :=
  (h.2.2.1 t ht).2.1

end Cslib.MachineLearning.FlowMatching
