/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

@[expose] public section

namespace MathlibExt.Economics.ExpectedUtility.AffineTransformationsWanted

open Convexity

/-- Positive affine transformations preserve expected-utility representation over a finite
outcome type: for `a > 0` and real `b`, `a * u + b` represents the same preference, and its
expectation at every lottery `p` is `a * expectedUtility u p + b`.

Strictly increasing transformations need not preserve representation. On `Fin 3`, utilities
`0, 1, 2` make the equal mixture of outcomes `0` and `2` indifferent to the sure outcome `1`.
Cubing is strictly increasing and non-affine, but changes their expectations from `1, 1` to
`4, 1`, giving a strict preference and failing to represent the original relation.

Source: A. Rubinstein, *Lecture Notes in Microeconomic Theory*, Princeton University Press,
Lecture 8 (Expected utility), section “The vNM utilities are unique up to positive affine
transformation”. No nonemptiness or nondegeneracy assumption is needed. -/
public theorem_wanted expectedUtility_affine_invariance_and_cubic_counterexample :
    (∀ (X : Type*) [Fintype X]
      (R : StdSimplex ℝ X → StdSimplex ℝ X → Prop) (u : X → ℝ),
      IsExpectedUtilityRepresentation R u → ∀ (a b : ℝ), 0 < a →
        IsExpectedUtilityRepresentation R (fun x => a * u x + b) ∧
        ∀ p : StdSimplex ℝ X,
          expectedUtility (fun x => a * u x + b) p = a * expectedUtility u p + b) ∧
    (let u : Fin 3 → ℝ := ![0, 1, 2]
     let f : ℝ → ℝ := fun t => t ^ 3
     let p : StdSimplex ℝ (Fin 3) := mix (1 / 2) (by norm_num) (by norm_num)
       (StdSimplex.single 0) (StdSimplex.single 2)
     let q : StdSimplex ℝ (Fin 3) := StdSimplex.single 1
     let R : StdSimplex ℝ (Fin 3) → StdSimplex ℝ (Fin 3) → Prop :=
       fun r s => expectedUtility u s ≤ expectedUtility u r
     StrictMono f ∧ (¬ ∃ a b : ℝ, ∀ t : ℝ, f t = a * t + b) ∧
       expectedUtility u p = 1 ∧ expectedUtility u q = 1 ∧
       expectedUtility (f ∘ u) p = 4 ∧ expectedUtility (f ∘ u) q = 1 ∧
       IsExpectedUtilityRepresentation R u ∧ (R p q ∧ R q p) ∧
       StrictPref (fun r s => expectedUtility (f ∘ u) s ≤ expectedUtility (f ∘ u) r) p q ∧
       ¬ IsExpectedUtilityRepresentation R (f ∘ u))

end MathlibExt.Economics.ExpectedUtility.AffineTransformationsWanted
