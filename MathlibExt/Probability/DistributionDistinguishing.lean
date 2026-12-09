/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Distribution distinguishing problems

A distribution distinguishing problem is a null law and an alternative law on the same observation
type. An indexed family can vary its observation type with the index. No computation model,
encoding, or resource bound is assumed.

## Main definitions

* `DistinguishingProblem.law` selects the null law for `false` and the alternative law for `true`.
* `DistinguishingProblem.experiment` samples from the selected law and runs a randomized test that
  sees only the observation.
* `DistinguishingProblem.acceptance` is the probability that the test outputs `true`, as a real
  number. `DistinguishingProblem.advantage` is the absolute difference in acceptance probabilities.
* `DistinguishingProblem.map` and `DistinguishingProblem.bind` apply a common deterministic map or
  discrete Markov kernel to both laws, respectively.

## Main results

* `DistinguishingProblem.experiment_map` and `DistinguishingProblem.experiment_bind` say that
  testing after a transformation is equivalent to composing the transformation with the test.
* `DistinguishingProblem.advantage_map` and `DistinguishingProblem.advantage_bind` give the
  corresponding equalities for the advantages of these tests.

## Background references

* O. Goldreich, *Computational Complexity: A Conceptual Perspective*,
  Cambridge University Press, 2008.
* D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023.
-/

public section

universe u v

namespace ProbabilityTheory

/-- A distribution distinguishing problem consists of two discrete probability laws on the same
observation type `X`. Both are normalized PMFs; the type `X` itself need not be countable. -/
structure DistinguishingProblem (X : Type u) where
  /-- The law of the observation under the null hypothesis. -/
  null : PMF X
  /-- The law of the observation under the alternative hypothesis. -/
  alternative : PMF X

namespace DistinguishingProblem

variable {X : Type u} {Y : Type v}

/-- The observation law selected by the hypothesis bit. -/
def law (P : DistinguishingProblem X) : Bool → PMF X
  | false => P.null
  | true => P.alternative

@[simp]
theorem law_false (P : DistinguishingProblem X) : P.law false = P.null := by
  simp only [law]

@[simp]
theorem law_true (P : DistinguishingProblem X) : P.law true = P.alternative := by
  simp only [law]

/-- Sample an observation under hypothesis `c`, then run the test on that observation. -/
noncomputable def experiment (P : DistinguishingProblem X) (c : Bool) (A : X → PMF Bool) :
    PMF Bool :=
  (P.law c).bind A

theorem experiment_eq (P : DistinguishingProblem X) (c : Bool) (A : X → PMF Bool) :
    P.experiment c A = (P.law c).bind A := by
  simp only [experiment]

/-- The probability that the test outputs `true`. This PMF mass is finite, so it is taken in `ℝ`. -/
noncomputable def acceptance (P : DistinguishingProblem X) (c : Bool) (A : X → PMF Bool) : ℝ :=
  (P.experiment c A true).toReal

theorem acceptance_eq (P : DistinguishingProblem X) (c : Bool) (A : X → PMF Bool) :
    P.acceptance c A = (P.experiment c A true).toReal := by
  simp only [acceptance]

/-- The absolute difference between the alternative and null acceptance probabilities. -/
noncomputable def advantage (P : DistinguishingProblem X) (A : X → PMF Bool) : ℝ :=
  |P.acceptance true A - P.acceptance false A|

theorem advantage_eq (P : DistinguishingProblem X) (A : X → PMF Bool) :
    P.advantage A = |P.acceptance true A - P.acceptance false A| := by
  simp only [advantage]

/-- Push both observation laws forward by the same function. -/
noncomputable def map (P : DistinguishingProblem X) (f : X → Y) : DistinguishingProblem Y where
  null := P.null.map f
  alternative := P.alternative.map f

/-- Apply the same discrete Markov kernel to both observation laws. -/
noncomputable def bind (P : DistinguishingProblem X) (K : X → PMF Y) : DistinguishingProblem Y where
  null := P.null.bind K
  alternative := P.alternative.bind K

@[simp]
theorem map_null (P : DistinguishingProblem X) (f : X → Y) : (P.map f).null = P.null.map f := by
  simp only [map]

@[simp]
theorem map_alternative (P : DistinguishingProblem X) (f : X → Y) :
    (P.map f).alternative = P.alternative.map f := by
  simp only [map]

@[simp]
theorem bind_null (P : DistinguishingProblem X) (K : X → PMF Y) :
    (P.bind K).null = P.null.bind K := by
  simp only [bind]

@[simp]
theorem bind_alternative (P : DistinguishingProblem X) (K : X → PMF Y) :
    (P.bind K).alternative = P.alternative.bind K := by
  simp only [bind]

@[simp]
theorem law_map (P : DistinguishingProblem X) (f : X → Y) (c : Bool) :
    (P.map f).law c = (P.law c).map f := by
  cases c <;> simp only [law_false, law_true, map_null, map_alternative]

@[simp]
theorem law_bind (P : DistinguishingProblem X) (K : X → PMF Y) (c : Bool) :
    (P.bind K).law c = (P.law c).bind K := by
  cases c <;> simp only [law_false, law_true, bind_null, bind_alternative]

theorem experiment_map (P : DistinguishingProblem X) (f : X → Y) (c : Bool) (B : Y → PMF Bool) :
    (P.map f).experiment c B = P.experiment c (B ∘ f) := by
  simp only [experiment_eq, law_map, PMF.bind_map]

theorem experiment_bind (P : DistinguishingProblem X) (K : X → PMF Y) (c : Bool)
    (B : Y → PMF Bool) :
    (P.bind K).experiment c B = P.experiment c (fun x ↦ (K x).bind B) := by
  simp only [experiment_eq, law_bind, PMF.bind_bind]

theorem advantage_map (P : DistinguishingProblem X) (f : X → Y) (B : Y → PMF Bool) :
    (P.map f).advantage B = P.advantage (B ∘ f) := by
  simp only [advantage_eq, acceptance_eq, experiment_map]

theorem advantage_bind (P : DistinguishingProblem X) (K : X → PMF Y) (B : Y → PMF Bool) :
    (P.bind K).advantage B = P.advantage (fun x ↦ (K x).bind B) := by
  simp only [advantage_eq, acceptance_eq, experiment_bind]

end DistinguishingProblem
end ProbabilityTheory
