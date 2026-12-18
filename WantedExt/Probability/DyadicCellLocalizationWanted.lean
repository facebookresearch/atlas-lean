/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from openai/math at
3344da59991ed94f9ba711217b29c1d760badfa6:

* `lean/ComparatorChallenges/GaussianInformation.lean`, lines 11–94:
  the cube, chart, block experiment, finite histories and disclosures.
* `lean/ComparatorChallenges/GaussianFiniteEntropy.lean`, lines 10–31 and 105–117:
  the cell geometry, uniform reference and heavy and first-heavy predicates.

Licensed under the Apache License, Version 2.0 (see `lean/LICENSE` in openai/math).
Authors: OpenAI (project attribution in the pinned `lean/formalization.yaml`).
Pinned file-history author for both files: Anonymous.
No specific copyright holder is named in the cited files or applicable license notices.

The cited sources supply the adapted model definitions. The cell-volume and
probability-normalization proofs are part of the ATLAS development.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.DyadicCellLocalization

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.SubsphereRegression
open scoped BigOperators ENNReal RealInnerProductSpace

namespace MathlibExt.Probability.DyadicCellLocalization

/-- **Dyadic cell disclosures and Gaussian block localization.**

Graph: new.

This specification records the existing model definitions together with ATLAS's volume
and normalization identities. The half-open coordinate cube has normalized volume. A cell's
level and coordinate indices determine its half-open carrier and side length; the root has
level zero. Explicitly, `volume Q.carrier = ENNReal.ofReal (1 / (Real.sqrt n * 2 ^ Q.level)) ^ n`,
and its uniform law is volume conditioned on that carrier, with total mass one.

The chart appends the square root of one minus the squared Euclidean norm. Each block draws
`n / 16` independent standard Gaussian rows in dimension `n + 1`, feeds their exact
inner-product labels to a finite-state Markov rule, and uses only the preceding history to
choose that rule. Thus at `n = 16` there is one row with 17 coordinates. A block's singleton
state probability is the integral of `rule.val (rows, fun i ↦ ⟪rows i, chart z⟫) {w}` over the
Gaussian row law. The full-history likelihood is explicitly
`historyLikelihood rules z w = ∏ i : Fin t, (rules i (w.prefix i.isLt.le)).onSignal z {w i}`.

Disclosure validity is exactly joint measurability, finite range at every block, containment
of every cube point for every history, and nesting under history extension, including
histories of zero likelihood. The final level is zero at horizon zero and is the last
disclosed cell's level at positive horizon. For a supplied conditional probability law,
heaviness requires strict descent and mass strictly above `2 ^ (-n * ΔJ / 2)` with a real
exponent; first-heavy excludes any intermediate heavy ancestor. The predicate uses the
supplied conditional law directly; it does not condition an arbitrary input measure on the
starting cell. The uniform reference is volume conditioned on the cell, with no projection
density.

The probability-law hypothesis on `conditionalLaw` makes its real mass a probability.
Dimensions and horizons may be zero: coordinate products are empty at dimension zero,
cell volume is one, and no disclosure is evaluated at horizon zero. The square sum uses the
Euclidean norm, rather than the product space's supremum norm.

Sources: `GaussianInformation.lean`, lines 11–94, and `GaussianFiniteEntropy.lean`,
lines 10–31 and 103–182, at the pinned revision of `openai/math`:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianInformation.lean#L11-L94
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianFiniteEntropy.lean#L10-L31
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianFiniteEntropy.lean#L103-L182 -/
theorem_wanted dyadicCellLocalization_specification (n N t : ℕ) :
    (∀ z : Coordinate n, z ∈ initialCube n ↔ ∀ i : Fin n,
      -1 / (2 * Real.sqrt n) ≤ z i ∧ z i < 1 / (2 * Real.sqrt n)) ∧
    (cubePrior n = ProbabilityTheory.cond volume (initialCube n) ∧
      IsProbabilityMeasure (cubePrior n)) ∧
    (∀ Q : Cell n,
      (∀ z : Coordinate n, z ∈ Q.carrier ↔ ∀ i : Fin n,
        -1 / (2 * Real.sqrt n) + (Q.index i : ℝ) / (Real.sqrt n * 2 ^ Q.level) ≤ z i ∧
        z i < -1 / (2 * Real.sqrt n) +
          ((Q.index i : ℝ) + 1) / (Real.sqrt n * 2 ^ Q.level)) ∧
      volume Q.carrier = ENNReal.ofReal (1 / (Real.sqrt n * 2 ^ Q.level)) ^ n ∧
      uniformCell Q = ProbabilityTheory.cond volume Q.carrier ∧
      IsProbabilityMeasure (uniformCell Q)) ∧
    ((rootCell n).level = 0 ∧ (rootCell n).carrier = initialCube n) ∧
    (∀ z : Coordinate n,
      (∀ i : Fin n, chart z i.castSucc = z i) ∧
      chart z (Fin.last n) = Real.sqrt (1 - ∑ i, z i ^ 2)) ∧
    (FixedStream.rowsLaw (EuclideanSpace ℝ (Fin (n + 1))) (n / 16) =
      Measure.pi (fun _ : Fin (n / 16) ↦ stdGaussian (EuclideanSpace ℝ (Fin (n + 1))))) ∧
    (∀ (rule : BlockRule n N) (z : Coordinate n) (w : Fin N),
      rule.onSignal z {w} =
        ∫⁻ rows : Rows (n / 16) (n + 1),
          rule.val (rows, fun i ↦ ⟪rows i, chart z⟫) {w}
          ∂(FixedStream.rowsLaw (EuclideanSpace ℝ (Fin (n + 1))) (n / 16))) ∧
    (∀ rules : Rules n N t, ∀ (z : Coordinate n) (w : History N t),
      historyLikelihood rules z w =
        ∏ i : Fin t, (rules i (w.prefix i.isLt.le)).onSignal z {w i}) ∧
    (∀ Q : Disclosure n N t, ValidDisclosure Q ↔
      (∀ i : Fin t,
        Measurable (fun p : Coordinate n × History N (i.val + 1) ↦ Q i p.1 p.2)) ∧
      (∀ i : Fin t,
        (Set.range (fun p : Coordinate n × History N (i.val + 1) ↦ Q i p.1 p.2)).Finite) ∧
      (∀ (i : Fin t) (z : Coordinate n), z ∈ initialCube n →
        ∀ w : History N (i.val + 1),
          z ∈ (Q i z w).carrier ∧ (Q i z w).carrier ⊆ initialCube n) ∧
      (∀ (i j : Fin t) (hij : i ≤ j) (z : Coordinate n), z ∈ initialCube n →
        ∀ w : History N (j.val + 1),
          (Q j z w).carrier ⊆ (Q i z (w.prefix (Nat.succ_le_succ hij))).carrier)) ∧
    (∀ (Q : Disclosure n N 0) (z : Coordinate n) (w : History N 0),
      finalLevel Q z w = 0) ∧
    (∀ (s : ℕ) (Q : Disclosure n N (s + 1)) (z : Coordinate n) (w : History N (s + 1)),
      finalLevel Q z w = (Q (Fin.last s) z w).level) ∧
    (∀ (conditionalLaw : Measure (Coordinate n)), IsProbabilityMeasure conditionalLaw →
      ∀ Q R : Cell n,
        (StrictDescendant Q R ↔ Q.level < R.level ∧ R.carrier ⊆ Q.carrier) ∧
        (Heavy conditionalLaw Q R ↔ StrictDescendant Q R ∧
          (2 : ℝ) ^ (-(n : ℝ) * ((R.level - Q.level : ℕ) : ℝ) / 2) <
            (conditionalLaw R.carrier).toReal) ∧
        (FirstHeavy conditionalLaw Q R ↔ Heavy conditionalLaw Q R ∧
          ∀ E : Cell n, StrictDescendant Q E → StrictDescendant E R →
            ¬ Heavy conditionalLaw Q E))

end MathlibExt.Probability.DyadicCellLocalization
