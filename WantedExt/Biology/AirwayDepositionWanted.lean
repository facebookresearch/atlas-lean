/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FiniteMarkovChain
public import Mathlib.Logic.Relation

/-! # Markov chain model of particle deposition in the airway tree -/

@[expose] public section

namespace WantedExt.Biology.AirwayDepositionWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.FiniteMarkovChain

/-- `IsDaughter daughters parent child` holds when `child` is one of the two daughters
of `parent`; `daughters k = none` marks a terminal segment and
`daughters k = some (a, b)` lists the daughters `a`, `b` of `k`. -/
def IsDaughter {n : ℕ} (daughters : Fin n → Option (Fin n × Fin n))
    (parent child : Fin n) : Prop :=
  ∃ a b, daughters parent = some (a, b) ∧ (child = a ∨ child = b)

/-- Every segment is reachable from the root, which has no parent; other parents are unique. -/
def IsRootedBinaryTree {n : ℕ} (root : Fin n)
    (daughters : Fin n → Option (Fin n × Fin n)) : Prop :=
  (∀ k a b, daughters k = some (a, b) → a ≠ b) ∧
  (∀ k, Relation.ReflTransGen (IsDaughter daughters) root k) ∧
  (∀ k, ¬ IsDaughter daughters k root) ∧
  (∀ k p q, IsDaughter daughters p k → IsDaughter daughters q k → p = q)

/-- Segment states occupy the first `n` entries. -/
def segmentState {n : ℕ} (k : Fin n) : Fin (n + 1 + 1) :=
  k.castAdd 2

/-- The state collecting captured particles. -/
def capturedState (n : ℕ) : Fin (n + 1 + 1) :=
  (Fin.last n).castSucc

/-- The state collecting particles escaping into the alveolar space. -/
def escapedState (n : ℕ) : Fin (n + 1 + 1) :=
  Fin.last (n + 1)

/-- Escape under independent sedimentation, impaction and diffusion capture mechanisms. -/
def escapeProbability {n : ℕ} (pSed pImp pDiff : Fin n → ℝ) (k : Fin n) : ℝ :=
  (1 - pSed k) * (1 - pImp k) * (1 - pDiff k)

/-- The transition row of segment `k`: to the captured state with probability
`1 - escapeProbability k`; for a terminal segment, to the escaped state with probability
`escapeProbability k`; for a segment with daughters `a`, `b`, to `segmentState a` with
probability `escapeProbability k * flow a` and to `segmentState b` with probability
`escapeProbability k * flow b`; every other entry is zero. -/
def segmentTransition {n : ℕ} (daughters : Fin n → Option (Fin n × Fin n))
    (pSed pImp pDiff flow : Fin n → ℝ) (k : Fin n) (j : Fin (n + 1 + 1)) : ℝ :=
  if j = capturedState n then 1 - escapeProbability pSed pImp pDiff k
  else match daughters k with
    | none =>
        if j = escapedState n then escapeProbability pSed pImp pDiff k else 0
    | some (a, b) =>
        if j = segmentState a then escapeProbability pSed pImp pDiff k * flow a
        else if j = segmentState b then escapeProbability pSed pImp pDiff k * flow b
        else 0

/-- A finite conducting-airway tree rooted at the trachea admits the particle-deposition
Markov chain with one transient state per segment and two absorbing states, captured and
escaped. Segment escape is the product of the three independent non-capture probabilities.
At a bifurcation, escape is divided between the two daughters by their flow fractions;
at a terminal segment it goes to the alveolar escape state. Capture has the complementary
probability, and every unspecified transition is zero. The particle starts at the root.

The three deposition probabilities are physical inputs computed from classical tube-flow
formulas for sedimentation, inertial impaction and diffusion. Independence is encoded by
`escapeProbability`. Daughter flow fractions may be obtained from downstream Poiseuille
input resistances (in inverse proportion to resistance), or from computational fluid dynamics.
The root binder supplies nonemptiness; a probability measure and filtration supply the
probability-space and measurability conditions needed by `IsFiniteMarkovChain`.

Source: A. H. Sonnenberg, J. Herrmann, M. W. Grinstaff and B. Suki,
"A Markov chain model of particle deposition in the lung", Scientific Reports 10 (2020),
13573, Methods, "Adjacency matrix for realistic geometries", Equation (7), and Equations
(2)–(6), https://doi.org/10.1038/s41598-020-70171-2. -/
public theorem_wanted exists_airwayDepositionChain (n : ℕ) (root : Fin n)
    (daughters : Fin n → Option (Fin n × Fin n))
    (pSed pImp pDiff flow : Fin n → ℝ)
    (hTree : IsRootedBinaryTree root daughters)
    (hSed : ∀ k, pSed k ∈ Set.Icc 0 1)
    (hImp : ∀ k, pImp k ∈ Set.Icc 0 1)
    (hDiff : ∀ k, pDiff k ∈ Set.Icc 0 1)
    (hFlow : ∀ k a b, daughters k = some (a, b) →
      0 ≤ flow a ∧ 0 ≤ flow b ∧ flow a + flow b = 1) :
    ∃ P : StochasticMatrix (n + 1),
      (∀ k j, P.prob (segmentState k) j =
        segmentTransition daughters pSed pImp pDiff flow k j) ∧
      (∀ j, P.prob (capturedState n) j = if j = capturedState n then 1 else 0) ∧
      (∀ j, P.prob (escapedState n) j = if j = escapedState n then 1 else 0) ∧
      ∃ μ : Measure (ℕ → Fin (n + 1 + 1)), IsProbabilityMeasure μ ∧
        ∃ ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin (n + 1 + 1))),
          IsFiniteMarkovChain (fun t ω => ω t) P ℱ μ ∧
          ∀ᵐ ω ∂μ, ω 0 = segmentState root

end WantedExt.Biology.AirwayDepositionWanted
