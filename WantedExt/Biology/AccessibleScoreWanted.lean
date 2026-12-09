/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Motifs.AccessibleScore
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding

/-! # NP-hardness of ACCESSIBLE SCORE and exact P-value computations

The input tables, natural numbers, rational numerator/denominator pairs, and signed outputs
use binary encodings. Polynomial time is the repository's Turing-machine notion, measured
in encoded input length. Algorithms are total; their specifications constrain valid inputs.

The score-to-P-value reduction compares two exact rational tails. The inverse reduction
binary-searches ranks among the `2 ^ m` equally likely words, using `m + 1` queries.

Source: H. Touzet and J.-S. Varré, *Efficient and accurate P-value computation for Position
Weight Matrices*, Algorithms for Molecular Biology 2 (2007), 15, Theorem 1 and Lemma 1,
<https://doi.org/10.1186/1748-7188-2-15>.
-/

@[expose] public section

namespace WantedExt.Biology.AccessibleScoreWanted

open Cslib.Complexity Cslib.Bioinformatics.Motifs.PWM

/-- For `0 < a < d`, the two-letter background giving `true` probability `a / d` and `false`
probability `(d − a) / d`; every word then has positive probability. -/
noncomputable def binaryBackground (a d : ℕ) (b : Bool) : ℝ :=
  if b then (a : ℝ) / d else ((d - a : ℕ) : ℝ) / d

/-- Exact score-to-P-value computation for a fixed rational background. The output is a
binary numerator and positive denominator representing the inclusive tail `PWM.pValue`. -/
def ExactPValue (a d : ℕ) (f : List Bool → ℕ × ℕ) : Prop :=
  ∀ cols : List (ℤ × ℤ), ∀ t : ℤ,
    let r := f (encodeIntTable cols t)
    0 < r.2 ∧ (r.1 : ℝ) / r.2 = pValue (binaryBackground a d) (twoLetterMatrix cols) t

/-- Decide accessibility by comparing exact tails at `t + 1` and `t` by cross multiplication.
Malformed natural-table inputs are rejected before invoking the P-value algorithm. -/
def accessibleViaPValue (f : List Bool → ℕ × ℕ) (x : List Bool) : Bool :=
  match decodeNatTable x with
  | none => false
  | some (cols, t) =>
    let cs := cols.map (fun c => ((c.1 : ℤ), (c.2 : ℤ)))
    let r := f (encodeIntTable cs (t : ℤ))
    let s := f (encodeIntTable cs ((t : ℤ) + 1))
    decide (s.1 * r.2 < r.1 * s.2)

/-- The statement that the two-call reduction works for the two-letter background with
probability `a / d` for `true`: for every oracle computing exact P-values under that background,
comparing the tails at `t + 1` and `t` decides accessibility of nonnegative two-letter tables,
malformed inputs rejected; and a polynomial-time oracle gives a polynomial-time decider. This
definition only states the proposition; the source's reduction assumes that every word has
positive probability (here `0 < a < d`). -/
def PValueReduction (a d : ℕ) : Prop :=
  (∀ f : List Bool → ℕ × ℕ,
    IsPolyTime f → IsPolyTime (accessibleViaPValue f)) ∧
  (∀ f : List Bool → ℕ × ℕ, ExactPValue a d f →
    ∀ x : List Bool, natAccessibleDec x = accessibleViaPValue f x)

/-- The source's inverse convention for a two-letter integer matrix under the uniform background
(each letter has probability 1/2): the highest accessible score whose inclusive tail is at least
the requested probability. -/
def HighestAccessibleThreshold (cols : List (ℤ × ℤ)) (p : ℚ) (s : ℤ) : Prop :=
  IsGreatest {t : ℤ | Accessible (twoLetterMatrix cols) t ∧
    (p : ℝ) ≤ pValue (fun _ : Bool => (1 : ℝ) / 2) (twoLetterMatrix cols) t} s

/-- A binary sign and magnitude represent an integer; a set sign bit denotes negation. -/
def signedOutput (r : Bool × ℕ) : ℤ := if r.1 then -(r.2 : ℤ) else (r.2 : ℤ)

/-- Exact P-value-to-threshold computation under a uniform background. A matrix is encoded
as an integer table with dummy target zero; requests are binary rational pairs in `[0, 1]`.
The output is the highest accessible score with tail at least the request. -/
def ExactUniformThreshold (f : List Bool × (ℕ × ℕ) → Bool × ℕ) : Prop :=
  ∀ cols : List (ℤ × ℤ), ∀ a d : ℕ, 0 < d → a ≤ d →
    HighestAccessibleThreshold cols ((a : ℚ) / d)
      (signedOutput (f (encodeIntTable cols 0, (a, d))))

/-- Binary search for a target in a decreasing sequence of scores indexed by word rank. -/
def searchRanks (q : ℕ → ℤ) (t : ℤ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi < lo then false else
      let mid := (lo + hi) / 2
      let s := q mid
      if s = t then true
      else if t < s then searchRanks q t fuel (mid + 1) hi
      else searchRanks q t fuel lo (mid - 1)

/-- Decide accessibility with at most `m + 1` inverse queries at probabilities `k / 2 ^ m`.
Ranks and probabilities are represented in binary; malformed table inputs are rejected. -/
def accessibleViaThreshold (f : List Bool × (ℕ × ℕ) → Bool × ℕ)
    (x : List Bool) : Bool :=
  match decodeNatTable x with
  | none => false
  | some (cols, t) =>
    let cs := cols.map (fun c => ((c.1 : ℤ), (c.2 : ℤ)))
    let n := 2 ^ cols.length
    searchRanks (fun k => signedOutput (f (encodeIntTable cs 0, (k, n))))
      (t : ℤ) (cols.length + 1) 1 n

/-- The statement that the rank-search reduction works: for every oracle computing exact thresholds
under the uniform two-letter background, binary search over the requests `k / 2 ^ m` decides
accessibility of nonnegative two-letter tables; and a polynomial-time oracle gives a
polynomial-time decider in binary input length. This definition only states the proposition. -/
def UniformThresholdReduction : Prop :=
  (∀ f : List Bool × (ℕ × ℕ) → Bool × ℕ,
    IsPolyTime f → IsPolyTime (accessibleViaThreshold f)) ∧
  (∀ f : List Bool × (ℕ × ℕ) → Bool × ℕ, ExactUniformThreshold f →
    ∀ x : List Bool, natAccessibleDec x = accessibleViaThreshold f x)

/-- **Exact P-values and score thresholds of position weight matrices have no polynomial-time
algorithm unless P = NP**, already for two-letter integer matrices. For every fixed rational
two-letter background `0 < a < d`, the background is normalized and every word has positive
probability; exact score-to-P-value computation admits the two-call polynomial-time reduction
above, so it has no polynomial-time algorithm unless `P = NP`. Under a uniform background, exact
P-value-to-threshold computation, with the highest-accessible-score convention, admits the
polynomial-time rank-search reduction above and likewise has no polynomial-time algorithm unless
`P = NP`.

Source: H. Touzet and J.-S. Varré, "Efficient and accurate P-value computation for Position
Weight Matrices", Algorithms for Molecular Biology 2 (2007), 15, section "Complexity of the
P-value problem": Theorem 1, the two-letter instances in the proof of Lemma 1, and the
subsections "Reduction to the From score to P-value problem" (any background giving every word
positive probability) and "Reduction to the From P-value to score problem" (uniform
background). The fixed two-letter backgrounds here combine those reductions with Lemma 1's
instances. https://doi.org/10.1186/1748-7188-2-15. -/
public theorem_wanted pValue_threshold_not_polyTime :
    (∀ a d : ℕ, 0 < a → a < d →
      MathlibExt.Probability.FiniteDist.IsDist (binaryBackground a d) ∧
      (∀ m : ℕ, ∀ w : Fin m → Bool, 0 < bgLik (binaryBackground a d) w) ∧
      PValueReduction a d ∧
      (P ≠ NP → ¬ ∃ f : List Bool → ℕ × ℕ,
        IsPolyTime f ∧ ExactPValue a d f)) ∧
    UniformThresholdReduction ∧
    (P ≠ NP → ¬ ∃ f : List Bool × (ℕ × ℕ) → Bool × ℕ,
      IsPolyTime f ∧ ExactUniformThreshold f)

end WantedExt.Biology.AccessibleScoreWanted
