/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-! # NP-hardness of the antibiotic time machine -/

@[expose] public section

namespace WantedExt.Biology.AntibioticTimeMachineWanted

/-- An instance stores `(d - 1, N, drugs)`, with each drug given row by row as
`d²` fractions `(numerator, denominator)`. Naturals use the repository's binary
encoding, and products and lists use its canonical self-delimiting encoding. -/
abbrev Instance := ℕ × ℕ × List (List (ℕ × ℕ))

/-- The matrix of drug `k` on `d = i.1 + 1` genotypes. Out-of-range lookups
default to zero; well-formed instances and valid plans never use those defaults. -/
def drugMatrix (i : Instance) (k : ℕ) :
    Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) ℚ := fun r c =>
  let p := (i.2.2.getD k []).getD (r.val * (i.1 + 1) + c.val) (0, 1)
  (p.1 : ℚ) / p.2

/-- There is at least one drug, every matrix has the specified size and positive
denominators, and every drug matrix is row-stochastic. -/
def WellFormed (i : Instance) : Prop :=
  i.2.2 ≠ [] ∧
    (∀ t ∈ i.2.2, t.length = (i.1 + 1) ^ 2 ∧ ∀ p ∈ t, 0 < p.2) ∧
    ∀ k : Fin i.2.2.length,
      drugMatrix i k.val ∈ Matrix.rowStochastic ℚ (Fin (i.1 + 1))

/-- A plan makes exactly `N` choices among the `K` drugs, allowing repetition. -/
def IsPlan (i : Instance) (plan : List ℕ) : Prop :=
  plan.length = i.2.1 ∧ ∀ k ∈ plan, k < i.2.2.length

/-- The `(0, 0)` entry of the ordered product is `s T₁ ⋯ Tₙ sᵀ` for the pure
wild-type population `s = (1, 0, …, 0)`. An empty plan uses the identity matrix. -/
def returnProbability (i : Instance) (plan : List ℕ) : ℚ :=
  (plan.map (drugMatrix i)).prod 0 0

open Classical in
/-- For a threshold `α`, accepts exactly the bitstrings that decode to a
well-formed instance for which some plan has return probability at least `α`,
provided `0 ≤ α ≤ 1`. Undecodable or malformed instances, and thresholds
outside `[0, 1]`, are rejected. -/
noncomputable def timeMachineDec (α : ℚ) : Cslib.Complexity.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | some i => decide (WellFormed i ∧ 0 ≤ α ∧ α ≤ 1 ∧
      ∃ plan, IsPlan i plan ∧ α ≤ returnProbability i plan)
  | none => false

/-- An exact optimizer returns an attained maximum on every well-formed instance.
Nonempty drug collections ensure that plans exist for every length, including zero. -/
def IsExactOptimizer (optimum : Instance → ℚ) : Prop :=
  ∀ i, WellFormed i →
    (∃ plan, IsPlan i plan ∧ returnProbability i plan = optimum i) ∧
    ∀ plan, IsPlan i plan → returnProbability i plan ≤ optimum i

open Classical in
/-- A single exact optimization query followed by comparison with `1`, rejecting
undecodable and malformed instances. -/
noncomputable def exactOptimizerDec (optimum : Instance → ℚ) :
    Cslib.Complexity.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := Instance) x with
  | some i => decide (WellFormed i ∧ 1 ≤ optimum i)
  | none => false

/-- The antibiotic time machine decision problem is NP-hard already at threshold
`α = 1`. Consequently, exact optimization is NP-hard: thresholding any correct
exact optimizer at `1` gives an NP-hard decision language.

The finite nonempty genotype set is `Fin d`, with `d = i.1 + 1`; index `0` is
the source's state `1`, the wild type. The drug collection is finite and nonempty,
and plans have exactly `N = i.2.1` steps. This uses rational probabilities and a
binary finite encoding, a representation choice supported by the source's
rational reduction, rather than an encoding of arbitrary real numbers.
The source constructs `d = 3n + m + 3`, `K = 7m + 2`, and `N = m + 2`.

Source: Ngoc M. Tran and Jed Yang, "Antibiotics Time Machine is NP-hard",
arXiv:1505.02694, Section 1, problems (1)–(2) and Theorems 1–2, Sections 2–3,
https://doi.org/10.48550/arXiv.1505.02694; published as "Antibiotics Time Machines
Are Hard to Build", Notices of the American Mathematical Society 64 (2017),
1136–1140, https://doi.org/10.1090/noti1590. -/
public theorem_wanted timeMachineDecision_npHard :
    Cslib.Complexity.NPHard (timeMachineDec 1) ∧
      ∀ optimum : Instance → ℚ, IsExactOptimizer optimum →
        Cslib.Complexity.NPHard (exactOptimizerDec optimum)

end WantedExt.Biology.AntibioticTimeMachineWanted
