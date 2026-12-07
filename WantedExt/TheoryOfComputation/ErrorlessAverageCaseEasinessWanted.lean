/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

set_option autoImplicit false

namespace Cslib.ErrorlessAverageCaseEasinessWanted

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding

/-- A Boolean language together with an ensemble on arbitrary finite bitstrings. -/
abbrev DistributionalProblem := DecisionProblem × (ℕ → PMF (List Bool))

/-- Probability of an event under a discrete distribution, as a real number. -/
noncomputable def probability {α : Type} (D : PMF α) (E : Set α) : ℝ :=
  (D.toOuterMeasure E).toReal

/-- The distribution obtained from uniformly independent Boolean coins. -/
noncomputable def coinDistribution {α : Type} (m : ℕ)
    (f : List Bool → α) : PMF α :=
  (PMF.ofFintype (fun _ : Fin m → Bool =>
    (Fintype.card (Fin m → Bool) : ENNReal)⁻¹) (by simp [ENNReal.mul_inv_cancel])).map
      (fun r => f (List.ofFn r))

/-- One uniform sampler receives unary `n`; its output length is unrestricted. -/
def PolynomialTimeSamplable (D : ℕ → PMF (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ) (S : List Bool × List Bool → List Bool),
    IsPolyTime S ∧ ∀ n : ℕ,
      D n = coinDistribution (p.eval n) (fun r => S (List.replicate n true, r))

/-- Unary normalized precision. For positive `n`, rounding `n / δ` up
requests tolerance `n / ceil (n / δ)`, which is at most `δ`. At `n = 0`,
the constant runtime bound requires an exact supported-input algorithm. -/
noncomputable def precision (n : ℕ) (δ : ℝ) : ℕ := Nat.ceil ((n : ℝ) / δ)

/-- The input contains unary size and precision parameters, with the repository's
self-delimiting product encoding. -/
def schemeInput (x : List Bool) (n k : ℕ) : List Bool :=
  bitEncode (List.replicate k true, List.replicate n true, x)

/-- A bound on actual transitions of Mathlib's finite multi-stack machine.
An empty output word encodes failure; a singleton encodes a Boolean answer.
Halting does not require erasing the input or the work stacks. -/
def OutputsWithin (M : Turing.TM2ComputableAux Bool Bool)
    (input output : List Bool) (bound : ℝ) : Prop :=
  ∃ (t : ℕ) (c : M.tm.Cfg), (t : ℝ) ≤ bound ∧
    Nonempty (StateTransition.EvalsToInTime M.tm.step
      (Turing.initList M.tm (input.map M.inputAlphabet.symm)) (some c) t) ∧
    c.l = none ∧ c.stk M.tm.k₁ = output.map M.outputAlphabet.symm

/-- One machine and one polynomial serve every supported input and tolerance.
The bound is evaluated at `n / δ`, including the size-zero case. -/
def BoundedScheme (D : ℕ → PMF (List Bool))
    (A : List Bool × ℕ × ℕ → List Bool) : Prop :=
  ∃ (M : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
    ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∀ x : List Bool, x ∈ (D n).support →
      OutputsWithin M (schemeInput x n (precision n δ)) (A (x, n, precision n δ))
        (p.eval₂ (Nat.castRingHom ℝ) ((n : ℝ) / δ))

/-- Errorless schemes are correct on every supported input when they answer;
the probability of failure is at most the requested tolerance. -/
def ErrorlessScheme (L : DecisionProblem) (D : ℕ → PMF (List Bool)) : Prop :=
  ∃ A : List Bool × ℕ × ℕ → List Bool, BoundedScheme D A ∧
    ∀ (n : ℕ) (δ : ℝ), 0 < δ →
      (∀ x : List Bool, x ∈ (D n).support →
        A (x, n, precision n δ) = [L x] ∨ A (x, n, precision n δ) = []) ∧
      probability (D n) {x | A (x, n, precision n δ) = []} ≤ δ

/-- Error-prone schemes return Boolean answers within the same time bound,
with an input probability of incorrect answers at most the tolerance. -/
def ErrorProneScheme (L : DecisionProblem) (D : ℕ → PMF (List Bool)) : Prop :=
  ∃ A : List Bool × ℕ × ℕ → List Bool, BoundedScheme D A ∧
    ∀ (n : ℕ) (δ : ℝ), 0 < δ →
      (∀ x : List Bool, x ∈ (D n).support → ∃ b : Bool, A (x, n, precision n δ) = [b]) ∧
      probability (D n) {x | A (x, n, precision n δ) ≠ [L x]} ≤ δ

/-- A randomized evaluator receives `x`, unary `n`, unary `k`, and its coins.
The first output bit distinguishes a Boolean answer from failure. -/
noncomputable def randomizedOutput
    (R : List Bool × List Bool × List Bool × List Bool → Bool × Bool)
    (p : Polynomial ℕ) (x : List Bool) (n k : ℕ) : PMF (Option Bool) :=
  coinDistribution (p.eval (x.length + n + k)) (fun r =>
    let answer := R (x, List.replicate n true, List.replicate k true, r)
    if answer.1 then some answer.2 else none)

/-- The outer success threshold uses extended nonnegative reciprocals:
`k = 0` gives zero, while positive `k` gives `1 - 1/k`. -/
noncomputable def inputSuccessThreshold (k : ℕ) : ℝ :=
  ((1 : ENNReal) - (k : ENNReal)⁻¹).toReal

/-- Hu--Lu--Oliveira's nested-probability definition, with a single polynomial-time
evaluator and a polynomial number of independent unbiased random bits. -/
def RandomizedErrorlessScheme (L : DecisionProblem) (D : ℕ → PMF (List Bool)) : Prop :=
  ∃ (p : Polynomial ℕ)
      (R : List Bool × List Bool × List Bool × List Bool → Bool × Bool),
    IsPolyTime R ∧ ∀ n k : ℕ,
      (∀ x : List Bool, x ∈ (D n).support →
        (4 : ℝ) / 5 ≤ probability (randomizedOutput R p x n k)
          {a | a = some (L x) ∨ a = none}) ∧
      inputSuccessThreshold k ≤ probability (D n)
        {x | probability (randomizedOutput R p x n k) {a | a = none} < (1 : ℝ) / 5}

/-- The average-case classes and the errorless meaning of Heuristica.
The fields specify definitions, rather than asserting an unconditional
inclusion of distributional NP in average-case polynomial time. -/
structure ErrorlessAverageCaseClasses where
  /-- Distributional extension of any canonical language class. -/
  Dist : DecisionComplexityClass → Set DistributionalProblem
  /-- Fully polynomial-time deterministic errorless easiness. -/
  AvgP : Set DistributionalProblem
  /-- Fully polynomial-time deterministic error-prone easiness. -/
  HeurP : Set DistributionalProblem
  /-- Randomized errorless average-case easiness. -/
  AvgBPP : Set DistributionalProblem
  /-- Hirahara's errorless Heuristica proposition. -/
  Heuristica : Prop
  /-- `DistNP`, `DistPH`, `DistSigma₂ᵖ`, and `DistNPᴬ` are the instances
  at `NP`, `Classes.PH`, `Classes.SigmaK 2`, and `Classes.NPWithOracle A`. -/
  dist_spec : ∀ (C : DecisionComplexityClass) (L : DecisionProblem)
      (D : ℕ → PMF (List Bool)),
    (L, D) ∈ Dist C ↔ L ∈ C ∧ PolynomialTimeSamplable D
  /-- Membership requires a deterministic errorless scheme. -/
  avgP_spec : ∀ (L : DecisionProblem) (D : ℕ → PMF (List Bool)),
    (L, D) ∈ AvgP ↔ ErrorlessScheme L D
  /-- Membership permits erroneous Boolean answers. -/
  heurP_spec : ∀ (L : DecisionProblem) (D : ℕ → PMF (List Bool)),
    (L, D) ∈ HeurP ↔ ErrorProneScheme L D
  /-- Membership requires the two nested probability bounds. -/
  avgBPP_spec : ∀ (L : DecisionProblem) (D : ℕ → PMF (List Bool)),
    (L, D) ∈ AvgBPP ↔ RandomizedErrorlessScheme L D
  /-- The schemes in this inclusion receive no oracle. -/
  heuristica_spec : Heuristica ↔
    MetaMathlibExt.ComplexityTheory.P ≠ MetaMathlibExt.ComplexityTheory.NP ∧
      Dist MetaMathlibExt.ComplexityTheory.NP ⊆ AvgP

/-- Distributional NP. -/
def DistNP (classes : ErrorlessAverageCaseClasses) : Set DistributionalProblem :=
  classes.Dist MetaMathlibExt.ComplexityTheory.NP

/-- Distributional polynomial hierarchy. -/
def DistPH (classes : ErrorlessAverageCaseClasses) : Set DistributionalProblem :=
  classes.Dist Cslib.Complexity.Classes.PH

/-- Distributional second existential level of the polynomial hierarchy. -/
def DistSigmaTwo (classes : ErrorlessAverageCaseClasses) : Set DistributionalProblem :=
  classes.Dist (Cslib.Complexity.Classes.SigmaK 2)

/-- Only the language class is relativized; the sampler and heuristics have no oracle. -/
def DistNPWithOracle (classes : ErrorlessAverageCaseClasses)
    (oracle : DecisionProblem) : Set DistributionalProblem :=
  classes.Dist (Cslib.Complexity.Classes.NPWithOracle oracle)

/-- **Errorless average-case easiness: distributional classes, AvgP, AvgBPP,
and Heuristica.** Construct the classes with the defining membership conditions
above. In particular, `DistNP ⊆ AvgP` expresses that every NP language under
every polynomial-time samplable ensemble admits an errorless scheme; for
`Dist (Classes.NPWithOracle A) ⊆ AvgP`, the scheme itself receives no oracle.
Heuristica conjoins this inclusion with `P ≠ NP`, using Hirahara's errorless
notion rather than the error-prone five-worlds notion.

Real tolerances use unary `ceil (n / δ)` before the size and input tapes.
Rounding asks for at least the requested accuracy; its additive-one time
cost is absorbed by a polynomial. This representation also lets the machine
recognize the size-zero case independently of the tolerance, and lets it
return failure quickly for large tolerances. The same machine and explicit
polynomial bound in `n / δ` apply to every positive real tolerance. At `k = 0`,
the outer AvgBPP bound is vacuous under the extended reciprocal convention;
the support-wise `4/5` bound still applies.

Sources: Bogdanov and Trevisan, *Average-Case Complexity* (2006),
[doi:10.1561/0400000004](https://doi.org/10.1561/0400000004),
Definitions 6, 8, 10--13 and Proposition 7 of arXiv:cs/0606037v2;
Hirahara, *Symmetry of Information from Meta-Complexity* (CCC 2022),
[doi:10.4230/LIPIcs.CCC.2022.26](https://doi.org/10.4230/LIPIcs.CCC.2022.26),
§1 after Theorem 1.2 and §1.2; Hirahara, *Non-Disjoint Promise Problems from
Meta-Computational View of Pseudorandom Generator Constructions* (CCC 2020),
[doi:10.4230/LIPIcs.CCC.2020.20](https://doi.org/10.4230/LIPIcs.CCC.2020.20),
§1.2; Hu, Lu and Oliveira, *Hardness of Computing Nondeterministic Kolmogorov
Complexity* (CCC 2026),
[doi:10.4230/LIPIcs.CCC.2026.9](https://doi.org/10.4230/LIPIcs.CCC.2026.9), §2.7. -/
def_wanted errorlessAverageCaseClasses : ErrorlessAverageCaseClasses

end Cslib.ErrorlessAverageCaseEasinessWanted
