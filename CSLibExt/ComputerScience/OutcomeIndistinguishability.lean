/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Oracle
public import MathlibExt.Probability.IIDRepeatProbability
public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Outcome indistinguishability

A predictor `p : X → [0, 1]` for Nature's distribution `D` over individuals and binary outcomes
is `ε`-outcome indistinguishable (OI) for a class `𝒜` of distinguishers when every `A ∈ 𝒜`
accepts a batch of `n` independent individual–outcome pairs drawn from `D`, and a batch whose
outcomes are instead drawn from `p`, with probabilities that differ by at most `ε`. The access
levels form a hierarchy: a distinguisher may see the batch only, also the predictions at its
individuals, the predictor as an oracle, or a description of the predictor.

* `Access`, `Batch` and `Distinguisher`: the four access levels, batches, and the distinguishers
  of each level.
* `simulatedLaw`, `runDistinguisher` and `acceptanceProbability`: the law of an individual with a
  simulated outcome, a run of a distinguisher, and its acceptance probability.
* `outcomeIndistinguishability`: the OI predicate, defined as the bound on the acceptance gap, so
  that its defining law holds by definition.

Source: C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum and G. Yona, *Outcome
Indistinguishability*, STOC 2021, arXiv:2011.13426, Definitions 2.1–2.7, read in arXiv version 1
(the version read).
-/

@[expose] public section

namespace Cslib.Crypto.OutcomeIndistinguishability

open MeasureTheory ProbabilityTheory Cslib.Crypto.Framework

/-- The four levels of access to the predictor in outcome indistinguishability: no access;
sample access (the predictions at the sampled individuals); oracle access (queries to the
predictor at any individual); code access (a description of the predictor). -/
inductive Access where
  | noAccess
  | sampleAccess
  | oracleAccess
  | codeAccess

/-- An independent-sample experiment presents a batch of individual–outcome pairs. -/
abbrev Batch (X : Type*) (n : ℕ) := Fin n → X × Bool

/-- A distinguisher for a batch of `n` individual–outcome pairs is a randomized test with
output in `{0, 1}`. With no access it sees only the batch; with sample access it also sees the
`n` predictions, in `[0, 1]`, at the batch's individuals; with oracle access it is a randomized
oracle program that may query the predictor at any individual, getting values in `[0, 1]` and
choosing each query from the previous answers; with code access it also sees a `k`-bit
description. -/
def Distinguisher (X : Type*) (k n : ℕ) : Access → Type _
  | .noAccess => Batch X n → PMF Bool
  | .sampleAccess => Batch X n → (Fin n → unitInterval) → PMF Bool
  | .oracleAccess => Batch X n → PMF (OracleComp X unitInterval Bool)
  | .codeAccess => Batch X n → (Fin k → Bool) → PMF Bool

/-- Draw the individual from Nature's marginal and resample its outcome with probability
`p x` of `true`. -/
noncomputable def simulatedLaw {X : Type*} (D : PMF (X × Bool))
    (p : X → unitInterval) : PMF (X × Bool) :=
  (D.map Prod.fst).bind fun x =>
    ((bernoulliMeasure true false (p x)).toPMF).map fun y => (x, y)

/-- Run a distinguisher on a batch `z`, given the predictor `p` and a `k`-bit description
`code`: it sees `z` alone (no access), `z` and the predictions of `p` at `z`'s individuals
(sample access), `z` with its oracle queries answered by `p` (oracle access), or `z` and `code`
(code access). The result is the law of its output bit, its own randomness included. -/
noncomputable def runDistinguisher {X : Type*} {k n : ℕ} (p : X → unitInterval)
    (code : Fin k → Bool) :
    (access : Access) → Distinguisher X k n access → Batch X n → PMF Bool
  | .noAccess, A, z => A z
  | .sampleAccess, A, z => A z (fun i => p (z i).1)
  | .oracleAccess, A, z => (A z).map (OracleComp.run p)
  | .codeAccess, A, z => A z code

/-- Acceptance probability, averaging over both the sample law and private randomness. -/
noncomputable def acceptanceProbability {α : Type*} (μ : PMF α)
    (A : α → PMF Bool) : ℝ :=
  ((μ.bind A) true).toReal

-- The predicate does not use `hcode`, which the wanted statement keeps.
set_option linter.unusedVariables false in
/-- **Outcome indistinguishability and its access interfaces.** The requested predicate says
that every distinguisher in `𝒜` has real-versus-simulated acceptance gap at most `ε`.
Both experiments use the same individual marginal `D.map Prod.fst`; simulated outcomes are
Bernoulli draws with probability `p x` of `true`. `PMF.iidTuple` takes the product law for any
sample count `n`, including the single-sample case `n = 1`.

`Access.noAccess` gives only the batch; `sampleAccess` additionally gives the prediction at
its sampled individuals; `oracleAccess` permits finite adaptive queries at arbitrary
individuals; `codeAccess` gives the `k`-bit implementation description `code`. Its
interpretation `interpret` must compute `p`, but distinct descriptions may compute the same
function. Output PMFs, or PMFs of oracle programs, include private randomness. Computational
restrictions, when desired, belong to the class `𝒜`; no running-time bound is asserted.

The finite-domain assumption follows the source's setup `X ⊆ {0,1}^d` in Section 2, and
`ε > 0` is the source's convention. Nature's Bayes predictor is contextual notation and is
not needed in the acceptance-gap definition.

Source: C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum and G. Yona,
*Outcome Indistinguishability*, STOC 2021, arXiv:2011.13426, Definitions 2.1–2.7. -/
@[nolint unusedArguments]
def outcomeIndistinguishability {X : Type*} [Fintype X]
    (D : PMF (X × Bool)) (p : X → unitInterval) (k n : ℕ)
    (interpret : (Fin k → Bool) → X → unitInterval) (code : Fin k → Bool)
    (hcode : interpret code = p) (access : Access) :
    { oi : Set (Distinguisher X k n access) → { ε : ℝ // 0 < ε } → Prop //
      ∀ (𝒜 : Set (Distinguisher X k n access)) (ε : { ε : ℝ // 0 < ε }),
        oi 𝒜 ε ↔ ∀ A ∈ 𝒜,
          |acceptanceProbability (D.iidTuple n) (runDistinguisher p code access A) -
            acceptanceProbability ((simulatedLaw D p).iidTuple n)
              (runDistinguisher p code access A)| ≤ (ε : ℝ) } :=
  ⟨fun 𝒜 ε => ∀ A ∈ 𝒜,
      |acceptanceProbability (D.iidTuple n) (runDistinguisher p code access A) -
        acceptanceProbability ((simulatedLaw D p).iidTuple n)
          (runDistinguisher p code access A)| ≤ (ε : ℝ),
    fun _ _ => Iff.rfl⟩

end Cslib.Crypto.OutcomeIndistinguishability

end
