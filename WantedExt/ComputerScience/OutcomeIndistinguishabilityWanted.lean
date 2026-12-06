/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Oracle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli

@[expose] public section

namespace Cslib.Crypto.OutcomeIndistinguishability

open MeasureTheory ProbabilityTheory Cslib.Crypto.Framework

/-- The four predictor interfaces of outcome indistinguishability. -/
inductive Access where
  | noAccess
  | sampleAccess
  | oracleAccess
  | codeAccess

/-- An independent-sample experiment presents a batch of individual–outcome pairs. -/
abbrev Batch (X : Type*) (n : ℕ) := Fin n → X × Bool

/-- Randomized distinguishers with the specified interface. Oracle programs may choose each
query using previous answers; code inputs are implementation descriptions of length `k`. -/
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

/-- The product law of `n` independent draws from a finite distribution. -/
noncomputable def batchLaw {α : Type*} [Fintype α] (μ : PMF α)
    (n : ℕ) : PMF (Fin n → α) :=
  letI : MeasurableSpace α := ⊤
  (Measure.pi fun _ : Fin n => μ.toMeasure).toPMF

/-- Execute the selected interface, including the distinguisher's private randomness. -/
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

/-- **Outcome indistinguishability and its access interfaces.** The requested predicate says
that every distinguisher in `𝒜` has real-versus-simulated acceptance gap at most `ε`.
Both experiments use the same individual marginal `D.map Prod.fst`; simulated outcomes are
Bernoulli draws with probability `p x` of `true`. `batchLaw` takes the product law for any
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
def_wanted outcomeIndistinguishability {X : Type*} [Fintype X]
    (D : PMF (X × Bool)) (p : X → unitInterval) (k n : ℕ)
    (interpret : (Fin k → Bool) → X → unitInterval) (code : Fin k → Bool)
    (hcode : interpret code = p) (access : Access) :
    { oi : Set (Distinguisher X k n access) → { ε : ℝ // 0 < ε } → Prop //
      ∀ (𝒜 : Set (Distinguisher X k n access)) (ε : { ε : ℝ // 0 < ε }),
        oi 𝒜 ε ↔ ∀ A ∈ 𝒜,
          |acceptanceProbability (batchLaw D n) (runDistinguisher p code access A) -
            acceptanceProbability (batchLaw (simulatedLaw D p) n)
              (runDistinguisher p code access A)| ≤ (ε : ℝ) }

end Cslib.Crypto.OutcomeIndistinguishability

end
