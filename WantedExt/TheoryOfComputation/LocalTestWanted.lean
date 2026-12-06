/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.List.OfFn

@[expose] public section

namespace LocalTestWanted

open scoped BigOperators

/-- A nonadaptive local test: the seed determines all query positions and a Boolean decision
rule on the indexed answers. Query positions may repeat. -/
structure LocalTest (P Γ R Q : Type*) where
  query : R × Q → P
  decision : R → (Q → Γ) → Bool

/-- Whether the decision rule accepts the answers read from the proof. -/
def LocalTest.passes {P Γ R Q : Type*} (T : LocalTest P Γ R Q)
    (π : P → Γ) (r : R) : Prop :=
  T.decision r (fun i => π (T.query (r, i))) = true

/-- Acceptance probability under a uniform random seed. -/
noncomputable def LocalTest.acceptanceProb {P Γ R Q : Type*} [Fintype R] [Nonempty R]
    (T : LocalTest P Γ R Q) (π : P → Γ) : ℝ :=
  letI : MeasurableSpace R := ⊤
  (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset R)
    {r | T.passes π r}).toReal

/-- The query trace, retaining repeated positions and enumerating every query index once. -/
noncomputable def LocalTest.queryTrace {P Γ R Q : Type*} [Fintype Q]
    (T : LocalTest P Γ R Q) (r : R) : List P :=
  List.ofFn (fun i => T.query (r, (Fintype.equivFin Q).symm i))

/-- Shannon information in a uniform seed, measured in bits. -/
noncomputable def uniformSeedInformation (R : Type*) [Fintype R] [Nonempty R] : ℝ := by
  letI : MeasurableSpace R := ⊤
  let μ := MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset R)
  exact -(∑ r : R, (μ {r}).toReal * Real.logb 2 (μ {r}).toReal)

/-- The three-query BLR test on a binary proof, using the prerequisite's sign encoding. -/
noncomputable def blrLocalTest (n : ℕ) :
    LocalTest (BooleanCube.BoolCube n) Bool
      (BooleanCube.BoolCube n × BooleanCube.BoolCube n) (Fin 3) where
  query := fun ri => if ri.2 = 0 then ri.1.1 else if ri.2 = 1 then ri.1.2
    else BooleanCube.cubeMul ri.1.1 ri.1.2
  decision := fun _ a => decide
    (BooleanCube.cubeVal (a 0) * BooleanCube.cubeVal (a 1) = BooleanCube.cubeVal (a 2))

/-- **Local test on a proof string.** For finite proof positions and alphabet, and finite
nonempty seed and query spaces, a test accepts exactly when its decision rule accepts the
indexed proof answers. Its uniform acceptance probability is the fraction of accepting seeds,
its query trace has length `|Q|`, and its seed information is `log₂ |R|` bits. The randomness
quantity is Shannon information; arbitrary finite seed spaces need not support exact sampling
with a fixed integral number of fair bits. No nonemptiness of the proof positions or alphabet,
or distinctness of query positions, is assumed.

A nonadaptive PCP verifier on a fixed input supplies precisely `query` and `decision`.
The binary three-query instance `blrLocalTest` has the acceptance probability used by
`BooleanCube.blr_test`, with Boolean outputs converted by `BooleanCube.cubeVal`.

Sources: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press, 2009; I. Dinur, "The PCP Theorem by Gap Amplification", *Journal of the ACM*
54(3), 2007. -/
theorem_wanted local_test_wanted :
    (∀ {P Γ R Q : Type*} [Fintype P] [Fintype Γ] [Fintype R] [Nonempty R]
      [Fintype Q] [Nonempty Q] (T : LocalTest P Γ R Q) (π : P → Γ),
      (∀ r, T.passes π r ↔ T.decision r (fun i => π (T.query (r, i))) = true) ∧
      T.acceptanceProb π =
        (∑ r : R, if T.decision r (fun i => π (T.query (r, i))) then (1 : ℝ) else 0) /
          Fintype.card R ∧
      (∀ r, (T.queryTrace r).length = Fintype.card Q) ∧
      uniformSeedInformation R = Real.logb 2 (Fintype.card R)) ∧
    (∀ (n : ℕ) (π : BooleanCube.BoolCube n → Bool),
      (blrLocalTest n).acceptanceProb π =
        BooleanCube.blrAcceptProb (fun x => BooleanCube.cubeVal (π x)))

end LocalTestWanted
