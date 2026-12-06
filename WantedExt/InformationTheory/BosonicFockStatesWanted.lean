/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.BeamSplitterFockModel
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

open scoped BigOperators lp

namespace InformationTheory.BeamSplitterFock

/-- Bosonic Fock states and the passive beam-splitter output condition, characterized using
the existing number-basis model. States are precisely bounded positive operators with real
diagonal of sum one, including summability. Finite energy is weighted-diagonal summability;
entropy is a totalized real diagonal sum of continuous functional calculus with `-t log t`,
extended by zero at zero. The signed binomial amplitude has factorial normalization and
vanishes outside the number-conserving sector. Modewise products and two finite split sums
give each discarded-number block. Output requires an actual `HasSum` for every retained
matrix entry, including off-diagonal entries.

As in the source definitions, zero modes and all real `η` are allowed; `[0,1]` is the
physical range. Finite energy is a separate predicate, not an output hypothesis. Input ports
are independent, with arbitrary correlations within each port.

Source: OpenAI, `EntropyPhotonNumber.lean`, lines 12–42 and 51–95:
https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/EntropyPhotonNumber.lean#L12-L95
-/
private theorem_wanted bosonicFockModelSpecification (n : ℕ) :
    NumberIndex n = (Fin n → ℕ) ∧
    Fock n = ℓ²(NumberIndex n, ℂ) ∧
    (∀ k : NumberIndex n, numberKet k = lp.single 2 k 1) ∧
    (∀ (T : Fock n →L[ℂ] Fock n) (k l : NumberIndex n),
      entry T k l = inner ℂ (numberKet k) (T (numberKet l))) ∧
    (∀ T : Fock n →L[ℂ] Fock n,
      (∃ ρ : State n, ρ.op = T) ↔
        T.IsPositive ∧ HasSum (fun k => (entry T k k).re) 1) ∧
    (∀ ρ : State n,
      ρ.FiniteEnergy ↔
        Summable (fun k => (∑ j, (k j : ℝ)) * (entry ρ.op k k).re)) ∧
    (∀ ρ : State n,
      ρ.entropy =
        ∑' k, (entry (cfc (fun z : ℂ => (Real.negMulLog z.re : ℂ)) ρ.op) k k).re) ∧
    Real.negMulLog 0 = 0 ∧
    (∀ (η : ℝ) (k e a b : ℕ),
      oneModeCoefficient η k e a b =
        if k + e = a + b then
          let t := Real.sqrt η
          let r := Real.sqrt (1 - η)
          Real.sqrt (((k.factorial : ℝ) * e.factorial) /
            ((a.factorial : ℝ) * b.factorial)) *
            ∑ pq ∈ (Finset.antidiagonal k).filter (fun pq => pq.1 ≤ a ∧ pq.2 ≤ b),
              ((a.choose pq.1 : ℝ) * t ^ pq.1 * (-r) ^ (a - pq.1)) *
                ((b.choose pq.2 : ℝ) * r ^ pq.2 * t ^ (b - pq.2))
        else 0) ∧
    (∀ (η : ℝ) (k e a b : NumberIndex n),
      coefficient η k e a b = ∏ j, oneModeCoefficient η (k j) (e j) (a j) (b j)) ∧
    (∀ (η : ℝ) (A B : State n) (k l e : NumberIndex n),
      outputBlock η A B k l e =
        ∑ a : (∀ j, Fin (k j + e j + 1)), ∑ b : (∀ j, Fin (l j + e j + 1)),
          let ak : NumberIndex n := fun j => a j
          let al : NumberIndex n := fun j => b j
          let bk := k + e - ak
          let bl := l + e - al
          (coefficient η k e ak bk : ℂ) * entry A.op ak al * entry B.op bk bl *
            (coefficient η l e al bl : ℂ)) ∧
    (∀ (η : ℝ) (A B C : State n),
      IsBeamSplitterOutput η A B C ↔
        ∀ k l : NumberIndex n, HasSum (outputBlock η A B k l) (entry C.op k l))

end InformationTheory.BeamSplitterFock
