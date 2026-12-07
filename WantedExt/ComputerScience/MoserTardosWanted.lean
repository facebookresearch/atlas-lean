/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.MoserTardos
public import MathlibExt.Probability.Combinatorics.LovaszLocalLemmaGeneral
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Cslib.Algorithms.Lean.MoserTardos

/-- **Moser–Tardos resampling algorithm in the variable model.** For finite variable and event
index types, measurable value spaces and local bad events, and a probability law `μ v` for each
variable, the resampling table has mutually independent coordinates with their respective laws.
Events depend only on their designated variables; distinct events are adjacent exactly when
these sets overlap, using the graph interface of `lovasz_local_lemma_general_finite`.

The run starts with zero resampling counts and an empty chronological log, reading column zero.
A valid rule selects a currently holding event, increments exactly its variables' counts to read
their next table entries, and appends its label. It stops exactly when no event holds, and stopped
prefixes remain unchanged. Its execution log is defined at every index, permitting infinite runs.
An arbitrary seed allows deterministic (`Seed = Unit`) or randomized selection, and the rule may
inspect the entire table. Independence is asserted for table coordinates, without imposing
measurability on the rule or independence conditional on its choices. Designated variable sets
may be empty and need not be minimal, as allowed by `VariableModel`; Moser and Tardos instead
take `vbl(A)` to be the unique minimal determining set (§1).

Source: Robin A. Moser and Gábor Tardos, “A Constructive Proof of the General Lovász Local
Lemma,” *Journal of the ACM* 57(2), Article 11 (2010), §1, Algorithm 1.1, and §2 (execution logs
and the random source), doi:10.1145/1667053.1667060. -/
theorem_wanted VariableModel.run_specification {V E Seed : Type*} {X : V → Type*}
    [Finite V] [Finite E] [DecidableEq V] [∀ v, MeasurableSpace (X v)]
    (M : VariableModel V E X) (μ : (v : V) → Measure (X v))
    [∀ v, IsProbabilityMeasure (μ v)] (rule : SelectionRule M Seed) :
    (∀ c : V × ℕ,
      Measure.map (fun T : ResamplingTable X ↦ T c) (resamplingTableMeasure μ) = μ c.1) ∧
    iIndepFun (fun c : V × ℕ ↦ fun T : ResamplingTable X ↦ T c)
      (resamplingTableMeasure μ) ∧
    (∀ (σ : (v : V) → X v) (e : E),
      M.Holds σ e ↔ (fun v : M.vbl e ↦ σ v) ∈ M.bad e) ∧
    (∀ e f : E, M.dependencyGraph.Adj e f ↔
      e ≠ f ∧ ¬Disjoint (M.vbl e) (M.vbl f)) ∧
    (∀ (seed : Seed) (T : ResamplingTable X),
      M.run rule seed T 0 = ⟨fun _ ↦ 0, []⟩ ∧
      ∀ n : ℕ, let p := M.run rule seed T n
        (∀ e : E, rule.choose seed T p.count p.log = some e →
          M.Holds (fun v ↦ T (v, p.count v)) e ∧
          M.run rule seed T (n + 1) =
            ⟨fun v ↦ if v ∈ M.vbl e then p.count v + 1 else p.count v, p.log ++ [e]⟩ ∧
          M.executionLog rule seed T n = some e) ∧
        (rule.choose seed T p.count p.log = none ↔
          ∀ e : E, ¬M.Holds (fun v ↦ T (v, p.count v)) e) ∧
        (rule.choose seed T p.count p.log = none →
          ∀ k : ℕ, M.run rule seed T (n + k) = p ∧
            M.executionLog rule seed T (n + k) = none))

end Cslib.Algorithms.Lean.MoserTardos
