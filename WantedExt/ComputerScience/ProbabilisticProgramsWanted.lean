/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.IMP.ProbabilisticProgram
public import CSLibExt.Languages.IMP.ProbabilisticProgramRuntime

/-!
# Probabilistic programs with a run-time model: specification

The run-time-model clauses of Kaminski, Katoen, Matheja and Olmedo, ESOP 2016,
Section 2, gathered as one proposition over the proved
`Cslib.IMP.ProbabilisticProgram` model: distribution expressions denote
state-indexed `PMF`s of total mass one, each of the eight command forms takes
its stated cost and effect, demonic choice resolves to the branch with the
greatest run-time, deterministic expressions are Dirac point masses, and a
program is fully probabilistic exactly when it contains no demonic choice.
-/

@[expose] public section

namespace Cslib.IMP.ProbabilisticProgram

/-- **Demonic one-step cost.** The cost of one costed `step` of command `c` in state `σ` with
continuation stack `pending`, plus the continuation cost `f`, resolved demonically: the
immediate cost plus the supremum, over the alternatives the step offers the scheduler, of the
expected value of `f` under each alternative. Here `f` sends abort (`none`) and each normal
successor (`some (σ', todo)`) to its run-time. Taking the supremum is the source's worst-case
convention for `□`: of the two branches, the scheduler executes the one with the greatest
run-time.

Source: B. L. Kaminski, J.-P. Katoen, C. Matheja and F. Olmedo, "Weakest precondition
reasoning for expected run-times of probabilistic programs", *Programming Languages and
Systems (ESOP 2016)*, LNCS 9632, Springer, 2016, pp. 364–389,
doi 10.1007/978-3-662-49498-1_15, extended version arXiv:1601.01001v2, Section 2. -/
noncomputable def demonicStepCost {Var Val : Type*} [DecidableEq Var]
    (c : ProbabilisticProgram Var Val) (σ : Var → Val)
    (pending : List (ProbabilisticProgram Var Val))
    (f : Option ((Var → Val) × List (ProbabilisticProgram Var Val)) → ENNReal) :
    ENNReal :=
  let s := c.step σ pending
  (s.1 : ENNReal) + ⨆ alt ∈ s.2, ∑' x, alt x * f x

/-- **Probabilistic programs with a run-time model.** For types `Var` of variables and `Val` of
values, program states are `Σ = Var → Val`, with `σ` the current state and `pending` the
continuation stack: the commands still left to run, in order, after the current command. A
distribution expression denotes `⟦μ⟧ : Σ → PMF Val` (of total mass one, by the `PMF` type) and
`⟦μ : v⟧(σ)` is `(μ σ) v`; a probabilistic guard denotes `Σ → PMF Bool`; deterministic
expressions are Dirac point masses (`PMF.pure`); the eight command forms
(`empty`, `skip`, `halt`, `x :≈ μ`, `C₁; C₂`, `{C₁} □ {C₂}`,
`if (ξ) {C₁} else {C₂}`, `while (ξ) {C}`) take the stated costs and effects,
with each guard evaluation costing one unit; demonic choice resolves to the branch with the
greatest run-time (the demonic one-step cost of `choice` is the maximum of the two continuation
costs, the supremum over the scheduler's alternatives); and a program is fully probabilistic
exactly when it contains no demonic choice. Sequencing is the administrative step that runs the
left operand first, at zero cost. `DecidableEq Var` is the Lean-side requirement of state update.

Source: B. L. Kaminski, J.-P. Katoen, C. Matheja and F. Olmedo, "Weakest precondition
reasoning for expected run-times of probabilistic programs", *Programming Languages and
Systems (ESOP 2016)*, LNCS 9632, Springer, 2016, pp. 364–389,
doi 10.1007/978-3-662-49498-1_15, extended version arXiv:1601.01001v2, Section 2
(the complement `⟦ξ : false⟧ = 1 - ⟦ξ : true⟧` and the Dirac footnote are the source's;
fully probabilistic programs are Section 3, footnote 2). -/
public theorem_wanted runTimeModel_spec {Var Val : Type*} [DecidableEq Var]
    (σ : Var → Val) (pending : List (ProbabilisticProgram Var Val)) :
    (empty.step σ pending = (0, [PMF.pure (some (σ, pending))]))
    ∧ (skip.step σ pending = (1, [PMF.pure (some (σ, pending))]))
    ∧ (halt.step σ pending = (0, [PMF.pure none]))
    ∧ (∀ (x : Var) (μ : (Var → Val) → PMF Val),
        (assign x μ).step σ pending =
          (1, [(μ σ).map fun v => some (Function.update σ x v, pending)]))
    ∧ (∀ (c d : ProbabilisticProgram Var Val),
        (seq c d).step σ pending = (0, [PMF.pure (some (σ, c :: d :: pending))]))
    ∧ (∀ (c d : ProbabilisticProgram Var Val),
        (choice c d).step σ pending =
          (0, [PMF.pure (some (σ, c :: pending)), PMF.pure (some (σ, d :: pending))]))
    ∧ (∀ (c d : ProbabilisticProgram Var Val) (σ' : Var → Val)
        (pending' : List (ProbabilisticProgram Var Val))
        (f : Option ((Var → Val) × List (ProbabilisticProgram Var Val)) → ENNReal),
        demonicStepCost (choice c d) σ' pending' f =
          max (f (some (σ', c :: pending'))) (f (some (σ', d :: pending'))))
    ∧ (∀ (ξ : (Var → Val) → PMF Bool) (c d : ProbabilisticProgram Var Val),
        (ite ξ c d).step σ pending =
          (1, [(ξ σ).map fun b => some (σ, (cond b c d) :: pending)]))
    ∧ (∀ (ξ : (Var → Val) → PMF Bool) (c : ProbabilisticProgram Var Val),
        («while» ξ c).step σ pending =
          (1, [(ξ σ).map fun b =>
            some (σ, if b then c :: («while» ξ c) :: pending else pending)]))
    ∧ (∀ (x : Var) (e : (Var → Val) → Val),
        (assign x fun σ'' => PMF.pure (e σ'')).step σ pending =
          (1, [PMF.pure (some (Function.update σ x (e σ), pending))]))
    ∧ (∀ (c d : ProbabilisticProgram Var Val),
        (ite (fun _ => PMF.pure true) c d).step σ pending =
          (1, [PMF.pure (some (σ, c :: pending))]))
    ∧ (∀ (c d : ProbabilisticProgram Var Val),
        (ite (fun _ => PMF.pure false) c d).step σ pending =
          (1, [PMF.pure (some (σ, d :: pending))]))
    ∧ (∀ (c : ProbabilisticProgram Var Val),
        («while» (fun _ => PMF.pure true) c).step σ pending =
          (1, [PMF.pure (some (σ, c :: («while» (fun _ => PMF.pure true) c) :: pending))]))
    ∧ (∀ (c : ProbabilisticProgram Var Val),
        («while» (fun _ => PMF.pure false) c).step σ pending =
          (1, [PMF.pure (some (σ, pending))]))
    ∧ (empty : ProbabilisticProgram Var Val).IsFullyProbabilistic
    ∧ (skip : ProbabilisticProgram Var Val).IsFullyProbabilistic
    ∧ (halt : ProbabilisticProgram Var Val).IsFullyProbabilistic
    ∧ (∀ (x : Var) (μ : (Var → Val) → PMF Val),
        (assign x μ).IsFullyProbabilistic)
    ∧ (∀ (c d : ProbabilisticProgram Var Val),
        (seq c d).IsFullyProbabilistic ↔
          c.IsFullyProbabilistic ∧ d.IsFullyProbabilistic)
    ∧ (∀ (c d : ProbabilisticProgram Var Val), ¬ (choice c d).IsFullyProbabilistic)
    ∧ (∀ (ξ : (Var → Val) → PMF Bool) (c d : ProbabilisticProgram Var Val),
        (ite ξ c d).IsFullyProbabilistic ↔
          c.IsFullyProbabilistic ∧ d.IsFullyProbabilistic)
    ∧ (∀ (ξ : (Var → Val) → PMF Bool) (c : ProbabilisticProgram Var Val),
        («while» ξ c).IsFullyProbabilistic ↔ c.IsFullyProbabilistic)

end Cslib.IMP.ProbabilisticProgram
