/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic

public section

namespace Cslib.DataRefinement

/-- An abstract data type over operation names `Op` with arguments in `Arg` and results in
`Res`: a state type with a set of initial states and, for each operation `o`, argument `a`
and result `r`, a step relation `s -o(a)/r-> s'`. -/
structure DataType (State Op Arg Res : Type*) where
  init : Set State
  step : State → Op → Arg → Res → State → Prop

/-- A finite execution of a data type from `s` to `t` with operation labels `labels`,
visiting the states `ss` in order. The empty label list executes from `s` to `s`
visiting `[s]`. -/
inductive DataType.Execution {State Op Arg Res : Type*}
    (D : DataType State Op Arg Res) :
    State → List (Op × Arg × Res) → State → List State → Prop
  | refl (s : State) : Execution D s [] s [s]
  | stepL {s t u : State} {o : Op} {a : Arg} {r : Res}
      {labels : List (Op × Arg × Res)} {ss : List State} :
      D.step s o a r t → Execution D t labels u ss →
      Execution D s ((o, a, r) :: labels) u (s :: ss)

/-- A finite operation trace of a data type: a label sequence `o₁(a₁)/r₁, …, oₖ(aₖ)/rₖ`
for which there are an initial state and steps from it. The empty trace counts when an
initial state exists. -/
def DataType.IsTrace {State Op Arg Res : Type*}
    (D : DataType State Op Arg Res) (trace : List (Op × Arg × Res)) : Prop :=
  ∃ s₀ ∈ D.init, ∃ t ss, D.Execution s₀ trace t ss

/-- An infinite execution of a data type: state and label sequences with a step
`sᵢ -lᵢ-> sᵢ₊₁` at every position. -/
def DataType.OmegaExecution {State Op Arg Res : Type*}
    (D : DataType State Op Arg Res) (ss : ℕ → State)
    (labels : ℕ → Op × Arg × Res) : Prop :=
  ∀ i, D.step (ss i) (labels i).1 (labels i).2.1 (labels i).2.2 (ss (i + 1))

/-- A forward simulation from `concrete` to `abstract` over the same operations: a
predicate `J` on concrete states and a map `alpha` from concrete states satisfying `J`
to abstract states, such that every concrete initial state satisfies `J` and maps to an
abstract initial state, and every concrete step from a `J` state stays in `J` and maps
to an abstract step with the same operation, argument and result. -/
structure ForwardSim {C A Op Arg Res : Type*}
    (concrete : DataType C Op Arg Res) (abstract : DataType A Op Arg Res)
    (J : Set C) where
  alpha : { c // c ∈ J } → A
  init_mem : ∀ c, c ∈ concrete.init → c ∈ J
  init_map : ∀ c (hc : c ∈ concrete.init), alpha ⟨c, init_mem c hc⟩ ∈ abstract.init
  step_mem : ∀ {c c' : C} {o : Op} {a : Arg} {r : Res},
    c ∈ J → concrete.step c o a r c' → c' ∈ J
  step_map : ∀ {c c' : C} {o : Op} {a : Arg} {r : Res} (hc : c ∈ J)
    (h : concrete.step c o a r c'),
    abstract.step (alpha ⟨c, hc⟩) o a r (alpha ⟨c', step_mem hc h⟩)

/-- **Data refinement by forward simulation.** A forward simulation maps concrete initial
states to abstract initial states and preserves an invariant `J` and every step with the
same operation, argument and result. Every finite concrete operation trace, including the
empty trace, is an abstract trace; every finite or infinite concrete execution from an
initial state maps pointwise under `alpha` to an abstract execution with the same labels.
Thus a client observing only operations, arguments and results sees no new finite
behavior. This concerns safety only and does not compare termination or divergence of
operations.

Abadi and Lamport, *The existence of refinement mappings*, Theoretical Computer Science
82(2):253–284 (1991), §1.2, conditions R1–R3 and Proposition 1,
https://lamport.azurewebsites.net/pubs/abadi-existence.pdf.
This is the special case with no internal or stuttering steps, with the operation labels
as the externally visible part. -/
theorem_wanted ForwardSim.dataRefinement {C A Op Arg Res : Type*}
    {concrete : DataType C Op Arg Res} {abstract : DataType A Op Arg Res}
    {J : Set C} (f : ForwardSim concrete abstract J) :
    (∀ trace, concrete.IsTrace trace → abstract.IsTrace trace) ∧
    (∀ (s t : C) (labels : List (Op × Arg × Res)) (ss : List C)
      (hs : s ∈ concrete.init),
      concrete.Execution s labels t ss →
      ∃ (hss : ∀ x ∈ ss, x ∈ J) (ht : t ∈ J),
        f.alpha ⟨s, f.init_mem s hs⟩ ∈ abstract.init ∧
        abstract.Execution (f.alpha ⟨s, f.init_mem s hs⟩) labels
          (f.alpha ⟨t, ht⟩) (ss.pmap (fun x hx => f.alpha ⟨x, hx⟩) hss)) ∧
    (∀ (ss : ℕ → C) (labels : ℕ → Op × Arg × Res),
      ss 0 ∈ concrete.init → concrete.OmegaExecution ss labels →
      ∃ hss : ∀ i, ss i ∈ J,
        f.alpha ⟨ss 0, hss 0⟩ ∈ abstract.init ∧
        abstract.OmegaExecution (fun i => f.alpha ⟨ss i, hss i⟩) labels)

end Cslib.DataRefinement
