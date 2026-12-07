/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Cslib.Probability.PMF

/-!
# Schöning's random-walk trial

Natural-number variable indices are zero-based: index `i < n` represents `xᵢ₊₁`.
-/

@[expose] public section

namespace Cslib.Algorithms.Schoning

open Cslib.Logic.LegacyPL

/-- Extend a finite assignment to the natural-number indices of the CNF representation. -/
def extendAssignment (n : Nat) (σ : Fin n → Bool) (x : Nat) : Bool :=
  if h : x < n then σ ⟨x, h⟩ else false

/-- Flip the selected variable in a finite assignment. -/
def flipVariable (n : Nat) (σ : Fin n → Bool) (x : Nat) : Fin n → Bool :=
  fun i => if i.val = x then !(σ i) else σ i

open scoped Classical in
/-- The laws of a bounded random walk, its uniformly initialized output, and its success event. -/
structure Trial (n : Nat) (φ : CNF) where
  /-- Output law from a current assignment with a given number of flips remaining. -/
  run : Nat → (Fin n → Bool) → PMF (Option (Fin n → Bool))
  /-- Output law of one trial. -/
  output : PMF (Option (Fin n → Bool))
  /-- Law of the indicator that the trial returns a satisfying assignment. -/
  success : PMF Bool
  /-- Check satisfaction even when no flips remain. -/
  terminalLaw : ∀ σ, run 0 σ =
    if φ.Satisfies (extendAssignment n σ) then PMF.pure (some σ) else PMF.pure none
  /-- Stop on satisfaction; otherwise sample a position in the first falsified clause and flip. -/
  stepLaw : ∀ t σ, run (t + 1) σ =
    if φ.Satisfies (extendAssignment n σ) then PMF.pure (some σ)
    else match φ.find? (fun C => !decide (C.Satisfies (extendAssignment n σ))) with
      | none => PMF.pure none
      | some [] => PMF.pure none
      | some (literal :: rest) =>
        (Cslib.Probability.PMF.uniformOfFintype (Fin (rest.length + 1))).bind fun i =>
          run t (flipVariable n σ ((literal :: rest).get i).1)
  /-- Draw uniformly from all Boolean assignments and permit at most `3n` flips. -/
  initialLaw : output =
    (Cslib.Probability.PMF.uniformOfFintype (Fin n → Bool)).bind (run (3 * n))
  /-- Success means returning an assignment that satisfies the input formula. -/
  successLaw : success = output.map fun result =>
    match result with
    | none => false
    | some σ => decide (φ.Satisfies (extendAssignment n σ))

/-- **Schöning trial.** For a CNF formula on `n` variables with at most `k` literal occurrences
per clause, draw an assignment uniformly, then make at most `3n` flips. Stop and return the
current assignment as soon as it satisfies the formula. Otherwise choose the first falsified
clause in formula order, draw one of its literal positions uniformly, and negate that variable.
A trial succeeds exactly when it returns a satisfying assignment.

`Trial` specifies the continuation, initial output, and success laws together. Clause positions
preserve repeated literals. Satisfaction is checked after the final permitted flip. An empty
falsified clause returns failure, totalizing the page's undefined sampling branch on a clause
that no assignment can satisfy; no nonemptiness or satisfiability hypothesis is imposed.

Source: U. Schöning, "A Probabilistic Algorithm for k-SAT and Constraint Satisfaction Problems",
40th IEEE Symposium on Foundations of Computer Science (FOCS), 1999. -/
def_wanted schoningTrial (n k : Nat) (φ : CNF)
    (hvars : ∀ C ∈ φ, ∀ literal ∈ C, literal.1 < n)
    (hwidth : ∀ C ∈ φ, C.length ≤ k) : Trial n φ

end Cslib.Algorithms.Schoning

end
