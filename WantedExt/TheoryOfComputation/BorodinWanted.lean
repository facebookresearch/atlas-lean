/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.NCPoly

@[expose] public section

set_option autoImplicit false

namespace Cslib.BorodinWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding

/-- Space constructibility in its function-computation form: a finite-state
binary multi-tape machine computes the binary encoding of `s n` from `1^n`,
halts, and uses at most `c₁ * s n + c₂` work-tape cells. Together with the
logarithmic lower bound below, this is the usual constructibility convention
for space classes with bounds taken up to constant factors. -/
def IsSpaceConstructible (s : ℕ → ℕ) : Prop :=
  ∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State)
    (tm : _root_.Turing.MultiTapeTM k Bool State),
    ∀ n, tm.Computes (List.replicate n true) (bitEncode (s n)) ∧
      tm.RunsInSpace (List.replicate n true) (c₁ * s n + c₂)

/-- Gate-query uniformity in space `O(s(n))`. One finite-state binary
multi-tape machine computes the gate count from `1^n`; another computes the
kind and references of gate `j` from the canonical encoding of `(1^n, j)`.
Both halt on the indicated queries. Space is measured in the original `n`,
including for gate queries, and excludes the input and output tapes. -/
def SpaceUniformCircuitFamily (s : ℕ → ℕ)
    (C : (n : ℕ) → List (ACGate n)) : Prop :=
  (∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State)
    (tm : _root_.Turing.MultiTapeTM k Bool State),
    ∀ n, tm.Computes (List.replicate n true) (bitEncode (C n).length) ∧
      tm.RunsInSpace (List.replicate n true) (c₁ * s n + c₂)) ∧
  ∃ (c₁ c₂ k : ℕ) (State : Type) (_ : Finite State)
    (tm : _root_.Turing.MultiTapeTM k Bool State),
    ∀ n j (hj : j < (C n).length),
      tm.Computes (bitEncode ((List.replicate n true, j) : List Bool × ℕ))
        (bitEncode (acGateToPair ((C n)[j]'hj))) ∧
      tm.RunsInSpace (bitEncode ((List.replicate n true, j) : List Bool × ℕ))
        (c₁ * s n + c₂)

/-- Languages decided by `O(s(n))`-space-uniform bounded-fan-in Boolean
circuits of depth `O(d(n))` and size `2^(O(s(n)))`. Gates reference only
strictly earlier gates; the basis is constants, inputs, NOT, AND and OR,
with AND/OR fan-in at most two. The last gate is the output. All constants
are independent of the input length. -/
def UniformSpaceDepth (s d : ℕ → ℕ) : Set (Set (List Bool)) :=
  {L | ∃ (a b c e : ℕ) (C : (n : ℕ) → List (ACGate n)),
    SpaceUniformCircuitFamily s C ∧
    ∀ n, WellFormedCircuit (C n) ∧ IsModFree (C n) ∧ IsFanInLeTwo (C n) ∧
      (C n).length ≤ 2 ^ (a * s n + b) ∧
      circuitDepth (C n) ≤ c * d n + e ∧
      ∀ x : List Bool, x.length = n →
        (x ∈ L ↔
          (circuitEval (C n) (fun i => x.getD (i : ℕ) false)).getLast? = some true)}

/-- **Borodin's quantitative simulations and NC(poly) = PSPACE.** For every
space-constructible bound `s` at least logarithmic in the input length,
`O(s(n))`-space-uniform bounded-fan-in circuits of depth `O(s(n))` decide
languages in deterministic space `O(s(n))`, and nondeterministic space
`O(s(n))` is contained in the same uniform circuit model with depth
`O(s(n)^2)`. The standard size bound `2^(O(s(n)))` ensures gate names fit
in `O(s(n))` space. The logarithmic lower bound is written using the padded
binary logarithm `Nat.log 2 (n + 1)`; affine constants absorb rounding and
small inputs. Space constructibility uses the function-computation form.

The polynomial corollary is included explicitly: a decision problem `L`
belongs to `PSPACE` if and only if the total promise problem
`(langOf L, (langOf L)ᶜ)` belongs to the existing `NCPoly` class.

Source: Allan Borodin, "On relating time and space to size and depth",
SIAM Journal on Computing 6(4) (1977), 733–744. -/
public theorem_wanted borodin :
  (∀ (s : ℕ → ℕ) (hs : IsSpaceConstructible s)
    (hlog : ∀ n, Nat.log 2 (n + 1) ≤ s n),
    UniformSpaceDepth s s ⊆ Cslib.Turing.MultiTapeTM.DSPACE s ∧
      NSPACE s ⊆ UniformSpaceDepth s (fun n => s n ^ 2)) ∧
  (∀ L : DecisionProblem, (langOf L, (langOf L)ᶜ) ∈ NCPoly ↔ L ∈ PSPACE)

end Cslib.BorodinWanted
