/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes

/-! # Auxiliary-input one-way functions -/

@[expose] public section

namespace Cslib.AuxiliaryInputOneWayFunctionsWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- An inverter with an explicit random-bit budget at each auxiliary-input length.
The arguments of `run` are the auxiliary input, the function output, and the coins.
Deterministic inverters have `coins n = 0`. -/
structure AuxiliaryInputAdversary where
  coins : ℕ → ℕ
  run : List Bool × List Bool × List Bool → List Bool

/-- The fraction of independent uniform input/coin pairs yielding a valid preimage.
Outputs of the wrong length fail; `getD` only represents the returned bitstring as
a function on `Fin`. This uses the finite counting convention of `invertSucc`. -/
noncomputable def auxiliaryInvertSucc (p : Polynomial ℕ)
    (f : (z : List Bool) → (Fin (p.eval z.length) → Bool) → List Bool)
    (A : AuxiliaryInputAdversary) (z : List Bool) : ℚ :=
  (Set.ncard {t : (Fin (p.eval z.length) → Bool) × (Fin (A.coins z.length) → Bool) |
    let candidate := A.run (z, f z t.1, List.ofFn t.2)
    candidate.length = p.eval z.length ∧
      f z (fun i => candidate.getD i.val false) = f z t.1} : ℚ) /
    (2 : ℚ) ^ (p.eval z.length + A.coins z.length)

/-- **Auxiliary-input one-way functions against an adversary class.** The wanted
data is a predicate, specified by its defining equivalence. A family indexed by
bitstrings `z` has input length `p(|z|)` and a single polynomial-time evaluator.
For every adversary in `C`, a negligible bound holds at some index of each
sufficiently large length. The index may depend on both the adversary and the
length, and success means finding any preimage with the same image.

Randomness consists of `A.coins n` independent uniform bits; unused bits may be
ignored. To express probabilistic polynomial-time adversaries, take
`C = {A | IsPolyTime A.run ∧ ∃ q : Polynomial ℕ, ∀ n, A.coins n = q.eval n}`.
Other classes are supplied through `C`. The existing `PPoly` is a class of
decision problems, so using it for string-valued inverters requires a separate
encoding of their output bits. Uniform evaluation follows the convention of
`IsOneWayFunction`; output length is bounded by polynomial running time.

Source: S. Hirahara and M. Nanashima, "One-Way Functions and Zero Knowledge",
STOC 2024, ECCC TR24-063, Definition 4.6. This is the almost-everywhere-in-length
definition; the infinitely-often formulation of R. Ostrovsky and A. Wigderson,
"One-Way Functions Are Essential for Non-Trivial Zero-Knowledge", ISTCS 1993,
is contextual and is not part of this predicate. -/
public def_wanted isAuxiliaryInputOneWayFunction (C : Set AuxiliaryInputAdversary) :
    {P : (p : Polynomial ℕ) →
        ((z : List Bool) → (Fin (p.eval z.length) → Bool) → List Bool) → Prop //
      ∀ p f, P p f ↔
        (∃ evaluator : List Bool × List Bool → List Bool,
          IsPolyTime evaluator ∧
            ∀ z (x : Fin (p.eval z.length) → Bool), evaluator (z, List.ofFn x) = f z x) ∧
        ∀ A ∈ C, ∃ e : ℕ → ℚ, Negligible e ∧
          ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
            ∃ z : List Bool, z.length = n ∧ auxiliaryInvertSucc p f A z < e n}

end Cslib.AuxiliaryInputOneWayFunctionsWanted
