/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.SymmetricKey.PRF
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.Fintype.EquivFin

/-!
# Exact circuit lower bound for Boolean pseudorandom functions

The statement uses arbitrary function distributions, polynomial-time oracle
distinguishers, and the full binary basis with free wiring.
-/

@[expose] public section

namespace Cslib.BooleanPRFCircuitLowerBoundWanted

open Cslib.Crypto.PRF Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory

/-- A finite-key approximation to an arbitrary distribution on Boolean functions.
Enumerate the functions and sample their cumulative distribution at the grid
`k / 2^(2^n+n+1)`, choosing the first cumulative mass strictly above that point.
The default is unreachable because the total mass is one. The statistical
distance from the original distribution is at most `2^(-n-1)`: there are
`2^(2^n)` outcomes and each cumulative rounding error is less than one grid step.
No computability condition is imposed on the distribution or this approximation. -/
noncomputable def approximateFunctions
    (F : (n : ℕ) → PMF ((Fin n → Bool) → Bool)) (n : ℕ)
    (k : Fin (2 ^ (2 ^ n + n + 1))) : (Fin n → Bool) → Bool := by
  classical
  let e := Fintype.equivFin ((Fin n → Bool) → Bool)
  let cumulative := fun i : Fin (Fintype.card ((Fin n → Bool) → Bool)) =>
    ∑ j : Fin (Fintype.card ((Fin n → Bool) → Bool)),
      if j.val ≤ i.val then (F n (e.symm j)).toReal else 0
  exact e.symm (((List.finRange _).find? fun i =>
    decide ((k.val : ℝ) / (2 ^ (2 ^ n + n + 1) : ℕ) < cumulative i)).getD
      (e (fun _ => false)))

/-- Oracle distinguishers whose output is that of one uniform polynomial-time
oracle machine, using `q(n)` independent fair bits. Both its next-query function
and final decision are polynomial-time computable, and the number of rounds is
polynomial in `n`. Its input encodes unary `n` and the random tape. Queries of
length at most `n` are padded with false to length `n`; longer queries stop the
run. Equality is required for every tape and oracle, so this is an extensional
running-time restriction, rather than merely a bound on oracle queries. -/
def PPT (q : Polynomial ℕ)
    (D : (n : ℕ) → (Fin (q.eval n) → Bool) → OracleComp (Fin n → Bool) Bool Bool) : Prop :=
  ∃ p : Polynomial ℕ,
    ∃ next : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → Bool,
      IsPolyTime next ∧ IsPolyTime final ∧
      ∀ (n : ℕ) (r : Fin (q.eval n) → Bool) (f : (Fin n → Bool) → Bool),
        (D n r).run f =
          evalOracle n next final (fun s => f (fun i => s.getD i.val false))
            (MetaMathlibExt.BitstringEncoding.bitEncode (List.replicate n true, List.ofFn r))
            (p.eval n) []

/-- The full binary Boolean basis, with constants also available at cost one. -/
inductive B2Gate where
  | const : Bool → B2Gate
  | binary : (Bool → Bool → Bool) → ℕ → ℕ → B2Gate

/-- A topologically ordered full-binary-basis circuit. Wires `0, …, n-1` are
free inputs; wire `n+j` is the output of gate `j`. The output may be any wire.
Each list entry costs one, including constants; repeated wires and fan-out are free. -/
structure B2Circuit (n : ℕ) where
  gates : List B2Gate
  output : Fin (n + gates.length)
  wellFormed : ∀ j (h : j < gates.length),
    match gates[j]'h with
    | .const _ => True
    | .binary _ a b => a < n + j ∧ b < n + j

/-- The location of a source wire in the flat evaluation circuit, which uses
seven entries for each source gate and one entry for each free input. -/
def expandedWire (n w : ℕ) : ℕ :=
  if w < n then w else n + 7 * (w - n) + 6

/-- Expand one source gate into seven `ACGate` entries. A binary truth table is
evaluated by its four minterms. These entries implement evaluation only: the
full-binary-basis size is the number of source gates, not the expanded length. -/
def expandGate (n j : ℕ) : B2Gate → List (ACGate n)
  | .const b => List.replicate 7 (.const b)
  | .binary op a b =>
    let a' := expandedWire n a
    let b' := expandedWire n b
    let start := n + 7 * j
    [.notGate a', .notGate b',
      if op true true then .andGate [a', b'] else .const false,
      if op true false then .andGate [a', start + 1] else .const false,
      if op false true then .andGate [start, b'] else .const false,
      if op false false then .andGate [start, start + 1] else .const false,
      .orGate [start + 2, start + 3, start + 4, start + 5]]

/-- Evaluate a full-binary-basis circuit through the existing flat-circuit
evaluator, selecting the designated output after expanding its gates. -/
def B2Circuit.eval {n : ℕ} (C : B2Circuit n) (x : Fin n → Bool) : Bool :=
  (circuitEval
    (List.ofFn (fun i : Fin n => ACGate.var i) ++
      C.gates.zipIdx.flatMap (fun (g, j) => expandGate n j g)) x).getD
        (expandedWire n C.output.val) false

/-- **Boolean pseudorandom functions require circuits of size at least `2n-2`.**
For any family of distributions on Boolean functions of `n` inputs that is
indistinguishable from uniformly random functions by probabilistic polynomial-time
oracle adversaries, eventually every length has a supported function for which
every full-binary-basis circuit has at least `2n-2` gates.

The arbitrary distributions are represented in the finite-key `PRFSecure` API
by `approximateFunctions`. Its negligible statistical error makes security of
this approximation equivalent to security of the original distributions.
Quantification over `q` covers every polynomial random-tape length; `PPT q`
requires uniform polynomial running time. Sampling and function evaluation need
not be efficient. Constants cost one gate and input/output wiring costs zero.

Source: Z. Fan, J. Li and T. Yang, "The Exact Complexity of Pseudorandom
Functions and the Black-Box Natural Proof Barrier for Bootstrapping Results in
Computational Complexity", Proceedings of the 54th Annual ACM Symposium on
Theory of Computing (STOC), 2022. -/
theorem_wanted boolean_prf_circuit_size_lower_bound
    (F : (n : ℕ) → PMF ((Fin n → Bool) → Bool))
    (hF : ∀ q : Polynomial ℕ, PRFSecure (approximateFunctions F) (PPT q)) :
    ∀ᶠ n in Filter.atTop, ∃ f ∈ (F n).support,
      ∀ C : B2Circuit n, (∀ x, C.eval x = f x) → 2 * n - 2 ≤ C.gates.length

end Cslib.BooleanPRFCircuitLowerBoundWanted
