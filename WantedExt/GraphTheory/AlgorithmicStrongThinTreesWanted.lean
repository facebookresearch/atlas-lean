/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/AlgorithmicThinTrees.lean` (OpenAI, https://github.com/openai/math),
revision `3344da59991ed94f9ba711217b29c1d760badfa6`.
Upstream attribution: OpenAI (the source file has no separate copyright notice).
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (as listed in `lean/formalization.yaml`).
This version uses the existing endpoint-map cut and keeps compressed edge identities as pairs.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Computability.Encoding
public import Mathlib.Data.Fintype.Sigma
public import MathlibExt.Combinatorics.EndpointMapMultigraph

/-!
# Deterministic polynomial-bit construction of strong thin trees

One fixed finite-control machine must handle both input formats. Its charged step reads the
heads of all bit stacks and applies all stack actions simultaneously. Time is measured in the
length of the framed input, not in the number of copies represented by binary multiplicities.
-/

namespace WantedExt.GraphTheory.AlgorithmicStrongThinTrees

private inductive StackAction where
  | stay
  | pop
  | push (bit : Bool)

private def StackAction.apply : StackAction → List Bool → List Bool
  | .stay, s => s
  | .pop, s => s.tail
  | .push b, s => b :: s

private structure Instruction (stackCount stateCount : ℕ) where
  next : Option (Fin stateCount)
  actions : Fin stackCount → StackAction

private structure BitStackMachine where
  stackCount : ℕ
  stateCount : ℕ
  initial : Fin stateCount
  inputStack : Fin stackCount
  outputStack : Fin stackCount
  table : List (Instruction stackCount stateCount)

private structure Configuration (stackCount stateCount : ℕ) where
  state : Option (Fin stateCount)
  contents : Fin stackCount → List Bool

private def topTag : List Bool → ℕ
  | [] => 0
  | false :: _ => 1
  | true :: _ => 2

private def headDigits : (s : ℕ) → (Fin s → List Bool) → ℕ
  | 0, _ => 0
  | s + 1, contents => topTag (contents 0) + 3 * headDigits s (fun i => contents i.succ)

private def BitStackMachine.step (M : BitStackMachine)
    (x : Configuration M.stackCount M.stateCount) : Configuration M.stackCount M.stateCount :=
  match x.state with
  | none => x
  | some q =>
    let index := 3 ^ M.stackCount * q.val + headDigits M.stackCount x.contents
    match M.table[index]? with
    | none => ⟨none, x.contents⟩
    | some row => ⟨row.next, fun i => (row.actions i).apply (x.contents i)⟩

private def BitStackMachine.run (M : BitStackMachine) (input : List Bool) (steps : ℕ) :
    Configuration M.stackCount M.stateCount :=
  (M.step^[steps]) ⟨some M.initial, fun i => if i = M.inputStack then input else []⟩

-- The low-to-high numeral has no payload for zero. Each data bit is preceded by zero.
private def framedNat (n : ℕ) : List Bool :=
  (Computability.encodeNat n).flatMap (fun b => [false, b]) ++ [true]

private structure ExplicitInput where
  n : ℕ
  m : ℕ
  k : ℕ
  left : Fin m → Fin n
  right : Fin m → Fin n
  loopless : ∀ e, left e ≠ right e

private structure CompressedInput where
  n : ℕ
  p : ℕ
  k : ℕ
  left : Fin p → Fin n
  right : Fin p → Fin n
  ordered : ∀ i, left i < right i
  distinct : Function.Injective (fun i => (left i, right i))
  multiplicity : Fin p → ℕ

private abbrev CompressedInput.Edge (x : CompressedInput) := Σ i : Fin x.p, Fin (x.multiplicity i)

private inductive Input where
  | explicit (x : ExplicitInput)
  | compressed (x : CompressedInput)

private def Input.vertexCount : Input → ℕ
  | .explicit x => x.n
  | .compressed x => x.n

private def Input.encode : Input → List Bool
  | .explicit x => false :: (framedNat x.n ++ framedNat x.m ++ framedNat x.k ++
      (List.ofFn fun e : Fin x.m => framedNat (x.left e).val ++ framedNat (x.right e).val).flatten)
  | .compressed x => true :: (framedNat x.n ++ framedNat x.p ++ framedNat x.k ++
      (List.ofFn fun i : Fin x.p =>
        framedNat (x.left i).val ++ framedNat (x.right i).val ++
          framedNat (x.multiplicity i)).flatten)

private def IsEdgeConnected {n : ℕ} {E : Type} [Fintype E] (left right : E → Fin n) (k : ℕ) :
    Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    k ≤ (EndpointMapMultigraph.cut left right S).card

private def Input.Valid : Input → Prop
  | .explicit x => 1 ≤ x.n ∧ 1 ≤ x.k ∧ IsEdgeConnected x.left x.right x.k
  | .compressed x => 1 ≤ x.n ∧ 1 ≤ x.k ∧
      IsEdgeConnected (fun e : x.Edge => x.left e.1) (fun e : x.Edge => x.right e.1) x.k

private def IsSpanningConnected {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]
    (left right : E → Fin n) (T : Finset E) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    (EndpointMapMultigraph.cut left right S ∩ T).Nonempty

-- Minimality is with respect to full cut connectivity on all vertices, not on the edge support.
private def IsThinSpanningTree {n : ℕ} {E : Type} [Fintype E] [DecidableEq E] (C : ℝ) (k : ℕ)
    (left right : E → Fin n) (T : Finset E) : Prop :=
  IsSpanningConnected left right T ∧
    (∀ e ∈ T, ¬ IsSpanningConnected left right (T.erase e)) ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      let cut := EndpointMapMultigraph.cut left right S
      ((cut ∩ T).card : ℝ) ≤ C / (k : ℝ) * (cut.card : ℝ)

private def Input.ThinOutput (C : ℝ) : Input → List Bool → Prop
  | .explicit x, bits =>
    ∃ es : List (Fin x.m), es.Nodup ∧ bits = es.flatMap (fun e => framedNat e.val) ∧
      IsThinSpanningTree C x.k x.left x.right es.toFinset
  | .compressed x, bits =>
    ∃ es : List x.Edge, es.Nodup ∧
      bits = es.flatMap (fun e => framedNat e.1.val ++ framedNat e.2.val) ∧
      IsThinSpanningTree C x.k (fun e => x.left e.1) (fun e => x.right e.1) es.toFinset

/-- There are an absolute constant `C > 0`, one fixed bit-stack machine, and natural numbers
`a > 0` and `d` such that after `a * (L + 1)^d` charged steps it has halted on every valid input of
bit length `L`. The graph is loopless and `k`-edge-connected with `k ≥ 1` and at least one vertex.
The whole output stack is the framed encoding of a list of distinct edge identities forming a
spanning tree. On every nonempty proper cut the tree uses at most `C / k` times the input cut
size, counting parallel edges separately. A one-vertex input produces the empty output word.
The same machine works on ordered streams of explicit copies and on compressed multiplicities;
it need not empty the other stacks when it halts.

This records the claim of an unrefereed preprint, not an established result: the
existence of such spanning trees is the algorithmic form of the thin tree conjecture
(Goddyn), an open problem. The construction bound is stated as Theorem 1.1 (p. 2,
equation (1.1), and §6) of the unrefereed preprint OpenAI,
[*A polynomial-time construction of strong thin trees*][paper] (23 September 2026),
the only source cited for it. The [pinned Lean comparator][code] specifies the framing
and the charged finite-control transition model used in this statement.

[paper]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-polynomial-time-construction-of-strong-thin-trees-September-23-2026/paper.pdf
[code]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/AlgorithmicThinTrees.lean#L35-L95 -/
public theorem_wanted algorithmic_strong_thin_trees :
    ∃ C : ℝ, 0 < C ∧ ∃ M : BitStackMachine, ∃ a d : ℕ, 0 < a ∧
      ∀ x : Input, x.Valid →
        let output := M.run x.encode (a * (x.encode.length + 1) ^ d)
        output.state = none ∧ x.ThinOutput C (output.contents M.outputStack) ∧
          (x.vertexCount = 1 → output.contents M.outputStack = [])

end WantedExt.GraphTheory.AlgorithmicStrongThinTrees
