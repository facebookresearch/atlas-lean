/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Basic

/-!
# Dynamic partial sums over a group

The problem maintains an array over a finite group under point updates and prefix-sum
queries. Indices are zero-based (`Fin n`): `sum i` returns `A[0] + … + A[i]`, the page's
`A[1] + … + A[i+1]`. Prefix sums fold in index order, so the statement covers non-abelian
groups. Elements are encoded injectively in `encodingWidth G = ⌈log₂ |G|⌉` bits, carried in
the specification. A structure serves each operation input with a cell-probe program chosen
without seeing the memory; `Structure.run` executes operation sequences with `Program.run`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe.DynamicPartialSums

/-- Bits per group element: `δ = ⌈log₂ |G|⌉`, the page's encoding width. -/
def encodingWidth (G : Type*) [AddGroup G] [Fintype G] : ℕ :=
  Nat.clog 2 (Fintype.card G)

/-- Operation inputs of the dynamic partial sums problem over `G`. -/
inductive Op (G : Type*) (n : ℕ) where
  /-- `update i g`: set `A[i]` to `g`, with no answer. -/
  | update (i : Fin n) (g : G)
  /-- `sum i`: return the prefix sum `A[0] + … + A[i]`. -/
  | sum (i : Fin n)

/-- Ordered prefix sum `A[0] + … + A[i]`, folding `List.sum` over indices `0, …, i` in
order, so the sum is well defined for non-abelian `G`. This is the page's
`A[1] + … + A[i+1]` under zero-based indices. -/
def prefixSum {G : Type*} [AddGroup G] {n : ℕ} (A : Fin n → G) (i : Fin n) : G :=
  List.sum (((List.finRange n).take (i.val + 1)).map A)

/-- Sequential reference semantics: fold the operations over the logical array, starting
from the all-zero array. Updates set one entry and yield no answer; each sum appends its
ordered prefix sum. Returns the answers in order and the final array. -/
def runSequential {G : Type*} [AddGroup G] (n : ℕ) (ops : List (Op G n)) :
    List G × (Fin n → G) :=
  ops.foldl (fun acc op =>
    match op with
    | .update i g => (acc.1, Function.update acc.2 i g)
    | .sum i => (acc.1 ++ [prefixSum acc.2 i], acc.2))
    (([], fun _ => 0) : List G × (Fin n → G))

/-- A dynamic cell-probe structure for partial sums: initial memory plus one program per
operation input, chosen without seeing the memory contents. -/
structure Structure (G : Type*) (n cells width : ℕ) where
  /-- Initial memory, representing the all-zero array. -/
  init : Memory cells width
  /-- `update i g` program; its returned `Unit` is discarded. -/
  updateProg : Fin n → G → Program cells width Unit
  /-- `sum i` program, returning the queried prefix sum. -/
  sumProg : Fin n → Program cells width G

/-- Execute an operation sequence from `S.init` with `Program.run`, threading the memory
and collecting the answers of the sum queries in order. -/
def Structure.run {G : Type*} {n cells width : ℕ} (S : Structure G n cells width)
    (ops : List (Op G n)) : List G × Memory cells width :=
  ops.foldl (fun acc op =>
    match op with
    | .update i g =>
      let r := (S.updateProg i g).run acc.2
      (acc.1, r.memory)
    | .sum i =>
      let r := (S.sumProg i).run acc.2
      (acc.1 ++ [r.result], r.memory))
    (([], S.init) : List G × Memory cells width)

/-- **The dynamic partial sums problem over a group.** Let `(G, +)` be a finite group whose
elements are encoded in `δ = ⌈log₂ |G|⌉` bits (`encodingWidth`), witnessed by an injective
encoding `G → BitVec (encodingWidth G)` carried in the specification. The problem maintains
an array `A ∈ Gⁿ`, initially all zero, under `update i g`, which sets `A[i]` to `g`, and
`sum i`, which returns the ordered prefix sum `A[0] + … + A[i]` (in this order when `G`
is non-abelian). A dynamic cell-probe structure (`Structure`) serves each operation input
with a program chosen without seeing the memory; it is correct when, on every operation
sequence from its initial memory, its answers (`Structure.run`) agree with the sequential
reference (`runSequential`) from the all-zero array. Indices are zero-based, so `sum i`
is the page's `A[1] + … + A[i+1]`.

Sources: Mihai Pătraşcu, Erik D. Demaine, *Logarithmic Lower Bounds in the Cell-Probe
Model*, SIAM Journal on Computing 35(4) (2006), arXiv:cs/0502041; Michael L. Fredman,
Michael E. Saks, *The Cell Probe Complexity of Dynamic Data Structures*, STOC (1989). -/
def_wanted dynamicPartialSums (G : Type*) [AddGroup G] [Fintype G] (n cells width : ℕ) :
    { spec : (G → BitVec (encodingWidth G)) × (Structure G n cells width → Prop) //
      Function.Injective spec.1 ∧
        ∀ S : Structure G n cells width,
          spec.2 S ↔ ∀ ops : List (Op G n), (S.run ops).1 = (runSequential n ops).1 }

end Cslib.Algorithms.Lean.CellProbe.DynamicPartialSums
