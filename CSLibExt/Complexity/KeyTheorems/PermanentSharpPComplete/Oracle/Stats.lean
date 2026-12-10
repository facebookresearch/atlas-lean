/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Defs
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle.Scan

/-!
# Unary statistics of a dense CNF formula

`stats` reads the dense encoding of a CNF formula and writes, in unary, the two sizes the oracle
algorithm needs to read the permanent: two `true`s per literal slot of the formula, a `false`, and
one `true` more than the number of slots of the first clause (`stats_encodeCNF`). It is the
concatenation of two finite-state scans, so it is polynomial-time (`isPolyTime_stats`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle

open MetaMathlibExt.ComplexityTheory Cslib.Complexity.DenseSAT
open Cslib.Complexity.PolynomialEncoding.StreamScan

/-- **Transitions of the literal counter.** The state holds the first bit of the current two-bit
slot code; a slot whose code starts with `true` (a literal) writes two `true`s. -/
def litStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some b, _ => (none, if b then [true, true] else [])

/-- **States of the first-clause length counter.** Before the first bit (`init`), at the start of a
slot code (`start`), after a first bit `false` (`zero`) or `true` (`one`), and after the first
clause (`done`). -/
inductive FirstQ | init | start | zero | one | done
  deriving DecidableEq

instance : Fintype FirstQ where
  elems := ⟨↑[FirstQ.init, .start, .zero, .one, .done], by decide⟩
  complete x := by cases x <;> decide

/-- **Transitions of the first-clause length counter.** It writes `false` on the first bit, then
one `true` for each two-bit code of the first clause, its terminator `00` included, and nothing
after the first clause. -/
def firstStep : FirstQ → Bool → FirstQ × List Bool
  | .init, b => (if b then .one else .zero, [false])
  | .start, b => (if b then .one else .zero, [])
  | .zero, b => (if b then .start else .done, [true])
  | .one, _ => (.start, [true])
  | .done, _ => (.done, [])

/-- **Unary statistics of an encoded CNF formula.** For a bit list $s$, two `true`s for each
two-bit code of $s$ that starts with `true`, followed by `false` and one `true` for each two-bit
code of $s$ up to and including the first code `00`. On the dense encoding of a nonempty formula
whose first clause has $V$ slots this is $1^{2X} \, 0 \, 1^{V+1}$, where $X$ is the number of
literal slots (`stats_encodeCNF`). -/
def stats (s : List Bool) : List Bool :=
  scan litStep (fun _ => []) none s ++ scan firstStep (fun _ => []) .init s

theorem isPolyTime_stats : IsPolyTime stats :=
  polyAppend (polyScan _ _ _) (polyScan _ _ _)

private theorem flatMap_lits (c : Clause) :
    c.flatMap (fun o => if o.isSome then [true, true] else []) =
      List.replicate (2 * c.countP Option.isSome) true := by
  induction c with
  | nil => rfl
  | cons o c ih =>
    cases o with
    | none => simpa [List.countP_cons] using ih
    | some b =>
      rw [List.flatMap_cons, ih, List.countP_cons_of_pos (by rfl),
        show 2 * (List.countP Option.isSome c + 1) = 2 + 2 * List.countP Option.isSome c by omega,
        List.replicate_add]
      rfl

private theorem litRun_clause (c : Clause) :
    scanRun litStep none (encodeClause c) =
      (none, List.replicate (2 * c.countP Option.isSome) true) := by
  rw [encodeClause, scanRun_append,
    scanRun_flatMap litStep none encodeSlot (fun o => if o.isSome then [true, true] else [])
      (fun o => by cases o <;> rfl)]
  simp [scanRun, litStep, flatMap_lits]

private theorem litRun_cnf (φ : CNF) :
    scanRun litStep none (encodeCNF φ) = (none, List.replicate (2 * numLits φ) true) := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    rw [encodeCNF] at ih
    rw [encodeCNF, List.flatMap_cons, scanRun_append, litRun_clause]
    simp only [ih, numLits, List.map_cons, List.sum_cons, Nat.mul_add, List.replicate_add]

private theorem firstRun_done (l : List Bool) : scanRun firstStep .done l = (.done, []) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [scanRun, firstStep, ih]

private theorem firstRun_slots (c : Clause) :
    scanRun firstStep .start (c.flatMap encodeSlot) =
      (FirstQ.start, List.replicate c.length true) := by
  induction c with
  | nil => rfl
  | cons o c ih =>
    have ho : scanRun firstStep FirstQ.start (encodeSlot o) = (FirstQ.start, [true]) := by
      cases o <;> rfl
    rw [List.flatMap_cons, scanRun_append, ho]
    simp [ih, List.replicate_succ]

private theorem firstRun_clause (c : Clause) :
    scanRun firstStep .init (encodeClause c) =
      (FirstQ.done, false :: List.replicate (c.length + 1) true) := by
  cases c with
  | nil => rfl
  | cons o c =>
    have ho : scanRun firstStep .init (encodeSlot o) = (FirstQ.start, [false, true]) := by
      cases o <;> rfl
    rw [encodeClause, List.flatMap_cons, List.append_assoc, scanRun_append, ho]
    dsimp only
    rw [scanRun_append, firstRun_slots]
    dsimp only
    rw [show scanRun firstStep FirstQ.start [false, false] = (FirstQ.done, [true]) from rfl]
    dsimp only
    rw [List.length_cons, List.replicate_succ' (n := c.length + 1), List.replicate_succ]
    rfl

/-- **Statistics of an encoded formula.** Let $\varphi$ be a nonempty dense CNF formula all of
whose clauses have $V$ slots, and let $X$ be its number of literal slots. Then `stats` sends the
dense encoding of $\varphi$ to $2X$ copies of `true`, then `false`, then $V + 1$ copies of
`true`. -/
theorem stats_encodeCNF (φ : CNF) (V : ℕ) (hφ : φ ≠ []) (hV : ∀ c ∈ φ, c.length = V) :
    stats (encodeCNF φ) =
      List.replicate (2 * numLits φ) true ++ false :: List.replicate (V + 1) true := by
  obtain ⟨c, ψ, rfl⟩ := List.exists_cons_of_ne_nil hφ
  have h2 : scan firstStep (fun _ => []) .init (encodeCNF (c :: ψ)) =
      false :: List.replicate (V + 1) true := by
    rw [encodeCNF, List.flatMap_cons, scan_append, firstRun_clause, scan_eq, firstRun_done,
      hV c (by simp)]
    simp
  rw [stats, h2, scan_eq, litRun_cnf]
  simp

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Oracle
