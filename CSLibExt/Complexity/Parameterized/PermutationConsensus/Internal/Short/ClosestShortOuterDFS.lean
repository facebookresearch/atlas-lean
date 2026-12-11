/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortOuter

@[expose] public section

/-! # The actual outer DFS machine on a ready canonical root -/

namespace Cslib.Complexity.ClosestShortOuter

open Turing Function MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program
open PermutationConsensus.ClosestSearch (permWord)
open PermutationConsensus.ClosestSearch.ShortLocalTrace
open DepthFirst.Typed (encodeOutcome)

set_option autoImplicit false

/- Uniform payload-size bound over all in-budget nodes of a fixed input. -/
def payloadBound (W R d : ℕ) : ℕ := contextSize R d + 2 * W + 1 + d

/- The typed fanout bound, multiplied by the maximum length of one outer frame. -/
def frameBound (W R d : ℕ) : ℕ := fanout d * (2 * payloadBound W R d + 1)

/- Uniform local clock given a uniform inner bound. -/
def localBound (W R n d rows inner : ℕ) : ℕ := overhead W R n d d + inner * rows

private theorem frames_le {xs : List (List Bool)} {N : ℕ} (h : ∀ x ∈ xs, x.length ≤ N) :
    (DepthFirst.frames xs).length ≤ xs.length * (2 * N + 1) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [DepthFirst.frames_cons, List.length_append, length_delimit, List.length_cons,
      Nat.succ_mul]
    calc
      _ ≤ (2 * N + 1) + xs.length * (2 * N + 1) := Nat.add_le_add (by omega) ht
      _ = _ := by ring

/- The exact wired visit relation is asserted only on canonical in-budget nodes. -/
def WireVisit {n : ℕ} (rows : List (Equiv.Perm (Fin n))) (d : ℕ)
    (x : List Bool) (out : DepthFirst.Outcome) : Prop :=
  let ctx := outerContext (rows.map permWord) d
  ∃ a : SearchNode n, a.1 ≤ d ∧ x = wireNode ctx a ∧
    out = encodeOutcome (wireNode ctx) (outerClassify rows d a)

private theorem payload_le {n d : ℕ} (rows : List (Equiv.Perm (Fin n)))
    (base : Equiv.Perm (Fin n)) (a : SearchNode n) (h : a.1 ≤ d) :
    (wireNode (outerContext (rows.map permWord) d) a).length ≤
      payloadBound (bitEncode (permWord base)).length (bitEncode (rows.map permWord)).length d := by
  rw [wireNode_length _ _ base, outerContext_length]
  unfold payloadBound contextSize
  omega

/- A typed worklist derivation becomes the same ordered wired derivation with explicit
payload and child-frame bounds. -/
theorem wire_visits {n d : ℕ} (rows : List (Equiv.Perm (Fin n)))
    (base : Equiv.Perm (Fin n)) {xs log : List (SearchNode n)} {answer : Bool}
    (h : DepthFirst.Typed.Visits (outerClassify rows d) xs answer log)
    (hxs : ∀ a ∈ xs, a.1 ≤ d) :
    let ctx := outerContext (rows.map permWord) d
    let W := (bitEncode (permWord base)).length
    let R := (bitEncode (rows.map permWord)).length
    DepthFirst.Visits (WireVisit rows d) (payloadBound W R d) (frameBound W R d)
      (xs.map (wireNode ctx)) answer log.length := by
  let ctx := outerContext (rows.map permWord) d
  have hchild (a : SearchNode n) (cs : List (SearchNode n))
      (ha : a.1 ≤ d) (hc : outerClassify rows d a = .children cs) :
      ∀ u ∈ cs, u.1 ≤ d := by
    intro u hu
    exact (Nat.le_of_lt ((outer_children_bound hc).2 u hu)).trans ha
  apply DepthFirst.Typed.Visits.to_wire_of_invariant (wireNode ctx)
    (good := fun a : SearchNode n => a.1 ≤ d) _ (payload_le rows base) _ hchild h hxs
  · exact fun a ha => ⟨a, ha, rfl, rfl⟩
  · intro a cs ha hc
    have hlen := frames_le (xs := cs.map (wireNode ctx)) (fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact payload_le rows base u (hchild a cs ha hc u hu))
    rw [List.length_map] at hlen
    exact hlen.trans (Nat.mul_le_mul_right _ (outer_children_bound hc).1)

variable {J A : Type} [DecidableEq J] [DecidableEq A] [Fintype J] [Fintype A]
variable (P : ClosestOuterRowScan.Inner J A)

omit [DecidableEq A] [Fintype J] [Fintype A] in
/- Bound the precise charged clock of a canonical node by one uniform outer-visit clock. -/
theorem localTime_le {n d U : ℕ} (rows : List (Equiv.Perm (Fin n))) (base : Equiv.Perm (Fin n))
    (a : SearchNode n) (h : a.1 ≤ d)
    (hU : ∀ x y : Equiv.Perm (Fin n), P.cost (permWord x) (permWord y) d ≤ U) :
    localTime P rows d a ≤ localBound (bitEncode (permWord base)).length
      (bitEncode (rows.map permWord)).length n d rows.length U := by
  have hcharge := ClosestOuterRowScan.charge_le P (permWord a.2) d U (rows.map permWord) (by
    intro z hz
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
    exact hU a.2 y)
  rw [List.length_map] at hcharge
  unfold localTime localBound
  dsimp only
  rw [permWord_bitLength_eq a.2 base]
  exact Nat.add_le_add (overhead_mono _ _ _ _ h) hcharge

/- Connect any bounded typed trace to the actual finite DFS machine, with a uniform bound for
one inner radius check. The returned stack contains exactly the derivation's Boolean answer. -/
theorem host_run {n d U : ℕ} (spec : Correct P n d) (rows : List (Equiv.Perm (Fin n)))
    (base : Equiv.Perm (Fin n)) {xs log : List (SearchNode n)} {answer : Bool}
    (h : DepthFirst.Typed.Visits (outerClassify rows d) xs answer log)
    (hxs : ∀ a ∈ xs, a.1 ≤ d)
    (hU : ∀ x y : Equiv.Perm (Fin n), P.cost (permWord x) (permWord y) d ≤ U) :
    let ctx := outerContext (rows.map permWord) d
    let startWord := DepthFirst.frames (xs.map (wireNode ctx))
    let W := (bitEncode (permWord base)).length
    let R := (bitEncode (rows.map permWord)).length
    let C := component P
    RunLe C.machine.m
      (C.haltTime startWord.length (payloadBound W R d) (frameBound W R d)
        (localBound W R n d rows.length U) log.length)
      (initList C.machine startWord) (haltList C.machine [answer]) := by
  have ht := wire_visits rows base h hxs
  apply (component P).runLe_halt (visit := WireVisit rows d) _ ht
  rintro x o ⟨a, ha, rfl, rfl⟩ _ _
  obtain ⟨v, T, hr, he⟩ := local_run P spec rows a ha
  exact ⟨v, T, hr.mono (localTime_le P rows base a ha hU), he⟩

private theorem haltTime_mono (C : DepthFirst.Component (K J) (Lab A)) (I B F L : ℕ)
    {n k : ℕ} (h : n ≤ k) : C.haltTime I B F L n ≤ C.haltTime I B F L k := by
  unfold DepthFirst.Component.haltTime
  dsimp only
  gcongr

/- The canonical short outer root uses the actual depth-first host and the checked outer worklist
trace. Its returned bit is exactly `solve first rest d`. -/
theorem root_run {n d U : ℕ} (spec : Correct P n d) (first : Equiv.Perm (Fin n))
    (rest : List (Equiv.Perm (Fin n)))
    (hU : ∀ x y : Equiv.Perm (Fin n), P.cost (permWord x) (permWord y) d ≤ U) :
    let rows := first :: rest
    let ctx := outerContext (rows.map permWord) d
    let startWord := DepthFirst.frames [wireNode ctx (d, first)]
    let W := (bitEncode (permWord first)).length
    let R := (bitEncode (rows.map permWord)).length
    let C := component P
    RunLe C.machine.m
      (C.haltTime startWord.length (payloadBound W R d) (frameBound W R d)
        (localBound W R n d rows.length U) (visitCap d))
      (initList C.machine startWord) (haltList C.machine [solve first rest d]) := by
  obtain ⟨log, h, hn⟩ := outer_run first rest d
  have hr := host_run P spec (first :: rest) first h (by
    intro a ha
    simp only [List.mem_singleton] at ha
    subst a
    exact le_rfl) hU
  exact hr.mono (haltTime_mono _ _ _ _ _ hn)

/- The actual host begins in `DepthFirst.ready`, with label `next`, false local state, and only
its pending tape populated. A root initializer can target this exact configuration. -/
theorem ready_eq_init (xs : List (List Bool)) :
    initList (component P).machine (DepthFirst.frames xs) =
      (DepthFirst.ready xs false : (component P).machine.Cfg) := by
  erw [Host.initList_eq]
  change (⟨some .next, false, update (fun _ => []) .pending (DepthFirst.frames xs)⟩ :
    (component P).machine.Cfg) = _
  unfold DepthFirst.ready
  congr 1
  change update (fun _ : DepthFirst.Stack (K J) => ([] : List Bool)) .pending
        (DepthFirst.frames xs) = DepthFirst.hostStacks (DepthFirst.frames xs) [] (fun _ => [])
  funext k
  cases k <;> simp [DepthFirst.hostStacks]

/- The singleton ready root word from canonical list rows and a unary radius. -/
def rootWord (x : List ℕ) (xs : List (List ℕ)) (d : ℕ) : List Bool :=
  DepthFirst.frames [outerContext (x :: xs) d ++ delimit (bitEncode x) ++ cnt true d]

/- A ready root built from a valid nonempty canonical input returns the pinned acceptance bit.
This lemma does not assume any particular positional representation of the input rows. -/
theorem canonical_root_run (x : List ℕ) (xs : List (List ℕ)) (d U : ℕ)
    (valid : PermutationConsensus.wellFormed (x :: xs) = true)
    (spec : Correct P x.length d)
    (hU : ∀ a b : Equiv.Perm (Fin x.length), P.cost (permWord a) (permWord b) d ≤ U) :
    let startWord := rootWord x xs d
    let W := (bitEncode x).length
    let R := (bitEncode (x :: xs)).length
    let C := component P
    RunLe C.machine.m
      (C.haltTime startWord.length (payloadBound W R d) (frameBound W R d)
        (localBound W R x.length d (x :: xs).length U) (visitCap d))
      (initList C.machine startWord)
      (haltList C.machine [PermutationConsensus.accepts (.moves .shortBlock) .closest none
        (x :: xs, d)]) := by
  obtain ⟨first, rest, hm, ha⟩ := exists_canonical_short_solver x xs d valid
  have hfirst : permWord first = x := List.cons.inj hm |>.1
  have hcount : (first :: rest).length = (x :: xs).length := by
    simpa only [List.length_map] using congrArg List.length hm
  have hanswer : solve first rest d =
      PermutationConsensus.accepts (.moves .shortBlock) .closest none (x :: xs, d) :=
    Bool.eq_iff_iff.mpr ha
  have hr := root_run P spec first rest hU
  simpa only [hm, hfirst, hcount, hanswer, wireNode, rootWord] using hr

end Cslib.Complexity.ClosestShortOuter
