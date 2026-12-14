/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortInner
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortChildOrder

/-! # Closest Short Inner Runner -/

@[expose] public section

namespace Cslib.Complexity.ClosestShortInner

open Equiv Turing Function
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open Cslib.Complexity.PermutationConsensus.ClosestSearch (permWord permWord_injective
  ShortLocalMove)
open Cslib.Complexity.PermutationConsensus.ClosestSearch.ShortLocalTrace
  (SearchNode innerClassify wireNode innerContext wireNode_length innerContext_length
    movesNear length_searchChoices_le disagreement fanout visitCap
    radiusTest RadiusRun radius_run inner_children_bound rowsFrom_eq_movesNear)

set_option autoImplicit false

variable {n : ℕ}

/- The sole semantic interface relating the two ordered enumerations. -/
def OrderedMask (m : List Bool) (ms : List (ShortLocalMove n)) : Prop :=
  ∀ x : Perm (Fin n), ClosestShortChildren.rowsFrom (permWord x) 0 m =
    ms.map (fun p => permWord (x * p.perm))

lemma outcome_eq_typed (y : Perm (Fin n)) (m : List Bool) (ms : List (ShortLocalMove n))
    (horder : OrderedMask m ms) (a : SearchNode n) :
    outcome y m a = DepthFirst.Typed.encodeOutcome (wireNode (innerContext y m)) (innerClassify ms
      y a) := by
  obtain ⟨r, x⟩ := a
  by_cases h : x = y
  · subst y
    simp [outcome, innerClassify, DepthFirst.Typed.encodeOutcome]
  have hb : (permWord x == permWord y) = false := by
    cases he : (permWord x == permWord y) with
    | false => rfl
    | true => exact (h (permWord_injective n (beq_iff_eq.mp he))).elim
  cases r with
  | zero => simp [outcome, innerClassify, h, hb, DepthFirst.Typed.encodeOutcome]
  | succ r =>
    simp only [outcome, innerClassify, h, hb, ite_false, Bool.false_eq_true,
      DepthFirst.Typed.encodeOutcome]
    change DepthFirst.Outcome.children ((rawChildren (permWord x) m r).map (innerContext y m ++
      ·)) =
      DepthFirst.Outcome.children ((ms.map fun p => (r, x * p.perm)).map (wireNode (innerContext y
        m)))
    simp [rawChildren, ClosestShortChildren.children, horder x, List.map_map,
      ClosestShortChildren.payload, wireNode, Function.comp_def, List.append_assoc]

/- Relate exact wire payloads to the concrete node classifier. Only reachable budgets matter. -/
def visit (y : Perm (Fin n)) (m : List Bool) (d : ℕ) : List Bool → DepthFirst.Outcome → Prop :=
  fun p o => ∃ a : SearchNode n, a.1 ≤ d ∧ p = wireNode (innerContext y m) a ∧ o = outcome y m a

/- Per-node payload bound for the fixed target, allowed mask and initial budget. -/
def payloadBound (y : Perm (Fin n)) (m : List Bool) (d : ℕ) : ℕ :=
  (innerContext y m).length + 2 * (bitEncode (permWord y)).length + 1 + d

/- The verified child-frame bound uses the exact fanout, not the degree. -/
def childBound (y : Perm (Fin n)) (m : List Bool) (d b : ℕ) : ℕ :=
  b * (2 * payloadBound y m d + 1)

lemma wire_visits (y : Perm (Fin n)) (m : List Bool) (d b : ℕ) (ms : List (ShortLocalMove n))
    (horder : OrderedMask m ms) (hb : ms.length ≤ b) {pending log : List (SearchNode n)} {ans :
      Bool}
    (h : DepthFirst.Typed.Visits (innerClassify ms y) pending ans log) (hgood : ∀ a ∈ pending,
      a.1 ≤ d) :
    DepthFirst.Visits (visit y m d) (payloadBound y m d) (childBound y m d b)
      (pending.map (wireNode (innerContext y m))) ans log.length := by
  apply h.to_wire_bounded_fanout (wireNode (innerContext y m)) (fun a => a.1 ≤ d)
  · intro a ha
    exact ⟨a, ha, rfl, (outcome_eq_typed y m ms horder a).symm⟩
  · intro a ha
    rw [wireNode_length _ _ y, payloadBound]
    omega
  · intro a cs ha hc
    obtain ⟨hlen, hdown⟩ := inner_children_bound hb hc
    exact ⟨hlen, fun c hmem => (hdown c hmem).le.trans ha⟩
  · exact hgood

/- Actual per-visit bound for the host relation. -/
lemma local_of_visit (y : Perm (Fin n)) (m : List Bool) (d : ℕ) (hm : m.length = n)
    {p : List Bool} {o : DepthFirst.Outcome} (h : visit y m d p o) :
    component.LocalRun (localTime (bitEncode (permWord y)).length n d) p o := by
  obtain ⟨a, ha, rfl, rfl⟩ := h
  exact local_run y m d a hm ha

/- A reusable labelled run under a fixed context, ready to compose with the host answer phase. -/
theorem run_typed_answer (y : Perm (Fin n)) (m : List Bool) (d b : ℕ) (ms : List (ShortLocalMove n))
    (hm : m.length = n) (horder : OrderedMask m ms) (hb : ms.length ≤ b)
    {pending log : List (SearchNode n)} {ans : Bool}
    (h : DepthFirst.Typed.Visits (innerClassify ms y) pending ans log) (hgood : ∀ a ∈ pending,
      a.1 ≤ d)
    (v : Bool) :
    let ps := pending.map (wireNode (innerContext y m))
    let T := localTime (bitEncode (permWord y)).length n d
    ∃ v' fr S, RunLe component.host
      (log.length * DepthFirst.visitTime (payloadBound y m d) (childBound y m d b) T + 1)
      (DepthFirst.ready ps v) ⟨some (.answer ans), v', DepthFirst.hostStacks fr [] S⟩ := by
  exact component.runLe_answer (fun hv _ _ => local_of_visit y m d hm hv)
    (wire_visits y m d b ms horder hb h hgood) v

/- The concrete fixed-context host also runs to a one-bit answer and clears all other tapes. -/
theorem run_typed_halt (y : Perm (Fin n)) (m : List Bool) (d b : ℕ) (ms : List (ShortLocalMove n))
    (hm : m.length = n) (horder : OrderedMask m ms) (hb : ms.length ≤ b)
    {pending log : List (SearchNode n)} {ans : Bool}
    (h : DepthFirst.Typed.Visits (innerClassify ms y) pending ans log) (hgood : ∀ a ∈ pending,
      a.1 ≤ d) :
    let input := DepthFirst.frames (pending.map (wireNode (innerContext y m)))
    let T := localTime (bitEncode (permWord y)).length n d
    RunLe component.machine.m (component.haltTime input.length
      (payloadBound y m d) (childBound y m d b) T log.length)
      (initList component.machine input) (haltList component.machine [ans]) := by
  exact component.runLe_halt (fun hv _ _ => local_of_visit y m d hm hv)
    (wire_visits y m d b ms horder hb h hgood)

/- The root is initialized with the exact mask output of the checked setup component. -/
def radiusRoot (x y : Perm (Fin n)) (d : ℕ) : List Bool :=
  wireNode (innerContext y (ClosestShortSetup.neighborhoodWord d x y)) (d, x)

lemma ordered_radius_mask (x y : Perm (Fin n)) (d : ℕ) :
    OrderedMask (ClosestShortSetup.neighborhoodWord d x y) (movesNear (3 * d) (disagreement x y)) :=
  fun p => rowsFrom_eq_movesNear p (3 * d) (disagreement x y)

set_option maxRecDepth 1024 in
/- On the passing branch of setup, the actual inner host decides the exact radius test. -/
theorem run_radius_halt (x y : Perm (Fin n)) (d : ℕ) (hc : (disagreement x y).card ≤ 3 * d) :
    let input := DepthFirst.frames [radiusRoot x y d]
    let m := ClosestShortSetup.neighborhoodWord d x y
    let T := localTime (bitEncode (permWord y)).length n d
    ∃ k, k ≤ visitCap d ∧ RunLe component.machine.m (component.haltTime input.length
      (payloadBound y m d) (childBound y m d (fanout d)) T k)
      (initList component.machine input) (haltList component.machine [radiusTest d x y]) := by
  let m := ClosestShortSetup.neighborhoodWord d x y
  let ms := movesNear (3 * d) (disagreement x y)
  have hM : ms.length ≤ fanout d := by
    have h := length_searchChoices_le (show d ≤ 2 * d by omega) hc
    refine h.trans ?_
    unfold fanout
    ring_nf
    omega
  have hm : m.length = n := by simp [m, ClosestShortSetup.neighborhoodWord]
  obtain ⟨k, hvisit, hk⟩ := radius_run d x y
  generalize hanswer : radiusTest d x y = answer at hvisit ⊢
  cases hvisit with
  | cutoff he => exact (Nat.not_lt_of_ge hc he).elim
  | traced _ ht =>
    refine ⟨_, hk, ?_⟩
    have hg : ∀ a ∈ ([(d, x)] : List (SearchNode n)), a.1 ≤ d := by
      intro a ha
      obtain rfl := List.mem_singleton.mp ha
      exact le_rfl
    have hr := run_typed_halt y m d (fanout d) ms hm (ordered_radius_mask x y d) hM ht hg
    simpa only [List.map_cons, List.map_nil, radiusRoot] using hr

/- A degree-two universal upper bound for a local node classification. -/
lemma localTime_le (w n d : ℕ) : localTime w n d ≤ 500 * (w + n + d + 1) ^ 2 := by
  unfold localTime ClosestShortSetup.time ClosestShortChildrenWithContext.bound
    ClosestShortChildren.bound ClosestShortChildren.positionCost ClosestShortChildren.oneCost
  nlinarith [Nat.zero_le (w * n), Nat.zero_le (w * d), Nat.zero_le (n * d), Nat.zero_le (w * w),
    Nat.zero_le (n * n), Nat.zero_le (d * d)]

end Cslib.Complexity.ClosestShortInner
