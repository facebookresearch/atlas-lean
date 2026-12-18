/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.ReversalBoundedCounterMachine

/-! # Tests for one-way reversal-bounded counter machines

Reversal counts of small sequences, and a deterministic one-counter machine for
$\{a^n b^n \mid n \ge 0\}$: it accepts `aabb` and the empty word, rejects `aab`, makes exactly one
reversal on `aabb`, and is $1$-reversal-bounded but not $0$-reversal-bounded, so its language lies
in $\mathrm{DCM}(1, 1)$. -/

open Cslib Cslib.Automata

namespace CSLibExtTest.Computability.Automata.ReversalBoundedCounterMachine

/-! ### Reversal counts -/

example : reversalCount ([] : List ℕ) = 0 := by decide
example : reversalCount [5] = 0 := by decide
example : reversalCount [3, 3, 3] = 0 := by decide
example : reversalCount [0, 1, 1, 2, 3] = 0 := by decide
example : reversalCount [3, 2, 2, 0] = 0 := by decide
example : reversalCount [0, 1, 2, 1, 0, 0] = 1 := by decide
example : reversalCount [2, 1, 1, 3] = 1 := by decide
example : reversalCount [0, 1, 1, 0, 0, 1] = 2 := by decide
example : reversalCount [0, 1, 0, 1, 0] = 3 := by decide

/-! ### A one-counter machine for `aⁿbⁿ` -/

private inductive Letter where
  | a
  | b
  deriving DecidableEq

private inductive St where
  | readA
  | readB
  | done
  deriving DecidableEq

private instance : Finite St :=
  Finite.of_injective
    (fun s : St => match s with
      | .readA => (0 : Fin 3)
      | .readB => 1
      | .done => 2)
    (by intro x y h; cases x <;> cases y <;> simp_all)

open OneWayCounterMachine

-- Read `a`s while counting up, then `b`s while counting down; accept at the end-marker when the
-- counter is zero. The boolean is the zero test of the counter (`false` when it is zero).
private def anbnTrans : St → Option Letter → Bool → Set (St × Move × (Fin 1 → SignType))
  | .readA, some .a, _ => {(.readA, .right, fun _ => 1)}
  | .readA, some .b, true => {(.readB, .right, fun _ => -1)}
  | .readB, some .b, true => {(.readB, .right, fun _ => -1)}
  | .readA, none, false => {(.done, .stay, fun _ => 0)}
  | .readB, none, false => {(.done, .stay, fun _ => 0)}
  | _, _, _ => ∅

private def anbn : OneWayCounterMachine (Fin 1) St Letter where
  trans q x z := anbnTrans q x (z 0)
  init := .readA
  accept := {.done}
  nonneg_of_zero := by
    intro q x z p d e h i hz
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change (p, d, e) ∈ anbnTrans q x (z 0) at h
    rw [hz] at h
    rcases q with _ | _ | _ <;> rcases x with _ | ⟨_ | _⟩ <;>
      simp only [anbnTrans, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false] at h
    all_goals (obtain ⟨-, -, rfl⟩ := h; decide)

private theorem anbn_isDeterministic : anbn.IsDeterministic := by
  intro q x z
  change (anbnTrans q x (z 0)).Subsingleton
  rcases q with _ | _ | _ <;> rcases x with _ | ⟨_ | _⟩ <;> cases z 0 <;>
    simp [anbnTrans, Set.subsingleton_singleton, Set.subsingleton_empty]

private theorem anbn_not_isRealTime : ¬ anbn.IsRealTime := by
  intro h
  have : Move.stay = Move.right :=
    h (q := .readA) (a := none) (z := fun _ => false) (p := .done) (e := fun _ => 0) rfl
  exact Move.noConfusion this

-- The configuration in state `q` with tape `t` left to read and counter value `n`.
private abbrev cfg (q : St) (t : List (Option Letter)) (n : ℕ) : Config (Fin 1) St Letter :=
  ⟨q, t, fun _ => n⟩

-- A configuration with no tape left has no step.
example (c : Config (Fin 1) St Letter) : ¬ anbn.Step (cfg .done [] 0) c := by
  rintro (_ | _)

/-! #### Accepting `aabb`, with exactly one reversal -/

private def aabbRun : List (Config (Fin 1) St Letter) :=
  [cfg .readA [some .a, some .a, some .b, some .b, none] 0,
    cfg .readA [some .a, some .b, some .b, none] 1,
    cfg .readA [some .b, some .b, none] 2,
    cfg .readB [some .b, none] 1,
    cfg .readB [none] 0,
    cfg .done [none] 0]

private theorem aabbRun_isAcceptingComputation :
    anbn.IsAcceptingComputation [.a, .a, .b, .b] aabbRun := by
  refine ⟨rfl, ?_, cfg .done [none] 0, rfl, rfl, rfl⟩
  simp only [aabbRun, List.isChain_cons_cons, List.isChain_singleton, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Step.right (e := fun _ => 1) (by simp [anbn, anbnTrans]) (by simp)
  · exact Step.right (e := fun _ => 1) (by simp [anbn, anbnTrans]) (by simp)
  · exact Step.right (e := fun _ => -1) (by simp [anbn, anbnTrans]) (by simp)
  · exact Step.right (e := fun _ => -1) (by simp [anbn, anbnTrans]) (by simp)
  · exact Step.stay (e := fun _ => 0) (by simp [anbn, anbnTrans]) (by simp)

example : Acceptor.Accepts anbn [.a, .a, .b, .b] :=
  accepts_iff_exists_isAcceptingComputation.2 ⟨_, aabbRun_isAcceptingComputation⟩

-- The counter goes `0, 1, 2, 1, 0, 0`: one reversal.
example : reversalCount (aabbRun.map fun c => c.counters 0) = 1 := by decide

private theorem anbn_not_isReversalBounded_zero : ¬ anbn.IsReversalBounded 0 := by
  intro h
  have := h _ _ aabbRun_isAcceptingComputation 0
  revert this
  decide

/-! #### Accepting the empty word, with no reversal -/

private theorem emptyRun_isAcceptingComputation :
    anbn.IsAcceptingComputation [] [cfg .readA [none] 0, cfg .done [none] 0] := by
  refine ⟨rfl, ?_, cfg .done [none] 0, rfl, rfl, rfl⟩
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact Step.stay (e := fun _ => 0) (by simp [anbn, anbnTrans]) (by simp)

example : reversalCount ([cfg .readA [none] 0, cfg .done [none] 0].map fun c => c.counters 0) = 0 :=
  by decide

/-! #### Rejecting `aab` -/

-- The configurations reachable from the initial configuration on `aab`.
private def ReachAAB (c : Config (Fin 1) St Letter) : Prop :=
  c = cfg .readA [some .a, some .a, some .b, none] 0 ∨ c = cfg .readA [some .a, some .b, none] 1 ∨
    c = cfg .readA [some .b, none] 2 ∨ c = cfg .readB [none] 1

private theorem reachAAB_step {c c' : Config (Fin 1) St Letter} (hc : ReachAAB c)
    (h : anbn.Step c c') : ReachAAB c' := by
  rcases hc with rfl | rfl | rfl | rfl
  · cases h with
    | stay h => simp [anbn, anbnTrans] at h
    | @right _ p _ _ _ c' e h hc =>
      simp [anbn, anbnTrans] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain rfl : c' = fun _ => 1 := funext fun i => by have := hc i; simp at this; omega
      exact Or.inr (Or.inl rfl)
  · cases h with
    | stay h => simp [anbn, anbnTrans] at h
    | @right _ p _ _ _ c' e h hc =>
      simp [anbn, anbnTrans] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain rfl : c' = fun _ => 2 := funext fun i => by have := hc i; simp at this; omega
      exact Or.inr (Or.inr (Or.inl rfl))
  · cases h with
    | stay h => simp [anbn, anbnTrans] at h
    | @right _ p _ _ _ c' e h hc =>
      simp [anbn, anbnTrans] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain rfl : c' = fun _ => 1 := funext fun i => by have := hc i; simp at this; omega
      exact Or.inr (Or.inr (Or.inr rfl))
  · cases h with
    | stay h => simp [anbn, anbnTrans] at h
    | right h => simp [anbn, anbnTrans] at h

private theorem not_accepts_aab : ¬ Acceptor.Accepts anbn [.a, .a, .b] := by
  rintro ⟨c, hreach, hacc, -⟩
  have hc : ReachAAB c := by
    clear hacc
    induction hreach with
    | refl => exact Or.inl rfl
    | tail _ hstep ih => exact reachAAB_step ih hstep
  rcases hc with rfl | rfl | rfl | rfl <;> simp [anbn] at hacc

/-! #### At most one reversal, and the class `DCM(1, 1)` -/

-- The counter value of a configuration.
private abbrev ctr (c : Config (Fin 1) St Letter) : ℕ := c.counters 0

-- A step into `readA` comes from `readA` and does not decrease the counter; a step into another
-- state does not increase it; and a step from another state does not enter `readA`.
private theorem step_facts {c c' : Config (Fin 1) St Letter} (h : anbn.Step c c') :
    (c'.state = .readA → c.state = .readA ∧ ctr c ≤ ctr c') ∧
      (c'.state ≠ .readA → ctr c' ≤ ctr c) ∧ (c.state ≠ .readA → c'.state ≠ .readA) := by
  have key : ∀ {q p : St} {a : Option Letter} {d : Move} {e : Fin 1 → SignType} {n n' : ℕ},
      (p, d, e) ∈ anbnTrans q a (decide (n ≠ 0)) → (n' : ℤ) = n + e 0 →
      (p = .readA → q = .readA ∧ n ≤ n') ∧ (p ≠ .readA → n' ≤ n) ∧
        (q ≠ .readA → p ≠ .readA) := by
    intro q p a d e n n' h hn
    rcases q with _ | _ | _ <;> rcases a with _ | ⟨_ | _⟩ <;> by_cases hz : n = 0 <;>
      simp [anbnTrans, hz] at h <;> obtain ⟨rfl, -, rfl⟩ := h <;> simp at hn ⊢ <;> omega
  cases h with
  | stay h hc => exact key h (hc 0)
  | right h hc => exact key h (hc 0)

-- Once the machine has left `readA`, its counter never increases.
private theorem isChain_ge_of_not_readA : ∀ {cs : List (Config (Fin 1) St Letter)},
    cs.IsChain anbn.Step → (∀ c ∈ cs.head?, c.state ≠ .readA) → (cs.map ctr).IsChain (· ≥ ·)
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.isChain_singleton _
  | c :: c' :: cs, hchain, hhead => by
    rw [List.isChain_cons_cons] at hchain
    have hc : c.state ≠ .readA := hhead c rfl
    obtain ⟨-, hdec, hkeep⟩ := step_facts hchain.1
    have ih := isChain_ge_of_not_readA hchain.2 (by simpa using hkeep hc)
    rw [List.map_cons] at ih
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    exact ⟨hdec (hkeep hc), ih⟩

-- Along any computation the counter first never decreases and then never increases.
private theorem unimodal : ∀ {cs : List (Config (Fin 1) St Letter)}, cs ≠ [] →
    cs.IsChain anbn.Step → ∃ u b w, cs.map ctr = u ++ b :: w ∧ (u ++ [b]).IsChain (· ≤ ·) ∧
      (b :: w).IsChain (· ≥ ·)
  | [], h, _ => (h rfl).elim
  | [c], _, _ => ⟨[], ctr c, [], rfl, List.isChain_singleton _, List.isChain_singleton _⟩
  | c :: c' :: cs, _, hchain => by
    rw [List.isChain_cons_cons] at hchain
    by_cases hc' : c'.state = .readA
    · obtain ⟨u, b, w, heq, hu, hw⟩ := unimodal (List.cons_ne_nil _ _) hchain.2
      refine ⟨ctr c :: u, b, w, by simp [heq], ?_, hw⟩
      have hhead : (u ++ [b]).head? = some (ctr c') := by
        have : ((c' :: cs).map ctr).head? = some (ctr c') := rfl
        rw [heq] at this
        cases u <;> simpa using this
      rw [List.cons_append, List.isChain_cons]
      refine ⟨fun y hy => ?_, hu⟩
      rw [hhead, Option.mem_some_iff] at hy
      subst hy
      exact ((step_facts hchain.1).1 hc').2
    · have hge := isChain_ge_of_not_readA hchain.2 (by simpa using hc')
      refine ⟨[], ctr c, (c' :: cs).map ctr, rfl, List.isChain_singleton _, ?_⟩
      rw [List.map_cons] at hge ⊢
      exact List.isChain_cons_cons.2 ⟨(step_facts hchain.1).2.1 hc', hge⟩

private theorem anbn_isReversalBounded_one : anbn.IsReversalBounded 1 := by
  intro w cs hcs i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  obtain ⟨hhead, hchain, -⟩ := hcs
  have hne : cs ≠ [] := by rintro rfl; simp at hhead
  obtain ⟨u, b, w, heq, hu, hw⟩ := unimodal hne hchain
  change reversalCount (cs.map ctr) ≤ 1
  rw [heq]
  exact reversalCount_le_one_of_isChain hu hw

example : Acceptor.language anbn ∈ DCM Letter 1 1 :=
  ⟨St, inferInstance, anbn, anbn_isDeterministic, anbn_isReversalBounded_one, rfl⟩

example : Acceptor.language anbn ∈ NCM Letter 1 1 :=
  ⟨St, inferInstance, anbn, anbn_isReversalBounded_one, rfl⟩

example : Acceptor.language anbn ∈ DCMUnion Letter :=
  Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2
    ⟨1, St, inferInstance, anbn, anbn_isDeterministic, anbn_isReversalBounded_one, rfl⟩⟩

example : Acceptor.language anbn ∈ NCMUnion Letter :=
  Set.mem_iUnion.2 ⟨1, Set.mem_iUnion.2
    ⟨1, St, inferInstance, anbn, anbn_isReversalBounded_one, rfl⟩⟩

example : Acceptor.language anbn ∈ NCA Letter :=
  ⟨St, inferInstance, anbn, rfl⟩

end CSLibExtTest.Computability.Automata.ReversalBoundedCounterMachine
