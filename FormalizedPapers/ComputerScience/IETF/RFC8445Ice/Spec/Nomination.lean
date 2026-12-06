/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC8445Ice.Spec.Check

/-!
# RFC 8445 §7.3.1.5 and §8.1.1: nomination and the selected pair

Nomination applies to valid pairs, not to checklist pairs. A successful check constructs a valid
pair whose local candidate is the mapped address of the response and whose remote candidate is
the destination of the request (§7.2.5.3.2, `validPairOf`); it can differ from the pair that was
checked and need not be on any checklist. An agent's state for a data stream is therefore its
role, the stream's components, its checklist, recording for each pair whether it is Succeeded
and, if so, its valid pair, and the valid list (§6.1.2.1 "valid list"), whose entries carry the
nominated flag and their candidates' priorities.

- A success makes the checked pair Succeeded with the valid pair it constructed, and also the
  constructed valid pair if it is a checklist pair (§7.2.5.3.3). The valid pair is nominated
  exactly when the check itself was nominating, as `clientResponse` reports it (§7.2.5.3.4): a
  check carrying USE-CANDIDATE from the controlling agent, or the controlled agent's triggered
  check of a request carrying USE-CANDIDATE.
- At the controlled agent, an accepted request names the pair §7.3.1.4 constructs, which is
  looked up in the checklist and inserted if it is not there. If the request carries
  USE-CANDIDATE and that pair is Succeeded, its valid pair is nominated; otherwise the pair's
  triggered check carries the nomination, and the valid pair its success constructs is
  nominated (§7.3.1.5).
- Pair priorities are computed from the candidates' priorities and the current role (§6.1.2.3),
  so a role switch (§7.3.1.1, §7.2.5.1) recomputes them.
- The selected pair is the nominated valid pair; if several are nominated, "the agents MUST
  produce the selected pairs and use the pairs with the highest priority" (§8.1.1). Before any
  nomination, "data can always be sent on any valid pair".
- The controlling agent, "once [it] has successfully nominated a candidate pair ... MUST NOT
  nominate another pair for same component" (§8.1.1).

A candidate pair is identified by its component, its local candidate (transport address and
base: §5.1.3 lets two candidates share a transport address when their bases differ) and its
remote candidate (transport address and identifier, `learnRemote`); checklist pairs and valid
pairs carry that identity. A checklist pair records a valid pair only once it is Succeeded, and
in its own component, so no checklist pair can name a valid pair while it is not Succeeded, or
one of another component. Selection and the single-nomination rule are per component, and
selection waits until every component of the data stream, whether or not the checklist has
pairs for it, has a nominated pair (§8.1.2). The checklist order (§6.1.2.3) plays no role in
nomination; pairs §7.3.1.4 inserts are appended.
-/

namespace Ice

open Stun

/-- A candidate pair's candidates: the local candidate's transport address and base, and the
remote candidate's transport address and identifier (`SentCheck.dstId`, `learnRemote`). -/
abbrev PairAddrs := TransportAddress × TransportAddress × TransportAddress × Nat

/-- A candidate pair's identity: its component and its candidates. -/
abbrev PairKey := Nat × PairAddrs

/-- An entry of the valid list. -/
structure ValidPair where
  /-- The component (that of the checked pair) and the candidates. -/
  key : PairKey
  /-- The priority of the local candidate (§7.2.5.3.2: for a peer-reflexive one, the PRIORITY of
  the request). -/
  localPrio : Nat
  /-- The priority of the remote candidate. -/
  remotePrio : Nat
  /-- The nominated flag (§7.2.5.3.4, §7.3.1.5). -/
  nominated : Bool
deriving DecidableEq, Repr

/-- §6.1.2.3: the pair priority of a valid pair for an agent in `role` (G is the controlling
agent's candidate). It is computed from the candidates' priorities and the current role, so a
role switch recomputes it, as §7.3.1.1 and §7.2.5.1 require ("A change in roles will require an
agent to recompute pair priorities"). -/
def ValidPair.priority (role : Role) (v : ValidPair) : Nat :=
  pairPriorityAs role v.localPrio v.remotePrio

/-- A checklist pair: its identity and, once it is Succeeded (§7.2.5.3.3), its valid pair. -/
structure CPair where
  /-- The component and the candidates of the pair. -/
  key : PairKey
  /-- `some a` once the pair is Succeeded, `a` being the candidates of its valid pair in the pair's
  component: the valid pair its check constructed (§7.2.5.3.2), or, for a pair that became
  Succeeded as the valid pair another pair's check constructed, its own candidates. `none`
  before. -/
  valid : Option PairAddrs
deriving DecidableEq, Repr

/-- The component of a valid pair. -/
def ValidPair.component (v : ValidPair) : Nat := v.key.1

/-- The valid pair of a Succeeded checklist pair, in the pair's component; `none` while the pair
is not Succeeded. -/
def CPair.validKey (c : CPair) : Option PairKey := c.valid.map (c.key.1, ·)

/-- An agent's view of one data stream: its role, the components of the stream, its checklist and
its valid list. -/
structure CState where
  /-- The agent's current role (§6.1.1), which orders the valid pairs (§6.1.2.3). -/
  role : Role
  /-- The components of the data stream (§8.1.2 completes the checklist once each has a
  nominated pair), whether or not the checklist has pairs for them. -/
  components : List Nat
  /-- The checklist. -/
  checklist : List CPair
  /-- The valid list. -/
  validList : List ValidPair
deriving DecidableEq, Repr

/-- The state before any check, for an agent in `role` and a data stream with components `comps`
and a checklist of the pairs `pairs`. -/
def CState.init (role : Role) (comps : List Nat) (pairs : List PairKey) : CState :=
  ⟨role, comps, pairs.map (⟨·, none⟩), []⟩

/-- §7.3.1.4: "This pair is then looked up in the checklist." -/
def CState.find (st : CState) (k : PairKey) : Option CPair :=
  st.checklist.find? fun c => decide (c.key = k)

/-- §7.2.5.3.3 after a check of pair `k` succeeded and constructed the valid pair with candidates
`addrs`: "The ICE agent sets the states of both the candidate pair that generated the check and
the constructed valid pair (which may be different) to Succeeded." The checked pair records the
valid pair. The constructed valid pair, if it is a checklist pair, becomes Succeeded too: it
keeps the valid pair it has if it was Succeeded already and otherwise records itself. -/
def CState.succeed (st : CState) (k : PairKey) (addrs : PairAddrs) : List CPair :=
  st.checklist.map fun c =>
    if c.key = k then { c with valid := some addrs }
    else if c.key = (k.1, addrs) then { c with valid := some (c.valid.getD addrs) }
    else c

/-- What happens at the agent. -/
inductive Event where
  /-- A check of the checklist pair `pair` succeeded and constructed the valid pair with
  candidates `valid` (§7.2.5.3.2), in the checked pair's component, whose local and remote
  candidates have priorities `localPrio` and `remotePrio`. `nominated` is the flag
  `clientResponse` reports for the check (§7.2.5.3.4): for a controlling agent, whether the check
  carried USE-CANDIDATE; for a controlled agent, whether it was the triggered check of an accepted
  request with USE-CANDIDATE (`SentCheck.triggeredByNomination`). -/
  | success (pair : PairKey) (valid : PairAddrs) (localPrio remotePrio : Nat) (nominated : Bool)
  /-- The agent accepted a request without USE-CANDIDATE whose §7.3.1.4 pair is `pair`. -/
  | request (pair : PairKey)
  /-- The agent accepted a request with USE-CANDIDATE whose §7.3.1.4 pair is `pair`. §7.3.1.5
  applies to the controlled agent, and `serverCheck` reports a nomination only for one; at a
  controlling agent the request only inserts its pair. -/
  | nominate (pair : PairKey)
  /-- The agent's role became `role`: §7.3.1.1 repair, or §7.2.5.1 after a 487 response. -/
  | roleSwitch (role : Role)
deriving DecidableEq, Repr

/-- Add the valid pair `v` (§7.2.5.3.2: "add the valid pair to the valid list" unless it is
already there; the identity includes the component). A valid pair already on the list keeps its
entry, whose candidates have the same priorities, and is nominated if `v` is. -/
def addValid (v : ValidPair) : List ValidPair → List ValidPair
  | [] => [v]
  | w :: ws =>
    if w.key = v.key then { w with nominated := w.nominated || v.nominated } :: ws
    else w :: addValid v ws

/-- Set the nominated flag of the valid pair `key`. -/
def nominateKey (key : PairKey) (vs : List ValidPair) : List ValidPair :=
  vs.map fun v => if v.key = key then { v with nominated := true } else v

/-- One event at the agent.
- A success makes the checked pair, and the constructed valid pair if it is on the checklist,
  Succeeded (`CState.succeed`), and adds the valid pair to the valid list, nominated exactly when
  the check's own provenance says so (§7.2.5.3.2-7.2.5.3.4). A success of a pair not on the
  checklist changes nothing: checks are sent for checklist pairs.
- A request inserts its pair if the pair is not on the checklist, to be checked by a triggered
  check (§7.3.1.4); the other effects of §7.3.1.4 concern pair states this model does not keep.
- A nomination at a controlled agent on a Succeeded pair sets the nominated flag of its valid
  pair (§7.3.1.5, first case). Otherwise it inserts the pair if it is not on the checklist
  (§7.3.1.4); at a controlled agent the pair's triggered check carries the nomination
  (`SentCheck.triggeredByNomination`), and the success of that check nominates its valid pair
  (§7.3.1.5, second case).
- A role switch changes the role, and with it the priority order of the valid pairs. -/
def specStep (st : CState) : Event → CState
  | .success k addrs lp rp nom =>
    match st.find k with
    | none => st
    | some _ =>
      { st with checklist := st.succeed k addrs,
                validList := addValid ⟨(k.1, addrs), lp, rp, nom⟩ st.validList }
  | .request k =>
    match st.find k with
    | none => { st with checklist := st.checklist ++ [⟨k, none⟩] }
    | some _ => st
  | .nominate k =>
    match st.find k with
    | none => { st with checklist := st.checklist ++ [⟨k, none⟩] }
    | some c =>
      match st.role, c.valid with
      | .controlled, some a => { st with validList := nominateKey (k.1, a) st.validList }
      | _, _ => st
  | .roleSwitch r => { st with role := r }

/-- The agent's state after a sequence of events. -/
def specRun (st : CState) (es : List Event) : CState := es.foldl specStep st

/-- The highest-priority nominated valid pair for an agent in `role`; the earlier one on a
tie. -/
def bestNominated (role : Role) : List ValidPair → Option ValidPair
  | [] => none
  | v :: vs =>
    if v.nominated then
      match bestNominated role vs with
      | some b => if v.priority role < b.priority role then some b else some v
      | none => some v
    else bestNominated role vs

/-- Whether every component of the data stream, of which there is at least one, has a nominated
valid pair. §8.1.2: "Once candidate pairs for each component of a data stream have been
nominated, ... the ICE agent sets the state of the checklist to Completed", and §8.1.1: then
"that pair becomes the selected pair". -/
def allNominated (st : CState) : Bool :=
  !st.components.isEmpty &&
    st.components.all fun comp => st.validList.any fun v => v.nominated && v.component == comp

/-- §8.1.1 and §8.1.2: the selected pair of component `comp` of the data stream, the nominated
valid pair of that component with the highest priority under the agent's current role, once
every component of the data stream has a nominated pair; `none` before then, and for a number
that is no component of the stream. -/
def specSelected (st : CState) (comp : Nat) : Option PairKey :=
  if allNominated st && st.components.contains comp then
    (bestNominated st.role (st.validList.filter (·.component = comp))).map (·.key)
  else none

/-- The valid pair of every Succeeded checklist pair is on the valid list. That a pair records a
valid pair only when Succeeded, and only in its own component, is part of `CPair` and
`CPair.validKey`; this invariant adds the valid list. `CState.init` has it (`consistent_init`) and
every event keeps it (`consistent_specStep`). -/
def CState.Consistent (st : CState) : Prop :=
  ∀ c ∈ st.checklist, ∀ k, c.validKey = some k → ∃ v ∈ st.validList, v.key = k

/-! ## Theorems -/

theorem bestNominated_none (role : Role) : ∀ (l : List ValidPair), bestNominated role l = none →
    ∀ w ∈ l, w.nominated = false
  | [], _, w, hw => by cases hw
  | x :: xs, hl, w, hw => by
    unfold bestNominated at hl
    by_cases hx : x.nominated = true
    · rw [ite_eq_left hx] at hl
      cases hb : bestNominated role xs with
      | none => rw [hb] at hl; cases hl
      | some b => rw [hb] at hl; dsimp only at hl; split at hl <;> cases hl
    · rw [ite_eq_right hx] at hl
      rcases List.mem_cons.mp hw with rfl | hw
      · simpa using hx
      · exact bestNominated_none role xs hl w hw

/-- The best nominated pair is a nominated member, and no nominated member has a higher
priority under the role. -/
theorem bestNominated_spec (role : Role) (l : List ValidPair) (b : ValidPair)
    (h : bestNominated role l = some b) :
    b ∈ l ∧ b.nominated = true ∧
      ∀ v ∈ l, v.nominated = true → v.priority role ≤ b.priority role := by
  induction l generalizing b with
  | nil => cases h
  | cons v vs ih =>
    unfold bestNominated at h
    by_cases hv : v.nominated = true
    · rw [ite_eq_left hv] at h
      cases hr : bestNominated role vs with
      | none =>
        rw [hr] at h
        cases h
        refine ⟨List.mem_cons_self .., hv, ?_⟩
        intro w hw hn
        rcases List.mem_cons.mp hw with rfl | hw
        · exact Nat.le_refl _
        · have := bestNominated_none role vs hr w hw
          rw [hn] at this; cases this
      | some b' =>
        rw [hr] at h
        dsimp only at h
        obtain ⟨hb'm, hb'n, hb'max⟩ := ih b' hr
        by_cases hlt : v.priority role < b'.priority role
        · rw [ite_eq_left hlt] at h
          cases h
          refine ⟨List.mem_cons_of_mem _ hb'm, hb'n, ?_⟩
          intro w hw hn
          rcases List.mem_cons.mp hw with rfl | hw
          · exact Nat.le_of_lt hlt
          · exact hb'max w hw hn
        · rw [ite_eq_right hlt] at h
          cases h
          refine ⟨List.mem_cons_self .., hv, ?_⟩
          intro w hw hn
          rcases List.mem_cons.mp hw with rfl | hw
          · exact Nat.le_refl _
          · exact Nat.le_trans (hb'max w hw hn) (Nat.le_of_not_lt hlt)
    · rw [ite_eq_right hv] at h
      obtain ⟨hm, hn, hmax⟩ := ih b h
      refine ⟨List.mem_cons_of_mem _ hm, hn, ?_⟩
      intro w hw hwn
      rcases List.mem_cons.mp hw with rfl | hw
      · exact absurd hwn hv
      · exact hmax w hw hwn

/-- The best nominated valid pair of a component is a nominated valid pair of that component,
and no nominated valid pair of the component has a higher priority under the role. -/
theorem specSelected_spec_aux (role : Role) (vl : List ValidPair) (comp : Nat) (k : PairKey)
    (h : (bestNominated role (vl.filter (·.component = comp))).map (·.key) = some k) :
    ∃ b ∈ vl, b.key = k ∧ b.component = comp ∧ b.nominated = true ∧
      ∀ v ∈ vl, v.component = comp → v.nominated = true → v.priority role ≤ b.priority role := by
  cases hb : bestNominated role (vl.filter (·.component = comp)) with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    cases h
    obtain ⟨hm, hn, hmax⟩ := bestNominated_spec role _ b hb
    obtain ⟨hm, hc⟩ := List.mem_filter.mp hm
    refine ⟨b, hm, rfl, by simpa using hc, hn, ?_⟩
    intro v hv hvc hvn
    exact hmax v (List.mem_filter.mpr ⟨hv, by simpa using hvc⟩) hvn

/-- §8.1.1 and §8.1.2: a selected pair exists only for a component of the data stream and only
once every component has a nominated pair; it is a nominated valid pair of its component, and no
nominated valid pair of that component has a higher priority under the agent's current role. -/
theorem specSelected_spec (st : CState) (comp : Nat) (k : PairKey) (h : specSelected st comp = some k) :
    allNominated st = true ∧ comp ∈ st.components ∧
    ∃ b ∈ st.validList, b.key = k ∧ b.component = comp ∧ b.nominated = true ∧
      ∀ v ∈ st.validList, v.component = comp → v.nominated = true →
        v.priority st.role ≤ b.priority st.role := by
  unfold specSelected at h
  by_cases ha : (allNominated st && st.components.contains comp) = true
  · rw [ite_eq_left ha] at h
    simp only [Bool.and_eq_true, List.contains_iff_mem] at ha
    exact ⟨ha.1, ha.2, specSelected_spec_aux st.role st.validList comp k h⟩
  · rw [ite_eq_right ha] at h; cases h

/-- No pair is selected while some component of the data stream lacks a nominated pair. -/
theorem specSelected_incomplete (st : CState) (comp : Nat) (h : allNominated st = false) :
    specSelected st comp = none := by
  simp [specSelected, h]

theorem keys_addValid (v : ValidPair) (vs : List ValidPair) :
    ∀ k ∈ (addValid v vs).map (·.key), k = v.key ∨ k ∈ vs.map (·.key) := by
  induction vs with
  | nil => intro k hk; simp [addValid] at hk; exact Or.inl hk
  | cons w ws ih =>
    intro k hk
    simp only [addValid] at hk
    split at hk
    · simp only [List.map_cons, List.mem_cons] at hk ⊢
      rcases hk with rfl | hk
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hk)
    · simp only [List.map_cons, List.mem_cons] at hk ⊢
      rcases hk with rfl | hk
      · exact Or.inr (Or.inl rfl)
      · rcases ih k hk with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem addValid_has_key (v : ValidPair) (vs : List ValidPair) :
    ∃ w ∈ addValid v vs, w.key = v.key := by
  induction vs with
  | nil => exact ⟨_, List.mem_singleton_self _, rfl⟩
  | cons w ws ih =>
    simp only [addValid]
    split
    · rename_i h; exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, h⟩ := ih; exact ⟨u, List.mem_cons_of_mem _ hu, h⟩

theorem addValid_keeps_key (v : ValidPair) (vs : List ValidPair)
    (k : PairKey) (h : ∃ w ∈ vs, w.key = k) : ∃ w ∈ addValid v vs, w.key = k := by
  induction vs with
  | nil => obtain ⟨w, hw, _⟩ := h; cases hw
  | cons w ws ih =>
    obtain ⟨u, hu, hk⟩ := h
    simp only [addValid]
    rcases List.mem_cons.mp hu with rfl | hu
    · split
      · exact ⟨_, List.mem_cons_self .., hk⟩
      · exact ⟨u, List.mem_cons_self .., hk⟩
    · split
      · exact ⟨u, List.mem_cons_of_mem _ hu, hk⟩
      · obtain ⟨x, hx, hxk⟩ := ih ⟨u, hu, hk⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩

theorem addValid_marks (v : ValidPair) (vs : List ValidPair) (hv : v.nominated = true) :
    ∃ w ∈ addValid v vs, w.key = v.key ∧ w.nominated = true := by
  induction vs with
  | nil => exact ⟨_, List.mem_singleton_self _, rfl, hv⟩
  | cons w ws ih =>
    simp only [addValid]
    split
    · rename_i h
      exact ⟨_, List.mem_cons_self .., h, by simp [hv]⟩
    · obtain ⟨u, hu, h1, h2⟩ := ih
      exact ⟨u, List.mem_cons_of_mem _ hu, h1, h2⟩

/-- Adding a valid pair sets no nominated flag unless the added pair carries it: every nominated
entry afterwards was nominated before, or is the added pair, nominated. -/
theorem nominated_addValid (v : ValidPair) (vs : List ValidPair) :
    ∀ w ∈ addValid v vs, w.nominated = true →
      (∃ u ∈ vs, u.key = w.key ∧ u.nominated = true) ∨ (v.nominated = true ∧ w.key = v.key) := by
  induction vs with
  | nil =>
    intro w hw hn
    rw [List.mem_singleton.mp hw] at hn ⊢
    exact Or.inr ⟨hn, rfl⟩
  | cons u us ih =>
    intro w hw hn
    simp only [addValid] at hw
    split at hw
    · rename_i hk
      rcases List.mem_cons.mp hw with rfl | hw
      · simp only [Bool.or_eq_true] at hn
        rcases hn with hn | hn
        · exact Or.inl ⟨u, List.mem_cons_self .., rfl, hn⟩
        · exact Or.inr ⟨hn, hk⟩
      · exact Or.inl ⟨w, List.mem_cons_of_mem _ hw, rfl, hn⟩
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inl ⟨w, List.mem_cons_self .., rfl, hn⟩
      · rcases ih w hw hn with ⟨x, hx, hxk, hxn⟩ | h
        · exact Or.inl ⟨x, List.mem_cons_of_mem _ hx, hxk, hxn⟩
        · exact Or.inr h

theorem keys_nominateKey (key : PairKey) (vs : List ValidPair) :
    (nominateKey key vs).map (·.key) = vs.map (·.key) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [nominateKey, List.map_map, List.map_cons] at ih ⊢
    rw [ih]
    split <;> rfl

theorem nominateKey_keeps_key (key : PairKey) (vs : List ValidPair) (k : PairKey)
    (h : ∃ v ∈ vs, v.key = k) : ∃ v ∈ nominateKey key vs, v.key = k := by
  obtain ⟨v, hv, hk⟩ := h
  have : k ∈ (nominateKey key vs).map (·.key) := by
    rw [keys_nominateKey]; exact List.mem_map.mpr ⟨v, hv, hk⟩
  obtain ⟨u, hu, huk⟩ := List.mem_map.mp this
  exact ⟨u, hu, huk⟩

theorem CState.find_key {st : CState} {k : PairKey} {c : CPair} (h : st.find k = some c) :
    c ∈ st.checklist ∧ c.key = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- After a success, a checklist pair's valid pair is the constructed one or one an old pair
had. -/
theorem CState.validKey_succeed {st : CState} {k : PairKey} {addrs : PairAddrs} {d : CPair}
    (h : d ∈ st.succeed k addrs) (k' : PairKey) (hk : d.validKey = some k') :
    k' = (k.1, addrs) ∨ ∃ c ∈ st.checklist, c.validKey = some k' := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
  by_cases h1 : c.key = k
  · rw [ite_eq_left h1] at hk
    simp only [CPair.validKey, Option.map_some, Option.some.injEq] at hk
    exact Or.inl (by rw [← hk, h1])
  · rw [ite_eq_right h1] at hk
    by_cases h2 : c.key = (k.1, addrs)
    · rw [ite_eq_left h2] at hk
      cases hv : c.valid with
      | none =>
        simp only [CPair.validKey, hv, Option.getD_none, Option.map_some,
          Option.some.injEq] at hk
        exact Or.inl (by rw [← hk, h2])
      | some a =>
        simp only [CPair.validKey, hv, Option.getD_some, Option.map_some] at hk
        exact Or.inr ⟨c, hc, by simp [CPair.validKey, hv, hk]⟩
    · rw [ite_eq_right h2] at hk
      exact Or.inr ⟨c, hc, hk⟩

/-- §7.2.5.3.3: after a success, the checked pair and a checklist pair equal to the constructed
valid pair are Succeeded. -/
theorem CState.succeed_valid (st : CState) (k : PairKey) (addrs : PairAddrs) :
    ∀ d ∈ st.succeed k addrs, (d.key = k ∨ d.key = (k.1, addrs)) → d.valid.isSome := by
  intro d hd hk
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hd
  by_cases h1 : c.key = k
  · rw [ite_eq_left h1]; rfl
  · rw [ite_eq_right h1] at hk ⊢
    by_cases h2 : c.key = (k.1, addrs)
    · rw [ite_eq_left h2]; rfl
    · rw [ite_eq_right h2] at hk ⊢
      rcases hk with hk | hk
      · exact absurd hk h1
      · exact absurd hk h2

/-- After appending a pair whose key was not on the checklist, the lookup finds it. -/
theorem CState.find_append {st : CState} {d : CPair} (h : st.find d.key = none) :
    ({ st with checklist := st.checklist ++ [d] } : CState).find d.key = some d := by
  unfold CState.find at *
  rw [List.find?_append, h]
  simp

/-- The initial state is consistent. -/
theorem consistent_init (role : Role) (comps : List Nat) (pairs : List PairKey) :
    (CState.init role comps pairs).Consistent := by
  intro c hc k hk
  simp only [CState.init, List.mem_map] at hc
  obtain ⟨_, _, rfl⟩ := hc
  cases hk

/-- Every event keeps the state consistent. -/
theorem consistent_specStep (st : CState) (e : Event) (h : st.Consistent) :
    (specStep st e).Consistent := by
  cases e with
  | success k addrs lp rp nom =>
    simp only [specStep]
    split
    · exact h
    · intro d hd k' hk'
      rcases CState.validKey_succeed hd k' hk' with rfl | ⟨c, hc, hck⟩
      · exact addValid_has_key _ _
      · exact addValid_keeps_key _ _ k' (h c hc k' hck)
  | request k =>
    simp only [specStep]
    split
    · intro d hd k' hk'
      rcases List.mem_append.mp hd with hd | hd
      · exact h d hd k' hk'
      · rw [List.mem_singleton.mp hd] at hk'; cases hk'
    · exact h
  | nominate k =>
    simp only [specStep]
    split
    · intro d hd k' hk'
      rcases List.mem_append.mp hd with hd | hd
      · exact h d hd k' hk'
      · rw [List.mem_singleton.mp hd] at hk'; cases hk'
    · split
      · intro d hd k' hk'
        exact nominateKey_keeps_key _ _ k' (h d hd k' hk')
      · exact h
  | roleSwitch r => exact h

/-- Every run keeps the state consistent. -/
theorem consistent_specRun (st : CState) (es : List Event) (h : st.Consistent) :
    (specRun st es).Consistent := by
  induction es generalizing st with
  | nil => exact h
  | cons e es ih => exact ih _ (consistent_specStep st e h)

/-- §7.2.5.3.3 for a success event: the checked pair and a checklist pair equal to the
constructed valid pair are Succeeded afterwards. -/
theorem succeeded_specStep (st : CState) (k : PairKey) (addrs : PairAddrs) (lp rp : Nat)
    (nom : Bool) (c : CPair) (hc : st.find k = some c) :
    ∀ d ∈ (specStep st (.success k addrs lp rp nom)).checklist,
      (d.key = k ∨ d.key = (k.1, addrs)) → d.valid.isSome := by
  simp only [specStep, hc]
  exact CState.succeed_valid st k addrs

/-- A success sets no nominated flag unless the check's own provenance says so (§7.2.5.3.4):
every nominated valid pair afterwards was nominated before, or the check was nominating and the
pair is the one it constructed. In particular a check that was not itself nominating nominates
nothing, also while a nomination-triggered check of the same pair is pending. -/
theorem nominated_success (st : CState) (k : PairKey) (addrs : PairAddrs) (lp rp : Nat)
    (nom : Bool) :
    ∀ v ∈ (specStep st (.success k addrs lp rp nom)).validList, v.nominated = true →
      (∃ w ∈ st.validList, w.key = v.key ∧ w.nominated = true) ∨
        (nom = true ∧ v.key = (k.1, addrs)) := by
  intro v hv hn
  simp only [specStep] at hv
  split at hv
  · exact Or.inl ⟨v, hv, rfl, hn⟩
  · exact nominated_addValid _ _ v hv hn

/-- One event adds at most the valid pair a success event constructs: the checked pair's
component with the constructed candidates. Requests, nominations and role switches add none. -/
theorem keys_specStep (st : CState) (e : Event) :
    ∀ k ∈ (specStep st e).validList.map (·.key),
      k ∈ st.validList.map (·.key) ∨
        ∃ pair a lp rp n, e = .success pair a lp rp n ∧ k = (pair.1, a) := by
  intro k hk
  cases e with
  | success pair addrs lp rp nom =>
    simp only [specStep] at hk
    split at hk
    · exact Or.inl hk
    · rcases keys_addValid _ _ k hk with rfl | h
      · exact Or.inr ⟨pair, addrs, lp, rp, nom, rfl, rfl⟩
      · exact Or.inl h
  | request i =>
    simp only [specStep] at hk
    split at hk <;> exact Or.inl hk
  | nominate i =>
    simp only [specStep] at hk
    split at hk
    · exact Or.inl hk
    · split at hk
      · rw [keys_nominateKey] at hk; exact Or.inl hk
      · exact Or.inl hk
  | roleSwitch r => exact Or.inl hk

/-- Over every run, each valid pair was there at the start or was constructed by a successful
check of the run: it is the checked pair's component with the constructed candidates. -/
theorem keys_specRun (st : CState) (es : List Event) :
    ∀ k ∈ (specRun st es).validList.map (·.key),
      k ∈ st.validList.map (·.key) ∨
        ∃ pair a lp rp n, Event.success pair a lp rp n ∈ es ∧ k = (pair.1, a) := by
  induction es generalizing st with
  | nil => intro k hk; exact Or.inl hk
  | cons e es ih =>
    intro k hk
    rcases ih (specStep st e) k hk with h | ⟨pair, a, lp, rp, n, h, hka⟩
    · rcases keys_specStep st e k h with h | ⟨pair, a, lp, rp, n, he, hka⟩
      · exact Or.inl h
      · exact Or.inr ⟨pair, a, lp, rp, n, he ▸ List.mem_cons_self .., hka⟩
    · exact Or.inr ⟨pair, a, lp, rp, n, List.mem_cons_of_mem _ h, hka⟩

/-- From the initial state, every valid pair of a run was constructed by one of its successful
checks: nomination never adds, and so never selects, an unvalidated pair. -/
theorem keys_specRun_init (role : Role) (comps : List Nat) (pairs : List PairKey)
    (es : List Event) :
    ∀ k ∈ (specRun (CState.init role comps pairs) es).validList.map (·.key),
      ∃ pair a lp rp n, Event.success pair a lp rp n ∈ es ∧ k = (pair.1, a) := by
  intro k hk
  rcases keys_specRun _ es k hk with h | h
  · simp [CState.init] at h
  · exact h

/-- §7.3.1.5, first case: in a consistent state, a nominating request at a controlled agent on a
Succeeded checklist pair leaves the pair's valid pair (in the pair's component) on the list with
its nominated flag set. -/
theorem nominate_after_success (st : CState) (hcons : st.Consistent) (hr : st.role = .controlled)
    (k : PairKey) (c : CPair) (key : PairKey) (hc : st.find k = some c)
    (hv : c.validKey = some key) :
    ∃ v ∈ (specStep st (.nominate k)).validList, v.key = key ∧ v.nominated = true := by
  obtain ⟨hcm, hck⟩ := CState.find_key hc
  obtain ⟨v, hvm, hvk⟩ := hcons c hcm key hv
  cases hs : c.valid with
  | some a =>
    have hkey : key = (k.1, a) := by
      simp only [CPair.validKey, hs, Option.map_some, Option.some.injEq] at hv; rw [← hv, hck]
    simp only [specStep, hc, hs, hr, nominateKey]
    refine ⟨_, List.mem_map.mpr ⟨v, hvm, rfl⟩, ?_, ?_⟩ <;> simp [hvk, hkey]
  | none => simp [CPair.validKey, hs] at hv

/-- A nominating request sets no other nominated flag: every nominated valid pair afterwards was
nominated before, or is the valid pair of the named checklist pair, which is Succeeded. -/
theorem nominated_nominate (st : CState) (k : PairKey) :
    ∀ v ∈ (specStep st (.nominate k)).validList, v.nominated = true →
      (∃ w ∈ st.validList, w.key = v.key ∧ w.nominated = true) ∨
        ∃ c, st.find k = some c ∧ c.validKey = some v.key := by
  intro v hv hn
  cases hc : st.find k with
  | none =>
    simp only [specStep, hc] at hv
    exact Or.inl ⟨v, hv, rfl, hn⟩
  | some c =>
    cases hr : st.role with
    | controlling =>
      simp only [specStep, hc, hr] at hv
      exact Or.inl ⟨v, hv, rfl, hn⟩
    | controlled =>
      cases hs : c.valid with
      | some a =>
        simp only [specStep, hc, hr, hs, nominateKey] at hv
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
        by_cases hwk : w.key = (k.1, a)
        · refine Or.inr ⟨c, rfl, ?_⟩
          simp [CPair.validKey, hs, hwk, (CState.find_key hc).2]
        · rw [ite_eq_right hwk] at hn ⊢
          exact Or.inl ⟨w, hw, rfl, hn⟩
      | none =>
        simp only [specStep, hc, hr, hs] at hv
        exact Or.inl ⟨v, hv, rfl, hn⟩

/-- A success of a checklist pair's check that carries the nomination nominates the valid pair it
constructed. -/
theorem success_marks (st : CState) (k : PairKey) (addrs : PairAddrs) (lp rp : Nat) (c : CPair)
    (hc : st.find k = some c) :
    ∃ v ∈ (specStep st (.success k addrs lp rp true)).validList,
      v.key = (k.1, addrs) ∧ v.nominated = true := by
  simp only [specStep, hc]
  exact addValid_marks _ _ rfl

/-- §7.3.1.5, second case: a nominating request, followed by the success of the pair's triggered
check, which carries the nomination (§7.2.5.3.4), nominates the valid pair the check
constructed, in the pair's component; a pair not on the checklist is inserted first
(§7.3.1.4). -/
theorem nominate_then_success (st : CState) (k : PairKey) (addrs : PairAddrs) (lp rp : Nat) :
    ∃ v ∈ (specRun st [.nominate k, .success k addrs lp rp true]).validList,
      v.key = (k.1, addrs) ∧ v.nominated = true := by
  simp only [specRun, List.foldl_cons, List.foldl_nil]
  cases hc : st.find k with
  | none =>
    have h1 : (specStep st (.nominate k)).find k = some ⟨k, none⟩ := by
      simp only [specStep, hc]; exact CState.find_append (d := ⟨k, none⟩) hc
    exact success_marks _ k addrs lp rp _ h1
  | some c =>
    have h1 : (specStep st (.nominate k)).find k = some c := by
      simp only [specStep, hc]; split <;> exact hc
    exact success_marks _ k addrs lp rp _ h1

/-! ## The controlling agent (§8.1.1) -/

/-- One check a controlling agent sent: the component and addresses of the checked pair, whether
it carried USE-CANDIDATE, and the addresses of the valid pair it constructed if it got a success
response (§7.2.5.3.2). -/
structure SentNomination where
  /-- The component of the checked pair. -/
  component : Nat
  /-- The addresses of the checked pair. -/
  pair : PairAddrs
  /-- Whether the check carried USE-CANDIDATE. -/
  useCandidate : Bool
  /-- The addresses of the valid pair the check constructed, if it succeeded. -/
  valid : Option PairAddrs
deriving DecidableEq, Repr

/-- §8.1.1 regular nomination: the controlling agent picks a valid pair per component and
nominates it by repeating, with USE-CANDIDATE, the check that produced it; "once the controlling
agent has successfully nominated a candidate pair ... the agent MUST NOT nominate another pair
for same component". So, per component: the first check carrying USE-CANDIDATE repeats a check
of a pair that has already succeeded without USE-CANDIDATE (`produced`); every later one, failed
ones included, is a check of that same pair (`chosen`); and no two successful ones construct
different valid pairs (`nominated`). -/
def nominationDisciplined (produced chosen nominated : List (Nat × PairAddrs)) :
    List SentNomination → Bool
  | [] => true
  | c :: rest =>
    if c.useCandidate then
      let ok := match chosen.lookup c.component with
        | some p => decide (p = c.pair)
        | none => decide ((c.component, c.pair) ∈ produced)
      let chosen' := if (chosen.lookup c.component).isSome then chosen else (c.component, c.pair) :: chosen
      match c.valid with
      | some k =>
        match nominated.lookup c.component with
        | some n => ok && decide (k = n) && nominationDisciplined produced chosen' nominated rest
        | none => ok && nominationDisciplined produced chosen' ((c.component, k) :: nominated) rest
      | none => ok && nominationDisciplined produced chosen' nominated rest
    else
      nominationDisciplined (if c.valid.isSome then (c.component, c.pair) :: produced else produced)
        chosen nominated rest

end Ice
