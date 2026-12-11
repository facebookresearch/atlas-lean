/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Foundations.Semantics.CacheCoherence

/-!
# MSI snooping maintains coherence

`CSLibExt.CacheCoherence.MsiState`, `CSLibExt.CacheCoherence.MsiRequest`,
`CSLibExt.CacheCoherence.LocalOp`, and `CSLibExt.CacheCoherence.MsiTrace` model
stable cache states, atomic bus transactions, and program-ordered local hits.
The trace includes the local hits after its final transaction.

`CSLibExt.CacheCoherence.MsiTrace.applyOp` updates the logical value, while
`CSLibExt.CacheCoherence.MsiTrace.applyLocalOp` updates private copies.
`CSLibExt.CacheCoherence.MsiTrace.LocalExec` checks loads against those copies
and allows stores only with Modified permission.
`CSLibExt.CacheCoherence.MsiTrace.localEnd` computes the resulting copies.
`CSLibExt.CacheCoherence.MsiTrace.epochStart` and
`CSLibExt.CacheCoherence.MsiTrace.epochEnd` use the Modified holder's copy,
or memory when there is no holder. Memory may be stale while a holder exists.

`CSLibExt.CacheCoherence.MsiTrace.ScansOk` checks loads against the running
logical value. `CSLibExt.CacheCoherence.MsiTrace.priorOps` and
`CSLibExt.CacheCoherence.MsiTrace.lastWriteBefore` compute the preceding hits
and their last stored value. `CSLibExt.CacheCoherence.MsiTrace.LocalValid`,
`CSLibExt.CacheCoherence.MsiTrace.StepValid`, and
`CSLibExt.CacheCoherence.MsiTrace.Valid` specify cache-local execution,
MSI transactions, and cold-start traces. Shared copies may be retained or
silently evicted at transaction boundaries.
`CSLibExt.CacheCoherence.MsiTrace.epochAt` and
`CSLibExt.CacheCoherence.MsiTrace.epochs` construct all boundary snapshots,
including the final epoch.

## Main results

`CSLibExt.CacheCoherence.msi_snooping_maintains_coherence` proves coherence of
these snapshots, exclusive Modified ownership at every valid boundary, and
correctness of every local load against the last preceding store, or the
initial value. Global scan correctness is a conclusion of protocol validity.

## Reference

V. Nagarajan, D. J. Sorin, M. D. Hill and D. A. Wood, *A Primer on Memory
Consistency and Cache Coherence*, 2nd ed., Morgan & Claypool, 2020,
https://doi.org/10.2200/S00962ED2V01Y201910CAC049: §2.4 (pp. 12–15), §7.1
(pp. 108–110, Tables 7.3–7.4), §7.2.1 (Figures 7.1–7.2, p. 112) and §7.2.2
(Tables 7.5–7.6, pp. 113–117).
-/

@[expose] public section

namespace CSLibExt.CacheCoherence

/-- The stable states of one block: Modified is readable and writable, Shared
is read-only, and Invalid has no copy. -/
inductive MsiState : Type where
  | modified : MsiState
  | shared : MsiState
  | invalid : MsiState
deriving DecidableEq

/-- Read-shared, read-exclusive, and Modified writeback bus requests. -/
inductive MsiRequest : Type where
  | getS : MsiRequest
  | getM : MsiRequest
  | putM : MsiRequest
deriving DecidableEq

/-- A cache hit with its issuing core and observed or stored value. Miss
completions are listed with the next epoch's hits. -/
inductive LocalOp (n : ℕ) (Value : Type*) where
  | load : Fin n → Value → LocalOp n Value
  | store : Fin n → Value → LocalOp n Value

/-- A finite MSI execution for one block. Boundary `0` is initial; transaction
`j` follows `localOps j` and completes at boundary `j + 1`. `localOps length`
contains the final hits. Each hit list respects each core's program order.
Fields past their range carry no meaning. -/
structure MsiTrace (n : ℕ) (Value : Type*) where
  /-- The number of bus transactions. -/
  length : ℕ
  /-- Each core's stable state at each boundary. -/
  state : ℕ → Fin n → MsiState
  /-- Each core's boundary copy, absent when Invalid. -/
  cached : ℕ → Fin n → Option Value
  /-- The boundary main-memory value. -/
  mem : ℕ → Value
  /-- The core issuing each transaction. -/
  req : ℕ → Fin n
  /-- Each transaction's request kind. -/
  kind : ℕ → MsiRequest
  /-- The data transferred by each transaction. -/
  busData : ℕ → Value
  /-- Local hits in logical order in each epoch. -/
  localOps : ℕ → List (LocalOp n Value)

namespace MsiTrace

/-- Update a logical value by a store, leaving it unchanged by a load. -/
def applyOp {n : ℕ} {Value : Type*} (cur : Value) (op : LocalOp n Value) : Value :=
  match op with
  | .store _ v => v
  | .load _ _ => cur

/-- A store updates only its issuing core's copy; a load changes no copies. -/
def applyLocalOp {n : ℕ} {Value : Type*} (copies : Fin n → Option Value)
    (op : LocalOp n Value) : Fin n → Option Value :=
  match op with
  | .store c v => Function.update copies c (some v)
  | .load _ _ => copies

/-- Execute hits using private copies and fixed epoch permissions. Loads read
only the issuing core's current Shared or Modified copy. Stores require a
present Modified copy and update that core's copy before subsequent hits. -/
def LocalExec {n : ℕ} {Value : Type*} (state : Fin n → MsiState) :
    (Fin n → Option Value) → List (LocalOp n Value) → Prop
  | _, [] => True
  | copies, .load c v :: rest =>
    (state c = .shared ∨ state c = .modified) ∧ copies c = some v ∧
      LocalExec state copies rest
  | copies, .store c v :: rest =>
    state c = .modified ∧ (copies c).isSome = true ∧
      LocalExec state (applyLocalOp copies (.store c v)) rest

/-- The actual per-core copies after all local hits of epoch `j`. -/
def localEnd {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) :
    Fin n → Option Value :=
  (t.localOps j).foldl applyLocalOp (t.cached j)

/-- The boundary logical value: the Modified holder's copy if one exists, else
memory. Memory may be stale while a Modified copy exists. -/
noncomputable def epochStart {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (j : ℕ) : Value :=
  if h : ∃ c, t.state j c = .modified then
    (t.cached j (Classical.choose h)).getD (t.mem j)
  else t.mem j

/-- The Modified holder's resulting private copy, or memory if there is no
Modified holder. The default is irrelevant for valid traces with a holder. -/
noncomputable def epochEnd {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (j : ℕ) : Value :=
  if h : ∃ c, t.state j c = .modified then
    (t.localEnd j (Classical.choose h)).getD (t.mem j)
  else t.mem j

/-- Every load observes the running logical value, with stores replacing it.
This is an output property, separate from cache-local execution. -/
def ScansOk {n : ℕ} {Value : Type*} : List (LocalOp n Value) → Value → Prop
  | [], _ => True
  | .load _ v :: rest, cur => v = cur ∧ ScansOk rest cur
  | .store _ v :: rest, _ => ScansOk rest v

/-- All hits strictly before epoch `j`, earliest first. -/
def priorOps {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) :
    List (LocalOp n Value) :=
  (List.range j).flatMap fun i => t.localOps i

/-- The last preceding store's value, or `initial` if there is none. -/
def lastWriteBefore {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (initial : Value) (j : ℕ) : Value :=
  (t.priorOps j).foldl applyOp initial

/-- Hits execute from the issuing cores' actual boundary copies. -/
def LocalValid {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) : Prop :=
  LocalExec (t.state j) (t.cached j) (t.localOps j)

/-- An atomic MSI transaction following the epoch's local hits. A Modified
holder supplies its resulting private copy, otherwise memory supplies the data.
GetS updates memory and downgrades a snooped Modified holder; GetM invalidates
other copies without updating memory; PutM writes back the requester's resulting
copy. Shared evictions at the boundary are silent. A Shared GetS requester has
silently evicted its copy before issuing its load miss. -/
def StepValid {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) : Prop :=
  let r := t.req j
  let copies := t.localEnd j
  let data := t.busData j
  ((∃ c, t.state j c = .modified) →
    ∃ c, t.state j c = .modified ∧ copies c = some data) ∧
  ((∀ c, t.state j c ≠ .modified) → data = t.mem j) ∧
  (t.kind j = .getS →
    (t.state j r = .invalid ∨ t.state j r = .shared) ∧
    t.state (j + 1) r = .shared ∧
    t.cached (j + 1) r = some data ∧
    t.mem (j + 1) = data ∧
    ∀ c, c ≠ r →
      (t.state j c = .modified →
        t.state (j + 1) c = .shared ∧ t.cached (j + 1) c = copies c) ∧
      (t.state j c = .shared →
        (t.state (j + 1) c = .shared ∧ t.cached (j + 1) c = copies c) ∨
        (t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none)) ∧
      (t.state j c = .invalid →
        t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none)) ∧
  (t.kind j = .getM →
    (t.state j r = .invalid ∨ t.state j r = .shared) ∧
    t.state (j + 1) r = .modified ∧
    t.cached (j + 1) r = some data ∧
    t.mem (j + 1) = t.mem j ∧
    ∀ c, c ≠ r →
      (t.state j c = .invalid →
        t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none) ∧
      ((t.state j c = .modified ∨ t.state j c = .shared) →
        t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none)) ∧
  (t.kind j = .putM →
    t.state j r = .modified ∧
    copies r = some data ∧
    t.state (j + 1) r = .invalid ∧
    t.cached (j + 1) r = none ∧
    t.mem (j + 1) = data ∧
    ∀ c, c ≠ r →
      (t.state j c = .modified →
        t.state (j + 1) c = .modified ∧ t.cached (j + 1) c = copies c) ∧
      (t.state j c = .shared →
        (t.state (j + 1) c = .shared ∧ t.cached (j + 1) c = copies c) ∨
        (t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none)) ∧
      (t.state j c = .invalid →
        t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none))

/-- A cold-start trace in the total bus order, with atomic MSI steps and
cache-local hits. Invalid means no copy at every boundary. -/
def Valid {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (initial : Value) : Prop :=
  t.mem 0 = initial ∧
  (∀ c, t.state 0 c = .invalid) ∧
  (∀ c, t.cached 0 c = none) ∧
  (∀ j, j ≤ t.length → ∀ c, t.cached j c = none ↔ t.state j c = .invalid) ∧
  (∀ j, j ≤ t.length → t.LocalValid j) ∧
  ∀ j, j < t.length → t.StepValid j

/-- Boundary permissions and copies, with the Modified holder's actual
resulting copy as the writer-enabled epoch's end value. -/
noncomputable def epochAt {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) :
    Epoch n Value where
  startValue := t.epochStart j
  readValue := t.cached j
  canWrite c := decide (t.state j c = .modified)
  endWriteValue _ := t.epochEnd j

/-- Boundary snapshots in bus order, including the final epoch. -/
noncomputable def epochs {n : ℕ} {Value : Type*} (t : MsiTrace n Value) :
    List (Epoch n Value) :=
  (List.range (t.length + 1)).map t.epochAt

end MsiTrace

private def Exclusive {n : ℕ} (s : Fin n → MsiState) : Prop :=
  ∀ w, s w = .modified → ∀ c, c ≠ w → s c = .invalid

private def Copies {n : ℕ} {Value : Type*} (s : Fin n → MsiState)
    (p : Fin n → Option Value) (v : Value) : Prop :=
  ∀ c, p c = if s c = .invalid then none else some v

private theorem copies_read {n : ℕ} {Value : Type*} {s : Fin n → MsiState}
    {p : Fin n → Option Value} {v : Value} (h : Copies s p v)
    {c : Fin n} (hc : s c ≠ .invalid) : p c = some v := by
  simpa [hc] using h c

private theorem local_correct {n : ℕ} {Value : Type*} {s : Fin n → MsiState}
    (hex : Exclusive s) (ops : List (LocalOp n Value))
    (p : Fin n → Option Value) (v : Value) (hp : Copies s p v)
    (he : MsiTrace.LocalExec s p ops) :
    MsiTrace.ScansOk ops v ∧
      Copies s (ops.foldl MsiTrace.applyLocalOp p) (ops.foldl MsiTrace.applyOp v) ∧
      ((∀ c, s c ≠ .modified) → ops.foldl MsiTrace.applyOp v = v) := by
  induction ops generalizing p v with
  | nil => exact ⟨True.intro, hp, fun _ => rfl⟩
  | cons op ops ih =>
    cases op with
    | load c x =>
      obtain ⟨hs, hx, he⟩ := he
      have hc : s c ≠ .invalid := by rcases hs with hs | hs <;> simp [hs]
      have hv : x = v := Option.some.inj (hx.symm.trans (copies_read hp hc))
      subst x
      obtain ⟨hscan, hcopies, hfold⟩ := ih p v hp he
      exact ⟨⟨rfl, hscan⟩, hcopies, hfold⟩
    | store c x =>
      obtain ⟨hs, _, he⟩ := he
      have hupdate : Copies s (MsiTrace.applyLocalOp p (.store c x)) x := by
        intro d
        by_cases hd : d = c
        · subst d
          simp [MsiTrace.applyLocalOp, hs]
        · have hi := hex c hs d hd
          simp [MsiTrace.applyLocalOp, Function.update_of_ne hd, hp d, hi]
      obtain ⟨hscan, hcopies, _⟩ := ih _ x hupdate he
      exact ⟨hscan, hcopies, fun hm => False.elim (hm c hs)⟩

private theorem lastWrite_succ {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (initial : Value) (j : ℕ) :
    t.lastWriteBefore initial (j + 1) =
      (t.localOps j).foldl MsiTrace.applyOp (t.lastWriteBefore initial j) := by
  simp [MsiTrace.lastWriteBefore, MsiTrace.priorOps, List.range_succ,
    List.flatMap_append, List.foldl_append]

private theorem step_correct {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (j : ℕ) (v : Value) (hex : Exclusive (t.state j))
    (hp : Copies (t.state j) (t.localEnd j) v)
    (hm : (∀ c, t.state j c ≠ .modified) → t.mem j = v)
    (hs : t.StepValid j) :
    Exclusive (t.state (j + 1)) ∧ Copies (t.state (j + 1)) (t.cached (j + 1)) v ∧
      ((∀ c, t.state (j + 1) c ≠ .modified) → t.mem (j + 1) = v) := by
  obtain ⟨hdataM, hdataI, hgetS, hgetM, hputM⟩ := hs
  have hd : t.busData j = v := by
    by_cases hw : ∃ c, t.state j c = .modified
    · obtain ⟨c, hc, hcopy⟩ := hdataM hw
      have hi : t.state j c ≠ .invalid := by simp [hc]
      exact Option.some.inj (hcopy.symm.trans (copies_read hp hi))
    · have hn : ∀ c, t.state j c ≠ .modified := fun c hc => hw ⟨c, hc⟩
      exact (hdataI hn).trans (hm hn)
  cases hk : t.kind j with
  | getS =>
    obtain ⟨_, hr, hcr, hmr, hother⟩ := hgetS hk
    have hn : ∀ c, t.state (j + 1) c ≠ .modified := by
      intro c
      by_cases hc : c = t.req j
      · subst c; simp [hr]
      · obtain ⟨hM, hS, hI⟩ := hother c hc
        cases hstate : t.state j c with
        | modified => simp [(hM hstate).1]
        | shared => rcases hS hstate with h | h <;> simp [h.1]
        | invalid => simp [(hI hstate).1]
    refine ⟨fun w hw => False.elim (hn w hw), ?_, fun _ => hmr.trans hd⟩
    intro c
    by_cases hc : c = t.req j
    · subst c; simp [hcr, hr, hd]
    · obtain ⟨hM, hS, hI⟩ := hother c hc
      cases hstate : t.state j c with
      | modified =>
        obtain ⟨hs, hcopy⟩ := hM hstate
        simpa [hs, hstate] using hcopy.trans (hp c)
      | shared =>
        rcases hS hstate with ⟨hs, hcopy⟩ | ⟨hs, hcopy⟩
        · simpa [hs, hstate] using hcopy.trans (hp c)
        · simp [hs, hcopy]
      | invalid => obtain ⟨hs, hcopy⟩ := hI hstate; simp [hs, hcopy]
  | getM =>
    obtain ⟨_, hr, hcr, _, hother⟩ := hgetM hk
    have hi : ∀ c, c ≠ t.req j →
        t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none := by
      intro c hc
      obtain ⟨hI, hMS⟩ := hother c hc
      cases hstate : t.state j c with
      | modified => exact hMS (Or.inl hstate)
      | shared => exact hMS (Or.inr hstate)
      | invalid => exact hI hstate
    refine ⟨?_, ?_, fun hn => False.elim (hn (t.req j) hr)⟩
    · intro w hw c hc
      have hwreq : w = t.req j := by
        by_contra hne
        have := (hi w hne).1
        simp_all
      exact (hi c (by simpa [hwreq] using hc)).1
    · intro c
      by_cases hc : c = t.req j
      · subst c; simp [hr, hcr, hd]
      · obtain ⟨hs, hcopy⟩ := hi c hc; simp [hs, hcopy]
  | putM =>
    obtain ⟨hrM, _, hr, hcr, hmr, hother⟩ := hputM hk
    have hi : ∀ c, t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none := by
      intro c
      by_cases hc : c = t.req j
      · subst c; exact ⟨hr, hcr⟩
      · exact (hother c hc).2.2 (hex (t.req j) hrM c hc)
    refine ⟨?_, ?_, fun _ => hmr.trans hd⟩
    · intro w hw
      have := (hi w).1
      simp_all
    · intro c; obtain ⟨hs, hcopy⟩ := hi c; simp [hs, hcopy]

private theorem boundary_correct {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (initial : Value) (hv : t.Valid initial) (j : ℕ) (hj : j ≤ t.length) :
    Exclusive (t.state j) ∧ Copies (t.state j) (t.cached j) (t.lastWriteBefore initial j) ∧
      ((∀ c, t.state j c ≠ .modified) → t.mem j = t.lastWriteBefore initial j) := by
  induction j with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro w hw; have := hv.2.1 w; simp_all
    · intro c; simp [hv.2.1 c, hv.2.2.1 c]
    · intro _; simpa [MsiTrace.lastWriteBefore, MsiTrace.priorOps] using hv.1
  | succ j ih =>
    have hj' : j ≤ t.length := by omega
    obtain ⟨hex, hp, hm⟩ := ih hj'
    obtain ⟨_, hp', hf⟩ := local_correct hex (t.localOps j) (t.cached j)
      (t.lastWriteBefore initial j) hp (hv.2.2.2.2.1 j hj')
    rw [lastWrite_succ]
    exact step_correct t j _ hex hp' (fun hn => (hm hn).trans (hf hn).symm)
      (hv.2.2.2.2.2 j (by omega))

private theorem epoch_values {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (initial : Value) (hv : t.Valid initial) (j : ℕ) (hj : j ≤ t.length) :
    t.epochStart j = t.lastWriteBefore initial j ∧
      t.epochEnd j = t.lastWriteBefore initial (j + 1) ∧
      ((∀ c, t.state j c ≠ .modified) →
        t.lastWriteBefore initial (j + 1) = t.lastWriteBefore initial j) := by
  obtain ⟨hex, hp, hm⟩ := boundary_correct t initial hv j hj
  obtain ⟨_, hp', hf⟩ := local_correct hex (t.localOps j) (t.cached j)
    (t.lastWriteBefore initial j) hp (hv.2.2.2.2.1 j hj)
  have hnfold : (∀ c, t.state j c ≠ .modified) →
      t.lastWriteBefore initial (j + 1) = t.lastWriteBefore initial j := by
    intro hn; rw [lastWrite_succ]; exact hf hn
  refine ⟨?_, ?_, hnfold⟩
  · unfold MsiTrace.epochStart
    split_ifs with hw
    · have hc := Classical.choose_spec hw
      have hi : t.state j (Classical.choose hw) ≠ .invalid := by simp [hc]
      simp [copies_read hp hi]
    · exact hm (fun c hc => hw ⟨c, hc⟩)
  · unfold MsiTrace.epochEnd
    split_ifs with hw
    · have hc := Classical.choose_spec hw
      have hi : t.state j (Classical.choose hw) ≠ .invalid := by simp [hc]
      simpa [MsiTrace.localEnd, lastWrite_succ] using
        congrArg (fun p => p.getD (t.mem j)) (copies_read hp' hi)
    · have hn : ∀ c, t.state j c ≠ .modified := fun c hc => hw ⟨c, hc⟩
      exact (hm hn).trans (hnfold hn).symm

private theorem epoch_permissions {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (initial : Value) (hv : t.Valid initial) (j : ℕ) (hj : j ≤ t.length) :
    (t.epochAt j).SWMR ∧ (t.epochAt j).MatchesStart := by
  obtain ⟨hex, hp, _⟩ := boundary_correct t initial hv j hj
  have hstart := (epoch_values t initial hv j hj).1
  constructor
  · by_cases hw : ∃ c, t.state j c = .modified
    · obtain ⟨w, hw⟩ := hw
      refine Or.inl ⟨w, ?_, ?_, ?_⟩
      · simp [MsiTrace.epochAt, hw]
      · have hi : t.state j w ≠ .invalid := by simp [hw]
        simp [MsiTrace.epochAt, copies_read hp hi]
      · intro c hc
        have hi := hex w hw c hc
        simp [MsiTrace.epochAt, hi, hp c]
    · exact Or.inr (fun c => by
        have hc : t.state j c ≠ .modified := fun hc => hw ⟨c, hc⟩
        simp [MsiTrace.epochAt, hc])
  · intro c x hx
    change t.cached j c = some x at hx
    change x = t.epochStart j
    rw [hstart]
    have hc := hp c
    by_cases hi : t.state j c = .invalid
    · simp [hi, hx] at hc
    · exact Option.some.inj (hx.symm.trans (copies_read hp hi))

private theorem epoch_update {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (initial : Value) (hv : t.Valid initial) (j : ℕ) (hj : j ≤ t.length) :
    (if h : ∃ c, (t.epochAt j).canWrite c = true then (t.epochAt j).endWriteValue h
      else t.lastWriteBefore initial j) = t.lastWriteBefore initial (j + 1) := by
  obtain ⟨_, hend, hno⟩ := epoch_values t initial hv j hj
  split_ifs with hw
  · exact hend
  · have hn : ∀ c, t.state j c ≠ .modified := by
      intro c hc
      exact hw ⟨c, by simp [MsiTrace.epochAt, hc]⟩
    exact (hno hn).symm

private theorem carried_prefix {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (initial : Value) (hv : t.Valid initial) (j : ℕ) (hj : j ≤ t.length + 1) :
    Epoch.carriedValue initial ((List.range j).map t.epochAt) =
      t.lastWriteBefore initial j := by
  induction j with
  | zero => simp [Epoch.carriedValue, MsiTrace.lastWriteBefore, MsiTrace.priorOps]
  | succ j ih =>
    have hj' : j ≤ t.length := by omega
    simp only [List.range_succ, List.map_append, List.map_singleton,
      Epoch.carriedValue, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (if h : ∃ c, (t.epochAt j).canWrite c = true then
      (t.epochAt j).endWriteValue h else
        Epoch.carriedValue initial ((List.range j).map t.epochAt)) = _
    rw [ih (by omega)]
    exact epoch_update t initial hv j hj'

/-- **The MSI snooping protocol maintains coherence.** For one block and `n`
cores, a finite cold-start trace of totally ordered atomic bus transactions and
program-ordered local hits yields a `CoherentHistory`: single-writer-or-readers
permissions, start values carried from preceding writer-enabled epochs, and
readable copies matching the start. A Modified holder excludes all other valid
copies. Every load returns the last preceding store's value in logical time, or
`initial` before any store. Local execution reads each issuing core's current
cached copy and updates only its Modified copy on a store; snooped Modified
holders supply their resulting cached data. Global scan correctness is a
conclusion, not a condition on local execution. All caches initially are Invalid
and empty, with memory containing `initial`.

Source: V. Nagarajan, D. J. Sorin, M. D. Hill and D. A. Wood, *A Primer on Memory
Consistency and Cache Coherence*, 2nd ed., Morgan & Claypool, 2020,
https://doi.org/10.2200/S00962ED2V01Y201910CAC049: §2.4 (pp. 12–15), §7.1
(pp. 108–110, Tables 7.3–7.4), §7.2.1 (Figures 7.1–7.2, p. 112) and §7.2.2
(Tables 7.5–7.6, pp. 113–117). The assertion concerns logical boundaries and hits; physical-time
transient copies are outside this stable-state model. -/
public theorem msi_snooping_maintains_coherence
    {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (initial : Value)
    (hvalid : t.Valid initial) :
    Epoch.CoherentHistory initial t.epochs ∧
      (∀ j, j ≤ t.length → ∀ w, t.state j w = .modified →
        ∀ c, c ≠ w → t.state j c = .invalid) ∧
      ∀ j, j ≤ t.length →
        MsiTrace.ScansOk (t.localOps j) (t.lastWriteBefore initial j)
    := by
  constructor
  · intro i
    have hi : i.val ≤ t.length := by
      have := i.isLt
      simp only [MsiTrace.epochs, List.length_map, List.length_range] at this
      omega
    have he : t.epochs[i] = t.epochAt i.val := by
      change ((List.range (t.length + 1)).map t.epochAt)[i.val] = _
      simp only [List.getElem_map, List.getElem_range]
    have ht : t.epochs.take i.val = (List.range i.val).map t.epochAt := by
      have hi' : i.val ≤ t.length + 1 := by omega
      simp only [MsiTrace.epochs, ← List.map_take, List.take_range, Nat.min_eq_left hi']
    obtain ⟨hswmr, hmatch⟩ := epoch_permissions t initial hvalid i.val hi
    change (t.epochs[i]).SWMR ∧
      (t.epochs[i]).DataValue initial (t.epochs.take i.val) ∧ (t.epochs[i]).MatchesStart
    rw [he, ht]
    refine ⟨hswmr, ?_, hmatch⟩
    change t.epochStart i.val = Epoch.carriedValue initial ((List.range i.val).map t.epochAt)
    rw [carried_prefix t initial hvalid i.val (by omega)]
    exact (epoch_values t initial hvalid i.val hi).1
  · constructor
    · intro j hj
      exact (boundary_correct t initial hvalid j hj).1
    · intro j hj
      obtain ⟨hex, hp, _⟩ := boundary_correct t initial hvalid j hj
      exact (local_correct hex (t.localOps j) (t.cached j)
        (t.lastWriteBefore initial j) hp (hvalid.2.2.2.2.1 j hj)).1

end CSLibExt.CacheCoherence
