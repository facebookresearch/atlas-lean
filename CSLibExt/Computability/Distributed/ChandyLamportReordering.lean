/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.ChandyLamportSystem

/-!
# Rearranging the computations of a FIFO system

Tools for the computations of the FIFO systems of `ChandyLamportSystem.lean`, used to prove the
correctness of the Chandy–Lamport snapshot algorithm in `ChandyLamportCorrectness.lean`.

* `run`, `sent`, `received`: the global state after a sequence of events, and the messages they
  send and receive along a channel. A sequence of events `l` can occur one after the other from a
  global state `S` exactly when `sys.lts.MTr S l (run S l)`.
* `run_state`, `run_chan`: the state of a process after a sequence of events is the state after
  its last event, and a channel holds the messages sent along it, minus those received.
* `exists_reordering`: Theorem 1 of Chandy and Lamport, for recording points. Let each process
  `p` record its state at position `rec p` of a computation, and let the marker along each
  channel `c` be received at position `mk c`, so that the target of `c` records no later than
  that and the messages received along `c` before the marker are exactly those sent along `c`
  before its source records. If every recording point lies between `ι` and `φ`, then moving the
  events before their process's recording point ahead of the others gives a computation that
  agrees with the original one outside the positions `ι, …, φ - 1`, has the same global states up
  to `ι` and from `φ` on, and passes through the recorded global state.

## References

* [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of distributed
  systems* (§4, proof of Theorem 1)][chandy1985snapshots]
-/

@[expose] public section

namespace Cslib.Distributed.ChandyLamport

variable {P C Q M : Type*}

/-! ### Runs, and the state of a run in terms of its projections -/

section Runs

variable [DecidableEq P] [DecidableEq C]

-- The message that an event sends along the channel `c`, if any.
@[nolint docBlame]
def Event.sentOn (e : Event P C Q M) (c : C) : Option M :=
  match e.act with
  | .send d m => if c = d then some m else none
  | _ => none

-- The message that an event receives along the channel `c`, if any.
@[nolint docBlame]
def Event.recvOn (e : Event P C Q M) (c : C) : Option M :=
  match e.act with
  | .recv d m => if c = d then some m else none
  | _ => none

-- The messages sent along the channel `c` by the events of `l`, in order.
@[nolint docBlame]
def sent (c : C) (l : List (Event P C Q M)) : List M :=
  l.filterMap (Event.sentOn · c)

-- The messages received along the channel `c` by the events of `l`, in order.
@[nolint docBlame]
def received (c : C) (l : List (Event P C Q M)) : List M :=
  l.filterMap (Event.recvOn · c)

-- The global state reached from `S` by applying the events of `l` in order.
@[nolint docBlame]
def run (S : GlobalState P C Q M) (l : List (Event P C Q M)) : GlobalState P C Q M :=
  l.foldl GlobalState.next S

variable {sys : System P C Q M}

omit [DecidableEq P] in
theorem sentOn_eq_some_iff {e : Event P C Q M} {c : C} {m : M} :
    e.sentOn c = some m ↔ e.act = .send c m := by
  rcases e with ⟨p, s, s', _ | ⟨d, m'⟩ | ⟨d, m'⟩⟩ <;> simp [Event.sentOn, eq_comm]

omit [DecidableEq P] in
theorem recvOn_eq_some_iff {e : Event P C Q M} {c : C} {m : M} :
    e.recvOn c = some m ↔ e.act = .recv c m := by
  rcases e with ⟨p, s, s', _ | ⟨d, m'⟩ | ⟨d, m'⟩⟩ <;> simp [Event.recvOn, eq_comm]

omit [DecidableEq P] in
theorem sentOn_eq_none_of_recvOn {e : Event P C Q M} {c : C} {m : M}
    (h : e.recvOn c = some m) : e.sentOn c = none := by
  rcases e with ⟨p, s, s', _ | ⟨d, m'⟩ | ⟨d, m'⟩⟩ <;> simp_all [Event.recvOn, Event.sentOn]

theorem run_append (S : GlobalState P C Q M) (l₁ l₂ : List (Event P C Q M)) :
    run S (l₁ ++ l₂) = run (run S l₁) l₂ := by
  simp [run, List.foldl_append]

theorem run_concat (S : GlobalState P C Q M) (l : List (Event P C Q M)) (e : Event P C Q M) :
    run S (l ++ [e]) = (run S l).next e := by
  simp [run, List.foldl_append]

theorem mtr_cons_iff {S T : GlobalState P C Q M} {e : Event P C Q M}
    {l : List (Event P C Q M)} :
    sys.lts.MTr S (e :: l) T ↔ e ∈ sys.events ∧ S.CanOccur e ∧ sys.lts.MTr (S.next e) l T := by
  rw [LTS.MTr.cons_iff]
  constructor
  · rintro ⟨_, ⟨he, hocc, rfl⟩, h⟩
    exact ⟨he, hocc, h⟩
  · rintro ⟨he, hocc, h⟩
    exact ⟨_, ⟨he, hocc, rfl⟩, h⟩

theorem eq_run_of_mtr {S T : GlobalState P C Q M} {l : List (Event P C Q M)}
    (h : sys.lts.MTr S l T) : T = run S l := by
  induction h with
  | refl => rfl
  | stepL htr _ ih =>
    obtain ⟨-, -, rfl⟩ := htr
    exact ih

theorem mtr_append_iff {S : GlobalState P C Q M} {l₁ l₂ : List (Event P C Q M)} :
    sys.lts.MTr S (l₁ ++ l₂) (run S (l₁ ++ l₂)) ↔
      sys.lts.MTr S l₁ (run S l₁) ∧ sys.lts.MTr (run S l₁) l₂ (run (run S l₁) l₂) := by
  rw [LTS.MTr.append_iff sys.lts, run_append]
  constructor
  · rintro ⟨U, h₁, h₂⟩
    obtain rfl := eq_run_of_mtr h₁
    exact ⟨h₁, h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, h₁, h₂⟩

theorem mtr_concat_iff {S : GlobalState P C Q M} {l : List (Event P C Q M)}
    {e : Event P C Q M} :
    sys.lts.MTr S (l ++ [e]) (run S (l ++ [e])) ↔
      sys.lts.MTr S l (run S l) ∧ e ∈ sys.events ∧ (run S l).CanOccur e := by
  rw [mtr_append_iff]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨he, hocc, -⟩ := mtr_cons_iff.mp h'
    exact ⟨h, he, hocc⟩
  · rintro ⟨h, he, hocc⟩
    exact ⟨h, mtr_cons_iff.mpr ⟨he, hocc, LTS.MTr.refl⟩⟩

theorem mtr_take {S : GlobalState P C Q M} {l : List (Event P C Q M)}
    (h : sys.lts.MTr S l (run S l)) (n : ℕ) : sys.lts.MTr S (l.take n) (run S (l.take n)) :=
  (mtr_append_iff.mp (by rwa [List.take_append_drop])).1

theorem mem_events_of_mtr {S T : GlobalState P C Q M} {l : List (Event P C Q M)}
    (h : sys.lts.MTr S l T) : ∀ e ∈ l, e ∈ sys.events := by
  induction h with
  | refl => simp
  | stepL htr _ ih =>
    rintro x (_ | ⟨_, hx⟩)
    · exact htr.1
    · exact ih x hx

private theorem map_range_run_cons (S : GlobalState P C Q M) (e : Event P C Q M)
    (l : List (Event P C Q M)) :
    (List.range ((e :: l).length + 1)).map (fun n => run S ((e :: l).take n)) =
      S :: (List.range (l.length + 1)).map (fun n => run (S.next e) (l.take n)) := by
  rw [List.length_cons, List.range_succ_eq_map]
  simp [run, Function.comp_def]

theorem execution_iff {S T : GlobalState P C Q M} {l : List (Event P C Q M)}
    {Ss : List (GlobalState P C Q M)} :
    sys.lts.Execution S l T Ss ↔
      sys.lts.MTr S l (run S l) ∧ T = run S l ∧
        Ss = (List.range (l.length + 1)).map fun n => run S (l.take n) := by
  induction l generalizing S Ss with
  | nil =>
    constructor
    · rintro ⟨⟩
      exact ⟨LTS.MTr.refl, rfl, rfl⟩
    · rintro ⟨-, rfl, rfl⟩
      simpa [run] using LTS.Execution.refl (lts := sys.lts) _
  | cons e l ih =>
    constructor
    · rintro (_ | ⟨⟨he, hocc, rfl⟩, hex⟩)
      obtain ⟨hv, rfl, rfl⟩ := ih.mp hex
      exact ⟨mtr_cons_iff.mpr ⟨he, hocc, hv⟩, rfl, (map_range_run_cons S e l).symm⟩
    · rintro ⟨h, rfl, rfl⟩
      obtain ⟨he, hocc, hv⟩ := mtr_cons_iff.mp h
      rw [map_range_run_cons]
      exact LTS.Execution.stepL ⟨he, hocc, rfl⟩ (ih.mpr ⟨hv, rfl, rfl⟩)

theorem next_state (S : GlobalState P C Q M) (e : Event P C Q M) (p : P) :
    (S.next e).state p = if e.proc = p then e.post else S.state p := by
  simp only [GlobalState.next, Function.update_apply, eq_comm (a := p)]

theorem next_chan (S : GlobalState P C Q M) (e : Event P C Q M) (c : C) :
    (S.next e).chan c =
      if (e.recvOn c).isSome then (S.chan c).tail
      else S.chan c ++ (e.sentOn c).toList := by
  rcases e with ⟨p, s, s', _ | ⟨d, m⟩ | ⟨d, m⟩⟩
  · simp [GlobalState.next, Event.recvOn, Event.sentOn]
  · simp only [GlobalState.next, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all
  · simp only [GlobalState.next, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all

omit [DecidableEq P] in
theorem sent_concat (c : C) (l : List (Event P C Q M)) (e : Event P C Q M) :
    sent c (l ++ [e]) = sent c l ++ (e.sentOn c).toList := by
  simp only [sent, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases e.sentOn c <;> simp

omit [DecidableEq P] in
theorem received_concat (c : C) (l : List (Event P C Q M)) (e : Event P C Q M) :
    received c (l ++ [e]) = received c l ++ (e.recvOn c).toList := by
  simp only [received, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases e.recvOn c <;> simp

-- Along a channel, only events of its source send and only events of its target receive.
theorem sent_filter {l : List (Event P C Q M)} (hl : ∀ e ∈ l, e ∈ sys.events) (c : C) :
    sent c (l.filter (·.proc = sys.src c)) = sent c l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih := ih fun x hx => hl x (List.mem_cons_of_mem e hx)
    by_cases h : e.proc = sys.src c
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [sent, List.filterMap_cons] at ih ⊢
      rw [ih]
    · have hs : e.sentOn c = none := by
        rcases hs : e.sentOn c with _ | m
        · rfl
        · exact absurd (sys.src_eq_of_send e (hl e List.mem_cons_self) c m
            (sentOn_eq_some_iff.mp hs)).symm h
      rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [sent, List.filterMap_cons, hs] at ih ⊢
      exact ih

theorem received_filter {l : List (Event P C Q M)} (hl : ∀ e ∈ l, e ∈ sys.events) (c : C) :
    received c (l.filter (·.proc = sys.tgt c)) = received c l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have ih := ih fun x hx => hl x (List.mem_cons_of_mem e hx)
    by_cases h : e.proc = sys.tgt c
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [received, List.filterMap_cons] at ih ⊢
      rw [ih]
    · have hr : e.recvOn c = none := by
        rcases hr : e.recvOn c with _ | m
        · rfl
        · exact absurd (sys.tgt_eq_of_recv e (hl e List.mem_cons_self) c m
            (recvOn_eq_some_iff.mp hr)).symm h
      rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [received, List.filterMap_cons, hr] at ih ⊢
      exact ih

-- The state of a process after a run is the state after its last event of the run.
theorem run_state (S : GlobalState P C Q M) (l : List (Event P C Q M)) (p : P) :
    (run S l).state p = (l.filter (·.proc = p)).foldl (fun _ e => e.post) (S.state p) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [run_concat, next_state, List.filter_append]
    by_cases h : e.proc = p
    · simp [h]
    · simp [h, ih]

-- A channel after a valid run holds the messages sent along it, minus those received, and the
-- received messages are an initial part of those sent.
theorem run_chan {S : GlobalState P C Q M} {l : List (Event P C Q M)}
    (h : sys.lts.MTr S l (run S l)) (c : C) :
    received c l <+: S.chan c ++ sent c l ∧
      (run S l).chan c = (S.chan c ++ sent c l).drop (received c l).length := by
  induction l using List.reverseRecOn with
  | nil => simp [received, sent, run]
  | append_singleton l e ih =>
    obtain ⟨hv, -, hocc⟩ := mtr_concat_iff.mp h
    obtain ⟨hpre, hch⟩ := ih hv
    have hle := hpre.length_le
    rw [run_concat, next_chan, sent_concat, received_concat, hch]
    rcases hr : e.recvOn c with _ | m
    · simp only [Option.toList_none, List.append_nil, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      refine ⟨hpre.trans ?_, ?_⟩
      · rw [← List.append_assoc]
        exact List.prefix_append _ _
      · rw [← List.append_assoc, List.drop_append_of_le_length (l₁ := S.chan c ++ sent c l) hle]
    · have hhead : ((S.chan c ++ sent c l).drop (received c l).length).head? = some m := by
        rw [← hch]
        exact hocc.2 c m (recvOn_eq_some_iff.mp hr)
      simp only [sentOn_eq_none_of_recvOn hr, Option.toList_some, Option.toList_none,
        List.append_nil, Option.isSome_some, ↓reduceIte, List.length_append,
        List.length_singleton]
      refine ⟨?_, by rw [List.tail_drop]⟩
      obtain ⟨t, ht⟩ := hpre
      rw [List.head?_drop, ← ht, List.getElem?_append_right le_rfl, Nat.sub_self] at hhead
      cases t with
      | nil => simp at hhead
      | cons a t' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hhead
        subst hhead
        exact ⟨t', by rw [← ht]; simp⟩

-- In a valid run, an event of a process starts from the state that the earlier events of that
-- process lead to.
private theorem pre_eq_of_filter_eq {S : GlobalState P C Q M} {l F₁ F₂ : List (Event P C Q M)}
    {e : Event P C Q M} (h : sys.lts.MTr S l (run S l))
    (hF : l.filter (·.proc = e.proc) = F₁ ++ e :: F₂) :
    e.pre = F₁.foldl (fun _ e => e.post) (S.state e.proc) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.filter_eq_append_iff.mp hF
  obtain ⟨l₃, l₄, rfl, h₃, -, -⟩ := List.filter_eq_cons_iff.mp h₂
  rw [show l₁ ++ (l₃ ++ e :: l₄) = (l₁ ++ l₃) ++ e :: l₄ by simp] at h
  obtain ⟨-, hocc, -⟩ := mtr_cons_iff.mp (mtr_append_iff.mp h).2
  rw [← hocc.1, run_state, List.filter_append, h₁,
    List.filter_eq_nil_iff.mpr (fun x hx => h₃ x hx), List.append_nil]

-- A rearrangement of a valid run that keeps the order of the events of every process, and in
-- which no channel ever has more messages received than it had and was sent, is a valid run
-- with the same final state.
private theorem mtr_of_filter_eq {S : GlobalState P C Q M} {l l' : List (Event P C Q M)}
    (hl : sys.lts.MTr S l (run S l))
    (hproc : ∀ p, l'.filter (·.proc = p) = l.filter (·.proc = p))
    (hcount : ∀ n c, (received c (l'.take n)).length ≤
      (S.chan c).length + (sent c (l'.take n)).length) :
    sys.lts.MTr S l' (run S l') ∧ run S l' = run S l := by
  have hev : ∀ e ∈ l, e ∈ sys.events := mem_events_of_mtr hl
  have hmem : ∀ e ∈ l', e ∈ l := fun e he => by
    have : e ∈ l'.filter (·.proc = e.proc) := List.mem_filter.mpr ⟨he, by simp⟩
    rw [hproc] at this
    exact (List.mem_filter.mp this).1
  have hev' : ∀ n, ∀ e ∈ l'.take n, e ∈ sys.events := fun n e he =>
    hev e (hmem e (List.mem_of_mem_take he))
  have hvalid : ∀ n, sys.lts.MTr S (l'.take n) (run S (l'.take n)) := by
    intro n
    induction n with
    | zero => exact LTS.MTr.refl
    | succ n ih =>
      rcases lt_or_ge n l'.length with hn | hn
      · have htake : l'.take (n + 1) = l'.take n ++ [l'[n]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some]
        rw [htake]
        set e := l'[n] with he
        have hev₁ : ∀ x ∈ l'.take n ++ [e], x ∈ sys.events := by
          rw [← htake]
          exact hev' (n + 1)
        -- the projection of the prefix on any process is a prefix of that of `l`
        have hpre : ∀ p, (l'.take n ++ [e]).filter (·.proc = p) <+: l.filter (·.proc = p) := by
          intro p
          rw [← htake, ← hproc]
          exact (List.take_prefix _ _).filter _
        refine mtr_concat_iff.mpr ⟨ih, hev e (hmem e (List.getElem_mem hn)), ?_, ?_⟩
        · obtain ⟨F₂, hF₂⟩ := hpre e.proc
          rw [List.filter_append, List.filter_singleton] at hF₂
          simp only [decide_true, Bool.cond_true, List.append_assoc, List.singleton_append] at hF₂
          rw [run_state, pre_eq_of_filter_eq hl hF₂.symm]
        · intro c m hact
          have hr : e.recvOn c = some m := recvOn_eq_some_iff.mpr hact
          obtain ⟨hpref, hch⟩ := run_chan ih c
          rw [hch, List.head?_drop]
          -- the message received is the next one received in `l` along that channel
          have h₁ : received c (l'.take n) ++ [m] <+: S.chan c ++ sent c l := by
            refine List.IsPrefix.trans ?_ (run_chan hl c).1
            have hc : received c (l'.take n ++ [e]) = received c (l'.take n) ++ [m] := by
              rw [received_concat, hr, Option.toList_some]
            rw [← hc, ← received_filter hev c, ← received_filter hev₁ c]
            exact (hpre (sys.tgt c)).filterMap _
          have h₂ : S.chan c ++ sent c (l'.take n) <+: S.chan c ++ sent c l := by
            refine (List.prefix_append_right_inj _).mpr ?_
            rw [← sent_filter hev c, ← hproc, ← sent_filter (hev' n) c]
            exact ((List.take_prefix _ _).filter _).filterMap _
          have h₃ := hcount (n + 1) c
          rw [htake, received_concat, sent_concat, hr, sentOn_eq_none_of_recvOn hr] at h₃
          simp only [Option.toList_some, Option.toList_none, List.append_nil,
            List.length_append, List.length_singleton] at h₃
          have hr₂ : (received c (l'.take n)).length <
              (S.chan c ++ sent c (l'.take n)).length := by
            rw [List.length_append]
            omega
          rw [List.getElem?_eq_getElem hr₂, ← List.prefix_iff_getElem?.mp h₂ _ hr₂,
            List.prefix_iff_getElem?.mp h₁ _ (by simp)]
          simp
      · rwa [List.take_of_length_le (by omega : l'.length ≤ n + 1),
          ← List.take_of_length_le hn]
  have hv : sys.lts.MTr S l' (run S l') := by simpa using hvalid l'.length
  have hevl' : ∀ e ∈ l', e ∈ sys.events := fun e he => hev e (hmem e he)
  refine ⟨hv, GlobalState.ext ?_ ?_⟩
  · funext p
    rw [run_state, run_state, hproc]
  · funext c
    rw [(run_chan hv c).2, (run_chan hl c).2, ← sent_filter hevl' c, hproc, sent_filter hev,
      ← received_filter hevl' c, hproc, received_filter hev]

/-! ### Moving the events before each recording point ahead of those after it -/

-- The events of `l`, the first at position `n`, that occur before their process records its
-- state (at position `rec p` for process `p`), and those that occur at or after that point.
private def preEvents (rec : P → ℕ) : ℕ → List (Event P C Q M) → List (Event P C Q M)
  | _, [] => []
  | n, e :: l => if n < rec e.proc then e :: preEvents rec (n + 1) l else preEvents rec (n + 1) l

private def postEvents (rec : P → ℕ) : ℕ → List (Event P C Q M) → List (Event P C Q M)
  | _, [] => []
  | n, e :: l => if n < rec e.proc then postEvents rec (n + 1) l else e :: postEvents rec (n + 1) l

omit [DecidableEq C] in
private theorem filter_take_cons_of_ne {e : Event P C Q M} {p : P} (h : e.proc ≠ p)
    (l : List (Event P C Q M)) (k : ℕ) :
    ((e :: l).take k).filter (·.proc = p) = (l.take (k - 1)).filter (·.proc = p) := by
  cases k with
  | zero => simp
  | succ k => simp [h]

omit [DecidableEq C] in
private theorem filter_drop_cons_of_ne {e : Event P C Q M} {p : P} (h : e.proc ≠ p)
    (l : List (Event P C Q M)) (k : ℕ) :
    ((e :: l).drop k).filter (·.proc = p) = (l.drop (k - 1)).filter (·.proc = p) := by
  cases k with
  | zero => simp [h]
  | succ k => simp

omit [DecidableEq C] in
private theorem filter_preEvents (rec : P → ℕ) (p : P) (n : ℕ) (l : List (Event P C Q M)) :
    (preEvents rec n l).filter (·.proc = p) = (l.take (rec p - n)).filter (·.proc = p) := by
  induction l generalizing n with
  | nil => simp [preEvents]
  | cons e l ih =>
    by_cases hp : e.proc = p
    · subst hp
      by_cases hlt : n < rec e.proc
      · rw [show rec e.proc - n = rec e.proc - (n + 1) + 1 by omega]
        simp [preEvents, hlt, ih]
      · simp [preEvents, hlt, ih, show rec e.proc - n = 0 by omega,
          show rec e.proc - (n + 1) = 0 by omega]
    · rw [filter_take_cons_of_ne hp, show rec p - n - 1 = rec p - (n + 1) by omega, ← ih]
      simp only [preEvents]
      split_ifs
      · simp [hp]
      · rfl

omit [DecidableEq C] in
private theorem filter_postEvents (rec : P → ℕ) (p : P) (n : ℕ) (l : List (Event P C Q M)) :
    (postEvents rec n l).filter (·.proc = p) = (l.drop (rec p - n)).filter (·.proc = p) := by
  induction l generalizing n with
  | nil => simp [postEvents]
  | cons e l ih =>
    by_cases hp : e.proc = p
    · subst hp
      by_cases hlt : n < rec e.proc
      · rw [show rec e.proc - n = rec e.proc - (n + 1) + 1 by omega]
        simp [postEvents, hlt, ih]
      · simp [postEvents, hlt, ih, show rec e.proc - n = 0 by omega,
          show rec e.proc - (n + 1) = 0 by omega]
    · rw [filter_drop_cons_of_ne hp, show rec p - n - 1 = rec p - (n + 1) by omega, ← ih]
      simp only [postEvents]
      split_ifs
      · rfl
      · simp [hp]

omit [DecidableEq P] [DecidableEq C] in
private theorem take_preEvents (rec : P → ℕ) (n : ℕ) (l : List (Event P C Q M)) (k : ℕ) :
    ∃ t ≤ l.length, (preEvents rec n l).take k = preEvents rec n (l.take t) := by
  induction l generalizing n k with
  | nil => exact ⟨0, le_rfl, by simp [preEvents]⟩
  | cons e l ih =>
    by_cases hlt : n < rec e.proc
    · cases k with
      | zero => exact ⟨0, by simp, by simp [preEvents]⟩
      | succ k =>
        obtain ⟨t, ht, h⟩ := ih (n + 1) k
        exact ⟨t + 1, by simpa using ht, by simp [preEvents, hlt, h]⟩
    · obtain ⟨t, ht, h⟩ := ih (n + 1) k
      exact ⟨t + 1, by simpa using ht, by simp [preEvents, hlt, h]⟩

omit [DecidableEq P] [DecidableEq C] in
private theorem take_postEvents (rec : P → ℕ) (n : ℕ) (l : List (Event P C Q M)) (k : ℕ) :
    ∃ t ≤ l.length, (postEvents rec n l).take k = postEvents rec n (l.take t) := by
  induction l generalizing n k with
  | nil => exact ⟨0, le_rfl, by simp [postEvents]⟩
  | cons e l ih =>
    by_cases hlt : n < rec e.proc
    · obtain ⟨t, ht, h⟩ := ih (n + 1) k
      exact ⟨t + 1, by simpa using ht, by simp [postEvents, hlt, h]⟩
    · cases k with
      | zero => exact ⟨0, by simp, by simp [postEvents]⟩
      | succ k =>
        obtain ⟨t, ht, h⟩ := ih (n + 1) k
        exact ⟨t + 1, by simpa using ht, by simp [postEvents, hlt, h]⟩

omit [DecidableEq P] [DecidableEq C] in
private theorem preEvents_append_postEvents_perm (rec : P → ℕ) (n : ℕ)
    (l : List (Event P C Q M)) : (preEvents rec n l ++ postEvents rec n l).Perm l := by
  induction l generalizing n with
  | nil => simp [preEvents, postEvents]
  | cons e l ih =>
    by_cases hlt : n < rec e.proc
    · simpa [preEvents, postEvents, hlt] using (ih (n + 1)).cons e
    · simpa [preEvents, postEvents, hlt] using List.perm_middle.trans ((ih (n + 1)).cons e)

omit [DecidableEq P] [DecidableEq C] in
private theorem preEvents_eq_of_le (rec : P → ℕ) (l : List (Event P C Q M)) {n k : ℕ}
    (h : ∀ p, n + k ≤ rec p) :
    preEvents rec n l = l.take k ++ preEvents rec (n + k) (l.drop k) ∧
      postEvents rec n l = postEvents rec (n + k) (l.drop k) := by
  induction l generalizing n k with
  | nil => simp [preEvents, postEvents]
  | cons e l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hlt : n < rec e.proc := by have := h e.proc; omega
      obtain ⟨h₁, h₂⟩ := ih (n := n + 1) (k := k) (fun p => by have := h p; omega)
      rw [show n + (k + 1) = n + 1 + k by omega]
      exact ⟨by simp [preEvents, hlt, h₁], by simp [postEvents, hlt, h₂]⟩

-- **Theorem 1 of Chandy and Lamport, for recording points.** Let process `p` record its state
-- at position `rec p` of a computation `seq`, and let the marker along the channel `c` be
-- received at position `mk c`, so that the target of `c` records no later, and so that exactly
-- the messages sent along `c` before its source records are received before the marker. If every
-- recording point lies between `ι` and `φ`, then moving the events before their process's
-- recording point ahead of the others gives a computation that agrees with `seq` outside the
-- positions `ι, …, φ - 1`, has the same global states up to `ι` and from `φ` on, and passes
-- through the recorded global state.
theorem exists_reordering {seq : List (Event P C Q M)}
    (hseq : sys.lts.MTr sys.initial seq (run sys.initial seq))
    (rec : P → ℕ) (mk : C → ℕ) {ι φ : ℕ} (hιφ : ι ≤ φ) (hφ : φ ≤ seq.length)
    (hι : ∀ p, ι ≤ rec p) (hrec : ∀ p, rec p ≤ φ) (hmk : ∀ c, rec (sys.tgt c) ≤ mk c)
    (hfifo : ∀ c,
      (received c (seq.take (mk c))).length = (sent c (seq.take (rec (sys.src c)))).length) :
    ∃ seq', sys.lts.MTr sys.initial seq' (run sys.initial seq') ∧ seq'.length = seq.length ∧
      seq'.take ι = seq.take ι ∧ seq'.drop φ = seq.drop φ ∧
      ((seq'.take φ).drop ι).Perm ((seq.take φ).drop ι) ∧
      (∀ n, n ≤ ι ∨ φ ≤ n → run sys.initial (seq'.take n) = run sys.initial (seq.take n)) ∧
      ∃ k, ι ≤ k ∧ k ≤ φ ∧ run sys.initial (seq'.take k) =
        ⟨fun p => (run sys.initial (seq.take (rec p))).state p,
          fun c => (received c (seq.take (mk c))).drop
            (received c (seq.take (rec (sys.tgt c)))).length⟩ := by
  have hev : ∀ e ∈ seq, e ∈ sys.events := mem_events_of_mtr hseq
  have hevt : ∀ x, ∀ e ∈ seq.take x, e ∈ sys.events := fun x e he =>
    hev e (List.mem_of_mem_take he)
  set A := seq.take φ with hA
  set D := seq.drop φ with hD
  set pre := preEvents rec 0 A with hpre
  set post := postEvents rec 0 A with hpost
  clear_value pre post A D
  have hAlen : A.length = φ := by simp [hA, hφ]
  have hseqA : A ++ D = seq := by rw [hA, hD, List.take_append_drop]
  have hperm : (pre ++ post).Perm A := by
    rw [hpre, hpost]
    exact preEvents_append_postEvents_perm rec 0 A
  have hlen : (pre ++ post).length = φ := by rw [hperm.length_eq, hAlen]
  have htakeA : ∀ x, x ≤ φ → A.take x = seq.take x := fun x hx => by
    rw [hA, List.take_take, Nat.min_eq_left hx]
  have hev' : ∀ n, ∀ e ∈ (pre ++ post ++ D).take n, e ∈ sys.events := fun n e he => by
    refine hev e ?_
    rw [← hseqA]
    exact (hperm.append_right D).subset (List.mem_of_mem_take he)
  obtain ⟨hpre_split, hpost_split⟩ := preEvents_eq_of_le rec A (n := 0) (k := ι)
    (fun p => by simpa using hι p)
  simp only [Nat.zero_add, ← hpre, ← hpost] at hpre_split hpost_split
  have hAι : (A.take ι).length = ι := by simp [hAlen, hιφ]
  -- the projections of the rearranged events on each process are those of `A`
  have hprojA : ∀ p, (pre ++ post).filter (·.proc = p) = A.filter (·.proc = p) := by
    intro p
    rw [List.filter_append, hpre, hpost, filter_preEvents, filter_postEvents, Nat.sub_zero,
      ← List.filter_append, List.take_append_drop]
  have hproc : ∀ p, (pre ++ post ++ D).filter (·.proc = p) = seq.filter (·.proc = p) := by
    intro p
    rw [List.filter_append, hprojA, ← List.filter_append, hseqA]
  -- valid prefixes of `seq` receive no more than they send along each channel
  have hrecv_pre : ∀ x c, received c (seq.take x) <+: sent c (seq.take x) := fun x c => by
    simpa [System.initial] using (run_chan (mtr_take hseq x) c).1
  have hmono_r : ∀ x y c, x ≤ y →
      (received c (seq.take x)).length ≤ (received c (seq.take y)).length := fun x y c h =>
    (((List.take_prefix_take_left (l := seq) h)).filterMap _).length_le
  have hmono_s : ∀ x y c, x ≤ y →
      (sent c (seq.take x)).length ≤ (sent c (seq.take y)).length := fun x y c h =>
    (((List.take_prefix_take_left (l := seq) h)).filterMap _).length_le
  have hineq : ∀ c a b, (a ≤ b ∨ (a ≤ rec (sys.tgt c) ∧ rec (sys.src c) ≤ b)) →
      (received c (seq.take a)).length ≤ (sent c (seq.take b)).length := by
    rintro c a b (h | ⟨h₁, h₂⟩)
    · exact (hrecv_pre a c).length_le.trans (hmono_s a b c h)
    · calc (received c (seq.take a)).length
          ≤ (received c (seq.take (mk c))).length := hmono_r _ _ _ (h₁.trans (hmk c))
        _ = (sent c (seq.take (rec (sys.src c)))).length := hfifo c
        _ ≤ (sent c (seq.take b)).length := hmono_s _ _ _ h₂
  -- every prefix of the rearrangement projects on each process like a prefix of `seq`
  have hcut : ∀ n, ∃ g : P → ℕ, (∀ p, ((pre ++ post ++ D).take n).filter (·.proc = p) =
      (seq.take (g p)).filter (·.proc = p)) ∧ ∀ i j, g j ≤ g i ∨ (g j ≤ rec j ∧ rec i ≤ g i) := by
    intro n
    rcases le_or_gt n pre.length with hn | hn
    · obtain ⟨t, ht, htk⟩ := take_preEvents rec 0 A n
      rw [← hpre] at htk
      refine ⟨fun p => min (rec p) t, fun p => ?_, fun i j => ?_⟩
      · rw [List.append_assoc, List.take_append, Nat.sub_eq_zero_of_le hn, List.take_zero,
          List.append_nil, htk, filter_preEvents, Nat.sub_zero, List.take_take,
          ← htakeA _ ((Nat.min_le_right _ _).trans (ht.trans hAlen.le))]
      · dsimp only
        simp only [Nat.min_def]
        split_ifs <;> omega
    · have hpre_take : (pre ++ post ++ D).take n =
          pre ++ (post ++ D).take (n - pre.length) := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le hn.le]
      rcases le_or_gt (n - pre.length) post.length with hn' | hn'
      · obtain ⟨t, ht, htk⟩ := take_postEvents rec 0 A (n - pre.length)
        rw [← hpost] at htk
        have htA : t ≤ φ := ht.trans hAlen.le
        refine ⟨fun p => max (rec p) t, fun p => ?_, fun i j => ?_⟩
        · dsimp only
          rw [hpre_take, List.take_append, Nat.sub_eq_zero_of_le hn', List.take_zero,
            List.append_nil, htk, List.filter_append, hpre, filter_preEvents, filter_postEvents,
            Nat.sub_zero]
          rcases le_or_gt (rec p) t with hpt | hpt
          · have e₁ : A.take (rec p) = (A.take t).take (rec p) := by
              rw [List.take_take, Nat.min_eq_left hpt]
            rw [Nat.max_eq_right hpt, e₁, ← List.filter_append, List.take_append_drop,
              htakeA _ htA]
          · rw [Nat.max_eq_left hpt.le, List.drop_eq_nil_of_le (by simp; omega),
              List.filter_nil, List.append_nil, htakeA _ (hrec p)]
        · dsimp only
          simp only [Nat.max_def]
          split_ifs <;> omega
      · refine ⟨fun _ => φ + (n - pre.length - post.length), fun p => ?_, fun i j => Or.inl le_rfl⟩
        rw [hpre_take, List.take_append, List.take_of_length_le hn'.le, ← List.append_assoc,
          List.filter_append, hprojA, ← List.filter_append, hD, hA, ← List.take_add]
  have hcount : ∀ n c, (received c ((pre ++ post ++ D).take n)).length ≤
      (sys.initial.chan c).length + (sent c ((pre ++ post ++ D).take n)).length := by
    intro n c
    obtain ⟨g, hg, hgc⟩ := hcut n
    rw [show sys.initial.chan c = [] from rfl, List.length_nil, Nat.zero_add,
      ← received_filter (hev' n) c, hg (sys.tgt c), received_filter (hevt _) c,
      ← sent_filter (hev' n) c, hg (sys.src c), sent_filter (hevt _) c]
    exact hineq c (g (sys.tgt c)) (g (sys.src c)) (hgc (sys.src c) (sys.tgt c))
  obtain ⟨hv', -⟩ := mtr_of_filter_eq hseq hproc hcount
  -- the rearranged events up to `φ` lead to the same global state as `A`
  have hrunA : run sys.initial (pre ++ post) = run sys.initial A := by
    have hvA : sys.lts.MTr sys.initial A (run sys.initial A) := by
      rw [hA]
      exact mtr_take hseq φ
    refine (mtr_of_filter_eq hvA hprojA (fun n c => ?_)).2
    have h₁ : (pre ++ post ++ D).take (min n φ) = (pre ++ post).take n := by
      rw [List.take_append, Nat.sub_eq_zero_of_le (by rw [hlen]; exact Nat.min_le_right _ _),
        List.take_zero, List.append_nil, ← hlen, ← List.take_take, List.take_length]
    have := hcount (min n φ) c
    rwa [h₁] at this
  have hseq'take : ∀ x, φ ≤ x → (pre ++ post ++ D).take x = (pre ++ post) ++ D.take (x - φ) :=
    fun x hx => by rw [List.take_append, List.take_of_length_le (by omega), hlen]
  have hseqtake : ∀ x, φ ≤ x → seq.take x = A ++ D.take (x - φ) := fun x hx => by
    rw [← hseqA, List.take_append, List.take_of_length_le (by omega), hAlen]
  have htakeι : (pre ++ post ++ D).take ι = seq.take ι := by
    rw [List.append_assoc, hpre_split, List.append_assoc, List.take_left' hAι, htakeA ι hιφ]
  refine ⟨pre ++ post ++ D, hv', ?_, htakeι, ?_, ?_, ?_, pre.length, ?_, ?_, ?_⟩
  · rw [List.length_append, hlen, ← hAlen, ← List.length_append, hseqA]
  · rw [List.drop_left' hlen]
  · rw [List.take_left' hlen, hpre_split, List.append_assoc, List.drop_left' hAι, hpost_split]
    exact preEvents_append_postEvents_perm rec ι (A.drop ι)
  · rintro n (hn | hn)
    · have h₁ : (pre ++ post ++ D).take n = ((pre ++ post ++ D).take ι).take n := by
        rw [List.take_take, Nat.min_eq_left hn]
      have h₂ : seq.take n = (seq.take ι).take n := by
        rw [List.take_take, Nat.min_eq_left hn]
      rw [h₁, h₂, htakeι]
    · rw [hseq'take n hn, hseqtake n hn, run_append _ (pre ++ post), run_append _ A, hrunA]
  · rw [hpre_split, List.length_append, hAι]
    exact Nat.le_add_right _ _
  · rw [← hlen, List.length_append]
    exact Nat.le_add_right _ _
  · rw [List.append_assoc, List.take_left]
    have hvpre : sys.lts.MTr sys.initial pre (run sys.initial pre) :=
      (mtr_append_iff.mp (by rwa [List.append_assoc] at hv')).1
    have hevpre : ∀ e ∈ pre, e ∈ sys.events := mem_events_of_mtr hvpre
    refine GlobalState.ext ?_ ?_
    · funext p
      rw [run_state, hpre, filter_preEvents, Nat.sub_zero, htakeA _ (hrec p), ← run_state]
    · funext c
      have hs : sent c pre = sent c (seq.take (rec (sys.src c))) := by
        rw [← sent_filter hevpre c, hpre, filter_preEvents, Nat.sub_zero,
          htakeA _ (hrec _), sent_filter (hevt _) c]
      have hr : received c pre = received c (seq.take (rec (sys.tgt c))) := by
        rw [← received_filter hevpre c, hpre, filter_preEvents, Nat.sub_zero,
          htakeA _ (hrec _), received_filter (hevt _) c]
      rw [(run_chan hvpre c).2, hs, hr]
      congr 1
      have h₁ : received c (seq.take (mk c)) <+: sent c seq :=
        (hrecv_pre _ c).trans ((List.take_prefix _ _).filterMap _)
      have h₂ : sent c (seq.take (rec (sys.src c))) <+: sent c seq :=
        (List.take_prefix _ _).filterMap _
      simpa [System.initial] using
        ((List.prefix_of_prefix_length_le h₂ h₁ (hfifo c).ge).eq_of_length (hfifo c).symm)

theorem mtr_take_drop {S : GlobalState P C Q M} {l : List (Event P C Q M)}
    (h : sys.lts.MTr S l (run S l)) {a b : ℕ} (hab : a ≤ b) :
    sys.lts.MTr (run S (l.take a)) ((l.drop a).take (b - a)) (run S (l.take b)) := by
  have hl : l.take b = l.take a ++ (l.drop a).take (b - a) := by
    rw [← List.take_add, Nat.add_sub_cancel' hab]
  have hv := mtr_take h b
  rw [hl] at hv ⊢
  rw [run_append]
  exact (mtr_append_iff.mp hv).2

end Runs

end Cslib.Distributed.ChandyLamport
