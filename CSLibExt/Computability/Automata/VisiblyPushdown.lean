/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.PDAEquiv
public import Mathlib.Computability.DFA

import Mathlib.Data.Fintype.Option

/-!
# Visibly pushdown automata

A finite input alphabet is partitioned into calls, returns, and local letters. A call pushes one
ordinary stack symbol. A return removes one ordinary stack symbol, or reads the bottom marker
without changing an empty stack. A local transition has no access to the stack. A finite word
is accepted by a run from an initial state and the bottom marker to any final state,
regardless of the final stack contents.

## References

* R. Alur and P. Madhusudan, [Visibly pushdown languages](https://www.cis.upenn.edu/~alur/Stoc04.pdf#page=4),
  STOC 2004, August 2005 full version, §2.1, Definitions 1 and 2 and their examples.
-/

@[expose] public section

namespace Cslib.Automata.VisiblyPushdown

/-- The three mutually exclusive roles of a letter in a pushdown alphabet. -/
inductive Action where
  /-- A call pushes an ordinary symbol. -/
  | call
  /-- A return reads the stack top and pops it unless it is the bottom marker. -/
  | ret
  /-- A local action leaves the stack alone. -/
  | internal
  deriving DecidableEq

/-- A visibly pushdown automaton with a fixed input partition `kind`. The finite type `Γ`
contains only ordinary stack symbols; `none : Option Γ` denotes the separate bottom marker.
Initial and final states are sets, and a transition is enabled only in its letter's role. -/
structure VPA {A : Type} (kind : A → Action) (Q Γ : Type) where
  /-- The whole input alphabet is finite. -/
  finiteAlphabet : Finite A
  /-- The state space is finite. -/
  finiteStates : Finite Q
  /-- The ordinary stack alphabet is finite. -/
  finiteStackAlphabet : Finite Γ
  /-- The allowed initial states. -/
  initial : Finset Q
  /-- The accepting states. -/
  final : Finset Q
  /-- Possible next states and symbols pushed on a call. -/
  push : Q → A → Finset (Q × Γ)
  /-- Possible next states on a return, indexed by the top symbol or bottom marker. -/
  pop : Q → A → Option Γ → Finset Q
  /-- Possible next states on a local action, independent of the stack. -/
  localStep : Q → A → Finset Q

namespace VPA

variable {A Q Γ : Type} {kind : A → Action} {M : VPA kind Q Γ}

/-- The states and stacks of a VPA; only the symbols strictly above the bottom marker
are stored, in top-first order. -/
abbrev Config (Q Γ : Type) := Q × List Γ

/-- A step reading one letter. Calls push exactly one symbol, returns pop one symbol or read
bottom without popping, and local actions only change the state. No steps consume no input. -/
inductive Step (M : VPA kind Q Γ) : Config Q Γ → A → Config Q Γ → Prop where
  /-- A call may select a next state and a new ordinary stack symbol. -/
  | push {q r : Q} {a : A} {γ : Γ} {s : List Γ} (h : kind a = .call)
      (ht : (r, γ) ∈ M.push q a) : Step M (q, s) a (r, γ :: s)
  /-- A return on a nonempty stack removes the ordinary symbol it has read. -/
  | pop {q r : Q} {a : A} {γ : Γ} {s : List Γ} (h : kind a = .ret)
      (ht : r ∈ M.pop q a (some γ)) : Step M (q, γ :: s) a (r, s)
  /-- A return at bottom takes a transition without removing the marker. -/
  | bottom {q r : Q} {a : A} (h : kind a = .ret) (ht : r ∈ M.pop q a none) :
      Step M (q, []) a (r, [])
  /-- Local letters neither inspect nor modify the stack. -/
  | internal {q r : Q} {a : A} {s : List Γ} (h : kind a = .internal)
      (ht : r ∈ M.localStep q a) : Step M (q, s) a (r, s)

/-- A run on a word is a sequence of steps consuming its letters in order from the first
configuration to the second. The empty word admits the unchanged configuration. -/
inductive Run (M : VPA kind Q Γ) : List A → Config Q Γ → Config Q Γ → Prop where
  /-- A run on no input takes no steps. -/
  | nil (c : Config Q Γ) : Run M [] c c
  /-- Take the first letter's step and run on the rest of the word. -/
  | cons {a : A} {w : List A} {c d e : Config Q Γ} (h : M.Step c a d)
      (ht : Run M w d e) : Run M (a :: w) c e

/-- Running on the concatenation of two words is equivalent to running through some
intermediate configuration on the first word and then finishing on the second. -/
theorem run_append_iff {u v : List A} {c e : Config Q Γ} :
    M.Run (u ++ v) c e ↔ ∃ d, M.Run u c d ∧ M.Run v d e := by
  induction u generalizing c with
  | nil =>
    constructor
    · exact fun h => ⟨c, .nil c, h⟩
    · rintro ⟨d, hd, he⟩
      cases hd
      exact he
  | cons a u ih =>
    constructor
    · intro h
      cases h with
      | cons h₁ h₂ =>
        obtain ⟨s, hs, he⟩ := ih.mp h₂
        exact ⟨s, .cons h₁ hs, he⟩
    · rintro ⟨d, hd, he⟩
      cases hd with
      | cons h₁ h₂ => exact .cons h₁ (ih.mpr ⟨d, h₂, he⟩)

/-- The words with a run from some initial state above the bottom marker to some final
state. The final stack may contain ordinary symbols. -/
def language (M : VPA kind Q Γ) : Language A :=
  {w | ∃ q ∈ M.initial, ∃ r ∈ M.final, ∃ s, M.Run w (q, []) (r, s)}

/-- View a DFA over a finite alphabet as a VPA under any partition of its letters. The
state follows the DFA; calls push a dummy symbol and returns ignore which symbol they read. -/
noncomputable def ofDFA [Finite A] [Fintype Q] (kind : A → Action) (D : DFA A Q) :
    VPA kind Q Unit := by
  classical
  exact ⟨inferInstance, inferInstance, inferInstance, {D.start},
    Finset.univ.filter (fun q => q ∈ D.accept),
    fun q a => {(D.step q a, ())}, fun q a _ => {D.step q a}, fun q a => {D.step q a}⟩

private theorem ofDFA_step_state [Finite A] [Fintype Q] {D : DFA A Q}
    {a : A} {c d : Config Q Unit} (h : (ofDFA kind D).Step c a d) :
    d.1 = D.step c.1 a := by
  cases h with
  | push _ ht => exact congrArg Prod.fst (Finset.mem_singleton.mp ht)
  | pop _ ht | bottom _ ht | internal _ ht => exact Finset.mem_singleton.mp ht

private theorem ofDFA_run_state [Finite A] [Fintype Q] {D : DFA A Q}
    {w : List A} {c d : Config Q Unit} (h : (ofDFA kind D).Run w c d) :
    d.1 = D.evalFrom c.1 w := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [ih, ofDFA_step_state h]
    rfl

private theorem ofDFA_run_exists [Finite A] [Fintype Q] (D : DFA A Q)
    (w : List A) (q : Q) (s : List Unit) :
    ∃ t, (ofDFA kind D).Run w (q, s) (D.evalFrom q w, t) := by
  induction w generalizing q s with
  | nil => exact ⟨s, .nil _⟩
  | cons a w ih =>
    have step_exists : ∃ t, (ofDFA kind D).Step (q, s) a (D.step q a, t) := by
      cases hk : kind a with
      | call => exact ⟨() :: s, .push hk (Finset.mem_singleton_self _)⟩
      | ret =>
        cases s with
        | nil => exact ⟨[], .bottom hk (Finset.mem_singleton_self _)⟩
        | cons g gs => exact ⟨gs, .pop hk (Finset.mem_singleton_self _)⟩
      | internal => exact ⟨s, .internal hk (Finset.mem_singleton_self _)⟩
    obtain ⟨t, ht⟩ := step_exists
    obtain ⟨s', hw⟩ := ih (D.step q a) t
    exact ⟨s', .cons ht hw⟩

/-- The VPA obtained from a DFA accepts exactly the DFA's language, for every choice of the
call, return and local partition on the finite alphabet. -/
theorem language_ofDFA [Finite A] [Fintype Q] (D : DFA A Q) :
    (ofDFA kind D).language = D.accepts := by
  classical
  ext w
  constructor
  · rintro ⟨q, hq, r, hr, s, hw⟩
    have hq' : q = D.start := Finset.mem_singleton.mp hq
    subst q
    have hs := ofDFA_run_state hw
    change D.eval w ∈ D.accept
    rw [DFA.eval, ← hs]
    exact (Finset.mem_filter.mp hr).2
  · intro hw
    change D.eval w ∈ D.accept at hw
    obtain ⟨s, hs⟩ := ofDFA_run_exists (kind := kind) D w D.start []
    exact ⟨D.start, Finset.mem_singleton_self _, D.eval w,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, s, hs⟩

/-- Simulate a final-state VPA by an empty-stack PDA. The state `none` chooses an initial
VPA state without consuming input. States `some (some q)` simulate the VPA and preserve
the bottom marker. From a final state the PDA may enter `some none` and drain the stack,
without consuming any more letters. -/
noncomputable def toPDA (M : VPA kind Q Γ) : PDA A (Option (Option Q)) (Option Γ) := by
  classical
  exact ⟨fun
    | none, none, none => M.initial.image fun q => (some (some q), [none])
    | some none, none, _ => {(some none, [])}
    | some (some q), none, _ => if q ∈ M.final then {(some none, [])} else ∅
    | some (some q), some a, top =>
      match kind a with
      | .call => (M.push q a).image fun p => (some (some p.1), [some p.2, top])
      | .ret => (M.pop q a top).image fun r => (some (some r), if top.isNone then [none] else [])
      | .internal => (M.localStep q a).image fun r => (some (some r), [top])
    | _, _, _ => ∅, none, none⟩

private def stackCode (s : List Γ) : List (Option Γ) := s.map some ++ [none]

private def stackRest : List Γ → List (Option Γ)
  | [] => []
  | _ :: s => stackCode s

private theorem stackCode_cons (s : List Γ) : stackCode s = s.head? :: stackRest s := by
  cases s <;> rfl

private theorem consume_toPDA {c d : Config Q Γ} {a : A} (h : M.Step c a d) (w : List A) :
    M.toPDA.Step ⟨some (some c.1), a :: w, stackCode c.2⟩
      ⟨some (some d.1), w, stackCode d.2⟩ := by
  classical
  cases h with
  | @push q r a γ s hk ht =>
    rw [stackCode_cons s]
    have hh : (some (some r), [some γ, s.head?]) ∈ M.toPDA.step (some (some q)) (some a)
        s.head? := by
      simp only [toPDA, hk]
      exact Finset.mem_image.mpr ⟨(r, γ), ht, rfl⟩
    have hs := PDA.Step.consume (M := M.toPDA) (w := w) (s := stackRest s) hh
    change PDA.Step M.toPDA ⟨some (some q), a :: w, s.head? :: stackRest s⟩
      ⟨some (some r), w, some γ :: stackCode s⟩
    rw [stackCode_cons s]
    exact hs
  | @pop q r a γ s hk ht =>
    have hh : (some (some r), []) ∈ M.toPDA.step (some (some q)) (some a) (some γ) := by
      simp only [toPDA, hk]
      exact Finset.mem_image.mpr ⟨r, ht, rfl⟩
    exact PDA.Step.consume (M := M.toPDA) (w := w) (s := stackCode s) hh
  | @bottom q r a hk ht =>
    have hh : (some (some r), [none]) ∈ M.toPDA.step (some (some q)) (some a) none := by
      simp only [toPDA, hk]
      exact Finset.mem_image.mpr ⟨r, ht, rfl⟩
    exact PDA.Step.consume (M := M.toPDA) (w := w) (s := []) hh
  | @internal q r a s hk ht =>
    rw [stackCode_cons s]
    have hh : (some (some r), [s.head?]) ∈ M.toPDA.step (some (some q)) (some a)
        s.head? := by
      simp only [toPDA, hk]
      exact Finset.mem_image.mpr ⟨r, ht, rfl⟩
    exact PDA.Step.consume (M := M.toPDA) (w := w) (s := stackRest s) hh

private theorem run_toPDA {u : List A} {c d : Config Q Γ} (h : M.Run u c d) (v : List A) :
    M.toPDA.Derives ⟨some (some c.1), u ++ v, stackCode c.2⟩
      ⟨some (some d.1), v, stackCode d.2⟩ := by
  induction h with
  | nil => exact Relation.ReflTransGen.refl
  | cons h _ ih => exact Relation.ReflTransGen.head (consume_toPDA h _) ih

private theorem drain_to_empty (s : List (Option Γ)) :
    M.toPDA.Derives ⟨some none, [], s⟩ ⟨some none, [], []⟩ := by
  induction s with
  | nil => exact Relation.ReflTransGen.refl
  | cons γ s ih =>
    have h : (some none, []) ∈ M.toPDA.step (some none) none γ := by simp [toPDA]
    exact Relation.ReflTransGen.head (PDA.Step.epsilon (M := M.toPDA) h) ih

private theorem language_le_toPDA (M : VPA kind Q Γ) : M.language ≤ M.toPDA.accepts := by
  classical
  intro w hw
  obtain ⟨q, hq, r, hr, s, hrun⟩ := hw
  have hin : (some (some q), [none]) ∈ M.toPDA.step none none none :=
    Finset.mem_image.mpr ⟨q, hq, rfl⟩
  have h0 : M.toPDA.Step (M.toPDA.initConfig w) ⟨some (some q), w, stackCode []⟩ :=
    PDA.Step.epsilon (M := M.toPDA) hin
  have h1 : M.toPDA.Derives ⟨some (some q), w, stackCode []⟩
      ⟨some (some r), [], stackCode s⟩ := by simpa using run_toPDA hrun []
  have hout : (some none, []) ∈ M.toPDA.step (some (some r)) none s.head? := by
    simp [toPDA, hr]
  have h2 : M.toPDA.Step ⟨some (some r), [], stackCode s⟩ ⟨some none, [], stackRest s⟩ := by
    rw [stackCode_cons s]
    exact PDA.Step.epsilon (M := M.toPDA) hout
  exact ⟨some none, Relation.ReflTransGen.head h0
    (h1.trans (Relation.ReflTransGen.head h2 (drain_to_empty _)))⟩

private theorem live_step_cases {q : Q} {w : List A} {s : List Γ}
    {d : PDA.Config A (Option (Option Q)) (Option Γ)}
    (h : M.toPDA.Step ⟨some (some q), w, stackCode s⟩ d) :
    (∃ a v r t, w = a :: v ∧ M.Step (q, s) a (r, t) ∧
      d = ⟨some (some r), v, stackCode t⟩) ∨
    (q ∈ M.final ∧ d.state = some none ∧ d.input = w) := by
  classical
  rw [stackCode_cons s] at h
  cases h with
  | epsilon ht =>
    by_cases hq : q ∈ M.final
    · simp only [toPDA, ite_eq_left hq, Finset.mem_singleton, Prod.mk.injEq] at ht
      exact Or.inr ⟨hq, ht.1, rfl⟩
    · simp [toPDA, hq] at ht
  | @consume _ next a v _ _ pushed ht =>
    cases hk : kind a with
    | call =>
      simp only [toPDA, hk] at ht
      obtain ⟨⟨r, γ⟩, hr, hpair⟩ := Finset.mem_image.mp ht
      cases hpair
      exact Or.inl ⟨a, v, r, γ :: s, rfl, .push hk hr, by
        change _ = PDA.Config.mk _ _ (some γ :: stackCode s)
        rw [stackCode_cons s]
        rfl⟩
    | ret =>
      simp only [toPDA, hk] at ht
      cases s with
      | nil =>
        obtain ⟨r, hr, hpair⟩ := Finset.mem_image.mp ht
        cases hpair
        exact Or.inl ⟨a, v, r, [], rfl, .bottom hk hr, rfl⟩
      | cons γ s =>
        obtain ⟨r, hr, hpair⟩ := Finset.mem_image.mp ht
        cases hpair
        exact Or.inl ⟨a, v, r, s, rfl, .pop hk hr, rfl⟩
    | internal =>
      simp only [toPDA, hk] at ht
      obtain ⟨r, hr, hpair⟩ := Finset.mem_image.mp ht
      cases hpair
      exact Or.inl ⟨a, v, r, s, rfl, .internal hk hr, by rw [stackCode_cons s]; rfl⟩

private inductive Replay (M : VPA kind Q Γ) (w : List A) :
    PDA.Config A (Option (Option Q)) (Option Γ) → Prop where
  | boot : Replay M w (M.toPDA.initConfig w)
  | live {q r : Q} {u v : List A} {s : List Γ} (hw : w = u ++ v) (hq : q ∈ M.initial)
      (hr : M.Run u (q, []) (r, s)) : Replay M w ⟨some (some r), v, stackCode s⟩
  | drain {u v : List A} {s : List (Option Γ)} (hw : w = u ++ v) (hu : u ∈ M.language) :
      Replay M w ⟨some none, v, s⟩

private theorem replay_step {w : List A} {c d : PDA.Config A (Option (Option Q)) (Option Γ)}
    (hc : Replay M w c) (hd : M.toPDA.Step c d) : Replay M w d := by
  classical
  cases hc with
  | boot =>
    change PDA.Step M.toPDA ⟨none, w, [none]⟩ d at hd
    cases hd with
    | epsilon ht =>
      change (_, _) ∈ M.initial.image (fun q => (some (some q), [none])) at ht
      obtain ⟨r, hr, he⟩ := Finset.mem_image.mp ht
      cases he
      exact Replay.live (u := []) rfl hr (.nil _)
    | consume ht => simp [toPDA] at ht
  | @live q r u v s hw hq hr =>
    obtain ⟨a, v', r', t, hv, hstep, rfl⟩ | ⟨hfinal, hdState, hdInput⟩ :=
      live_step_cases hd
    · subst v
      exact Replay.live (u := u ++ [a]) (by simpa [List.append_assoc] using hw) hq
        (run_append_iff.mpr ⟨_, hr, .cons hstep (.nil _)⟩)
    · obtain ⟨state, input, stk⟩ := d
      change state = some none at hdState
      change input = v at hdInput
      subst state input
      exact Replay.drain hw ⟨q, hq, r, hfinal, s, hr⟩
  | @drain u v s hw hu =>
    cases hd with
    | epsilon ht =>
      simp only [toPDA, Finset.mem_singleton, Prod.mk.injEq] at ht
      obtain ⟨rfl, _⟩ := ht
      exact Replay.drain hw hu
    | consume ht => simp [toPDA] at ht

private theorem replay_derives {w : List A} {d : PDA.Config A (Option (Option Q)) (Option Γ)}
    (h : M.toPDA.Derives (M.toPDA.initConfig w) d) : Replay M w d := by
  induction h with
  | refl => exact .boot
  | tail _ last ih => exact replay_step ih last

/-- The translated empty-stack PDA accepts precisely the words accepted by the original
VPA by final state, including runs with nonempty final VPA stacks. -/
theorem toPDA_accepts (M : VPA kind Q Γ) : M.toPDA.accepts = M.language := by
  apply le_antisymm _ (language_le_toPDA M)
  intro w hw
  obtain ⟨r, hr⟩ := hw
  have finish {c : PDA.Config A (Option (Option Q)) (Option Γ)}
      (h : Replay M w c) (hi : c.input = []) (hs : c.stack = []) : w ∈ M.language := by
    cases h with
    | boot => simp [PDA.initConfig, toPDA] at hs
    | live => simp [stackCode] at hs
    | @drain u v s he hu =>
      change v = [] at hi
      subst v
      rw [List.append_nil] at he
      rw [he]
      exact hu
  change w ∈ M.language
  exact finish (replay_derives hr) rfl rfl

/-- A visibly pushdown automaton on a finite alphabet accepts a context-free language. -/
theorem language_isContextFree (M : VPA kind Q Γ) : M.language.IsContextFree := by
  classical
  let _ : Finite A := M.finiteAlphabet
  let _ : Finite Q := M.finiteStates
  let _ : Finite Γ := M.finiteStackAlphabet
  let _ : Fintype A := Fintype.ofFinite A
  rw [← toPDA_accepts]
  exact Cslib.Language.PDA.isContextFree_accepts (T₀ := (Finset.univ : Finset A)) (by simp)

private theorem step_nil_of_not_call {a : A} {c d : Config Q Γ} (hs : M.Step c a d)
    (hb : c.2 = []) (hc : kind a ≠ .call) : d.2 = [] := by
  cases hs with
  | push h _ => exact (hc h).elim
  | pop _ _ => cases hb
  | bottom _ _ => rfl
  | internal _ _ => exact hb

private theorem run_nil_of_no_calls {w : List A} {c d : Config Q Γ} (hr : M.Run w c d)
    (hb : c.2 = []) (hw : ∀ a ∈ w, kind a ≠ .call) : d.2 = [] := by
  induction hr with
  | nil => exact hb
  | cons hs _ ih =>
    apply ih (step_nil_of_not_call hs hb (hw _ List.mem_cons_self))
    exact fun a ha => hw a (List.mem_cons_of_mem _ ha)

private theorem step_restack_of_not_return {a : A} {c d : Config Q Γ} (hs : M.Step c a d)
    (ha : kind a ≠ .ret) (s : List Γ) : ∃ t, M.Step (c.1, s) a (d.1, t) := by
  cases hs with
  | push hc ht => exact ⟨_, .push hc ht⟩
  | pop hc _ | bottom hc _ => exact (ha hc).elim
  | internal hc ht => exact ⟨s, .internal hc ht⟩

private theorem run_restack_of_no_returns {w : List A} {c d : Config Q Γ} (hr : M.Run w c d)
    (hw : ∀ a ∈ w, kind a ≠ .ret) (s : List Γ) : ∃ t, M.Run w (c.1, s) (d.1, t) := by
  induction hr generalizing s with
  | nil => exact ⟨s, .nil _⟩
  | cons hs _ ih =>
    obtain ⟨s', hs'⟩ := step_restack_of_not_return hs (hw _ List.mem_cons_self) s
    obtain ⟨t, ht⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem _ ha)) s'
    exact ⟨t, .cons hs' ht⟩

-- At the cut between the two blocks the stack can matter only if the first block can push and
-- the second block can read what was pushed. Otherwise a repeated middle state allows splicing.
private theorem no_equal_blocks (M : VPA kind Q Γ) (a b : A)
    (hroles : kind a ≠ .call ∨ kind b ≠ .ret)
    (hyes : ∀ n, List.replicate n a ++ List.replicate n b ∈ M.language)
    (hno : ∀ n m, n ≠ m → List.replicate n a ++ List.replicate m b ∉ M.language) : False := by
  classical
  let _ : Finite Q := M.finiteStates
  let _ : Fintype Q := Fintype.ofFinite Q
  have witness (n : ℕ) : ∃ p : Q, ∃ q ∈ M.initial, ∃ r ∈ M.final, ∃ s t,
      M.Run (List.replicate n a) (q, []) (p, s) ∧ M.Run (List.replicate n b) (p, s) (r, t) := by
    obtain ⟨q, hq, r, hr, t, h⟩ := hyes n
    obtain ⟨⟨p, s⟩, hp, hs⟩ := run_append_iff.mp h
    exact ⟨p, q, hq, r, hr, s, t, hp, hs⟩
  let middle (n : ℕ) : Q := Classical.choose (witness n)
  have same : ∃ n m, n ≠ m ∧ middle n = middle m := by
    by_contra! hn
    let f : Fin (Fintype.card Q + 1) → Q := fun i => middle i.val
    have hf : Function.Injective f := by
      intro i j hh
      apply Fin.ext
      by_contra hij
      exact hn _ _ hij hh
    have hc := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at hc
    omega
  obtain ⟨n, m, hnm, hmid⟩ := same
  obtain ⟨qn, hqn, rn, hrn, sn, tn, han, hbn⟩ := Classical.choose_spec (witness n)
  obtain ⟨qm, hqm, rm, hrm, sm, tm, ham, hbm⟩ := Classical.choose_spec (witness m)
  change M.Run (List.replicate n a) (qn, []) (middle n, sn) at han
  change M.Run (List.replicate m a) (qm, []) (middle m, sm) at ham
  change M.Run (List.replicate m b) (middle m, sm) (rm, tm) at hbm
  have hjoin : ∃ t, M.Run (List.replicate m b) (middle n, sn) (rm, t) := by
    rcases hroles with hpush | hpop
    · have hn' : sn = [] := run_nil_of_no_calls han rfl (fun x hx => by
        rw [List.eq_of_mem_replicate hx]; exact hpush)
      have hm' : sm = [] := run_nil_of_no_calls ham rfl (fun x hx => by
        rw [List.eq_of_mem_replicate hx]; exact hpush)
      exact ⟨tm, by simpa only [hmid, hn', hm'] using hbm⟩
    · have hm' := run_restack_of_no_returns hbm (fun x hx => by
        rw [List.eq_of_mem_replicate hx]; exact hpop) sn
      simpa only [hmid] using hm'
  obtain ⟨t, htm⟩ := hjoin
  exact hno n m hnm ⟨qn, hqn, rm, hrm, t, run_append_iff.mpr ⟨_, han, htm⟩⟩

end VPA

/-- A visibly pushdown language with respect to a given input partition is the language
accepted by some finite VPA with that partition. -/
def IsVisiblyPushdown {A : Type} (kind : A → Action) (L : Language A) : Prop :=
  ∃ (Q Γ : Type) (M : VPA kind Q Γ), M.language = L

/-- Every regular language over a finite alphabet is visibly pushdown for every partition
of that alphabet into calls, returns and local actions. -/
theorem isVisiblyPushdown_of_isRegular {A : Type} [Finite A] {L : Language A}
    (kind : A → Action) (h : L.IsRegular) : IsVisiblyPushdown kind L := by
  obtain ⟨Q, i, D, hD⟩ := h
  let _ : Fintype Q := i
  exact ⟨Q, Unit, VPA.ofDFA kind D, (VPA.language_ofDFA D).trans hD⟩

/-- With `false` as a call and `true` as a return, all Boolean letters have a stack role. -/
def callReturnPartition : Bool → Action
  | false => .call
  | true => .ret

/-- **Matched blocks.** The Boolean words consisting of `n` copies of `false` followed by
`n` copies of `true`, for any natural number `n`. This includes the empty word. -/
def matchedBlocks : Language Bool :=
  {w | ∃ n, w = List.replicate n false ++ List.replicate n true}

/-- **Reversed blocks.** The Boolean words consisting of `n` copies of `true` followed by
`n` copies of `false`, for any natural number `n`. This includes the empty word. -/
def reversedBlocks : Language Bool :=
  {w | ∃ n, w = List.replicate n true ++ List.replicate n false}

/-- The Boolean words in which the number of `false` letters equals the number of `true` letters. -/
def equalLetterCounts : Language Bool := {w | w.count false = w.count true}

private theorem equalCounts_blocks (a b : Bool) (hab : a ≠ b) (n m : ℕ) :
    List.replicate n a ++ List.replicate m b ∈ equalLetterCounts ↔ n = m := by
  change (List.replicate n a ++ List.replicate m b).count false =
    (List.replicate n a ++ List.replicate m b).count true ↔ n = m
  cases a <;> cases b <;> simp_all [List.count_replicate, eq_comm]

/-- Blocks of returns followed by equally many calls do not form a visibly pushdown
language under the partition that designates those two letter roles. -/
theorem not_visiblyPushdown_reversedBlocks :
    ¬IsVisiblyPushdown callReturnPartition reversedBlocks := by
  rintro ⟨Q, Γ, M, hM⟩
  apply VPA.no_equal_blocks M true false (Or.inl (by decide))
  · intro n
    rw [hM]
    exact ⟨n, rfl⟩
  · intro n m hnm h
    rw [hM] at h
    obtain ⟨k, hk⟩ := h
    apply hnm
    apply (equalCounts_blocks true false (by decide) n m).mp
    rw [hk]
    exact (equalCounts_blocks true false (by decide) k k).mpr rfl

/-- The language of Boolean words with equal counts of the two letters is not visibly
pushdown under any partition of those letters into calls, returns and local actions. -/
theorem not_visiblyPushdown_equalLetterCounts (kind : Bool → Action) :
    ¬IsVisiblyPushdown kind equalLetterCounts := by
  rintro ⟨Q, Γ, M, hM⟩
  have forbidden (a b : Bool) (hab : a ≠ b) (hroles : kind a ≠ .call ∨ kind b ≠ .ret) : False := by
    apply VPA.no_equal_blocks M a b hroles
    · intro n
      rw [hM]
      exact (equalCounts_blocks a b hab n n).mpr rfl
    · intro n m hnm
      rw [hM, equalCounts_blocks a b hab n m]
      exact hnm
  by_cases hcall : kind false = .call
  · by_cases hret : kind true = .ret
    · exact forbidden true false (by decide) (Or.inl (by rw [hret]; decide))
    · exact forbidden false true (by decide) (Or.inr hret)
  · exact forbidden false true (by decide) (Or.inl hcall)

/-- Recognize matched call and return blocks with a marker on the first push. State `0`
is the initial accepting state, `1` is the call phase, `2` is the return phase, and `3`
accepts just after the marked symbol has been popped. -/
def matchedBlockVPA : VPA callReturnPartition (Fin 4) Bool where
  finiteAlphabet := inferInstance
  finiteStates := inferInstance
  finiteStackAlphabet := inferInstance
  initial := {0}
  final := {0, 3}
  push q _ := if q = 0 then {(1, true)} else if q = 1 then {(1, false)} else ∅
  pop q _ top :=
    if q = 1 ∨ q = 2 then
      match top with
      | none => ∅
      | some marked => {if marked then 3 else 2}
    else ∅
  localStep _ _ := ∅

private theorem matched_step_false {q : Fin 4} {s : List Bool} {d : VPA.Config (Fin 4) Bool} :
    matchedBlockVPA.Step (q, s) false d ↔
      (q = 0 ∧ d = (1, true :: s)) ∨ (q = 1 ∧ d = (1, false :: s)) := by
  constructor
  · intro h
    cases h with
    | push _ ht =>
      by_cases h0 : q = 0
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp (by simpa [matchedBlockVPA, h0]
          using ht))
        exact Or.inl ⟨h0, rfl⟩
      · by_cases h1 : q = 1
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp (by
            simpa [matchedBlockVPA, h0, h1] using ht))
          exact Or.inr ⟨h1, rfl⟩
        · simp [matchedBlockVPA, h0, h1] at ht
    | pop hc _ | bottom hc _ | internal hc _ => cases hc
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .push rfl (by decide)
    · exact .push rfl (by decide)

private theorem matched_step_true {q : Fin 4} {s : List Bool} {d : VPA.Config (Fin 4) Bool} :
    matchedBlockVPA.Step (q, s) true d ↔ ∃ g t,
      s = g :: t ∧ (q = 1 ∨ q = 2) ∧ d = (if g then 3 else 2, t) := by
  constructor
  · intro hs
    cases hs with
    | @pop _ r _ g t _ ht =>
      have hq : q = 1 ∨ q = 2 := by
        by_contra h
        simp [matchedBlockVPA, h] at ht
      have hr : r = if g then 3 else 2 := Finset.mem_singleton.mp (by
        simpa only [matchedBlockVPA, ite_eq_left hq] using ht)
      exact ⟨g, t, rfl, hq, by rw [hr]⟩
    | bottom _ ht => simp [matchedBlockVPA] at ht
    | push hc _ | internal hc _ => cases hc
  · rintro ⟨g, t, rfl, hq, rfl⟩
    exact .pop rfl (by simp [matchedBlockVPA, hq])

private inductive MatchedPrefix : List Bool → VPA.Config (Fin 4) Bool → Prop where
  | start : MatchedPrefix [] (0, [])
  | calls (j : ℕ) : MatchedPrefix (List.replicate (j + 1) false)
      (1, List.replicate j false ++ [true])
  | returns (j n : ℕ) :
      MatchedPrefix (List.replicate (j + n + 1) false ++ List.replicate n true)
        (2, List.replicate j false ++ [true])
  | done (n : ℕ) : MatchedPrefix (List.replicate n false ++ List.replicate n true) (3, [])

private theorem matched_prefix_step {w : List Bool} {c d : VPA.Config (Fin 4) Bool} {a : Bool}
    (hp : MatchedPrefix w c) (hs : matchedBlockVPA.Step c a d) : MatchedPrefix (w ++ [a]) d := by
  cases hp with
  | start =>
    cases a with
    | false =>
      rcases matched_step_false.mp hs with ⟨_, rfl⟩ | ⟨h, _⟩
      · exact .calls 0
      · exact (by decide : (0 : Fin 4) ≠ 1) h |>.elim
    | true =>
      obtain ⟨_, _, h, _, _⟩ := matched_step_true.mp hs
      cases h
  | calls j =>
    cases a with
    | false =>
      rcases matched_step_false.mp hs with ⟨h, _⟩ | ⟨_, rfl⟩
      · exact (by decide : (1 : Fin 4) ≠ 0) h |>.elim
      · rw [← List.replicate_succ']
        exact .calls (j + 1)
    | true =>
      obtain ⟨g, t, h, _, rfl⟩ := matched_step_true.mp hs
      cases j with
      | zero =>
        change [true] = g :: t at h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact .done 1
      | succ j =>
        change false :: (List.replicate j false ++ [true]) = g :: t at h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact .returns j 1
  | returns j n =>
    cases a with
    | false =>
      rcases matched_step_false.mp hs with ⟨h, _⟩ | ⟨h, _⟩
      · exact (by decide : (2 : Fin 4) ≠ 0) h |>.elim
      · exact (by decide : (2 : Fin 4) ≠ 1) h |>.elim
    | true =>
      obtain ⟨g, t, h, _, rfl⟩ := matched_step_true.mp hs
      rw [List.append_assoc, ← List.replicate_succ']
      cases j with
      | zero =>
        change [true] = g :: t at h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        simpa only [Nat.zero_add, ite_true] using MatchedPrefix.done (n + 1)
      | succ j =>
        change false :: (List.replicate j false ++ [true]) = g :: t at h
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        have hn : j + 1 + n + 1 = j + (n + 1) + 1 := by omega
        rw [hn]
        exact .returns j (n + 1)
  | done n =>
    cases a with
    | false =>
      rcases matched_step_false.mp hs with ⟨h, _⟩ | ⟨h, _⟩
      · exact (by decide : (3 : Fin 4) ≠ 0) h |>.elim
      · exact (by decide : (3 : Fin 4) ≠ 1) h |>.elim
    | true =>
      obtain ⟨_, _, h, _, _⟩ := matched_step_true.mp hs
      cases h

private theorem matched_prefix_run {u w : List Bool} {c d : VPA.Config (Fin 4) Bool}
    (hp : MatchedPrefix u c) (hr : matchedBlockVPA.Run w c d) : MatchedPrefix (u ++ w) d := by
  induction hr generalizing u with
  | nil => simpa only [List.append_nil] using hp
  | cons hs _ ih =>
    have hx := ih (matched_prefix_step hp hs)
    simpa only [List.append_assoc, List.singleton_append] using hx

private theorem matched_calls (j : ℕ) :
    matchedBlockVPA.Run (List.replicate (j + 1) false) (0, [])
      (1, List.replicate j false ++ [true]) := by
  induction j with
  | zero => exact .cons (matched_step_false.mpr (Or.inl ⟨rfl, rfl⟩)) (.nil _)
  | succ j ih =>
    rw [List.replicate_succ']
    exact VPA.run_append_iff.mpr ⟨_, ih,
      .cons (matched_step_false.mpr (Or.inr ⟨rfl, rfl⟩)) (.nil _)⟩

private theorem matched_returns (j : ℕ) (q : Fin 4) (hq : q = 1 ∨ q = 2) :
    matchedBlockVPA.Run (List.replicate (j + 1) true)
      (q, List.replicate j false ++ [true]) (3, []) := by
  induction j generalizing q with
  | zero => exact .cons (matched_step_true.mpr ⟨true, [], rfl, hq, rfl⟩) (.nil _)
  | succ j ih =>
    rw [List.replicate_succ]
    exact .cons (matched_step_true.mpr ⟨false, _, rfl, hq, rfl⟩) (ih 2 (Or.inr rfl))

/-- The marked-stack automaton accepts exactly the words with a block of calls followed by
an equally long block of returns. The empty word is accepted. -/
theorem matchedBlockVPA_language : matchedBlockVPA.language = matchedBlocks := by
  ext w
  constructor
  · rintro ⟨q, hq, r, hr, s, h⟩
    have hq' : q = 0 := Finset.mem_singleton.mp hq
    subst q
    have hh : MatchedPrefix w (r, s) := matched_prefix_run (u := []) .start h
    cases hh with
    | start => exact ⟨0, rfl⟩
    | calls => exact ((by decide : (1 : Fin 4) ∉ matchedBlockVPA.final) hr).elim
    | returns => exact ((by decide : (2 : Fin 4) ∉ matchedBlockVPA.final) hr).elim
    | done n => exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    cases n with
    | zero => exact ⟨0, by decide, 0, by decide, [], .nil _⟩
    | succ n => exact ⟨0, by decide, 3, by decide, [],
        VPA.run_append_iff.mpr ⟨_, matched_calls n, matched_returns n 1 (Or.inl rfl)⟩⟩

/-- **Matched blocks are visibly pushdown.** The Boolean words `false^n true^n` for natural
numbers `n` form a visibly pushdown language when `false` is a call and `true` is a return. -/
theorem isVisiblyPushdown_matchedBlocks : IsVisiblyPushdown callReturnPartition matchedBlocks :=
  ⟨Fin 4, Bool, matchedBlockVPA, matchedBlockVPA_language⟩

-- An ordinary PDA can cancel unlike letters, unlike a VPA whose direction is fixed by the letter.
private def cancelPush (a : Bool) : Option Bool → List (Option Bool)
  | none => [some a, none]
  | some b => if a = b then [some b, some b] else []

private def cancelPDA : PDA Bool Unit (Option Bool) where
  start := ()
  startStack := none
  step _ opt top :=
    match opt, top with
    | some a, top => {((), cancelPush a top)}
    | none, none => {((), [])}
    | none, some _ => ∅

private def wordBalance (w : List Bool) : ℤ := (w.count false : ℤ) - w.count true

private def stackBalance (s : List (Option Bool)) : ℤ :=
  (s.count (some false) : ℤ) - s.count (some true)

private theorem wordBalance_append (u v : List Bool) :
    wordBalance (u ++ v) = wordBalance u + wordBalance v := by
  simp only [wordBalance, List.count_append, Int.natCast_add]
  omega

private theorem stackBalance_append (u v : List (Option Bool)) :
    stackBalance (u ++ v) = stackBalance u + stackBalance v := by
  simp only [stackBalance, List.count_append, Int.natCast_add]
  omega

private theorem cancelPush_balance (a : Bool) (top : Option Bool) :
    stackBalance (cancelPush a top) = stackBalance [top] + wordBalance [a] := by
  cases a <;> cases top with
  | none => decide +kernel
  | some b => cases b <;> decide +kernel

private theorem cancel_step_balance {c d : PDA.Config Bool Unit (Option Bool)}
    (h : cancelPDA.Step c d) :
    stackBalance c.stack + wordBalance c.input = stackBalance d.stack + wordBalance d.input := by
  cases h with
  | @epsilon q r w γ s pushed hh =>
    cases γ with
    | none =>
      have he : pushed = [] := congrArg Prod.snd (Finset.mem_singleton.mp hh)
      subst pushed
      change stackBalance ([none] ++ s) + wordBalance w = stackBalance s + wordBalance w
      rw [stackBalance_append]
      have hz : stackBalance [none] = 0 := by decide
      omega
    | some b => simp [cancelPDA] at hh
  | @consume q r a w γ s pushed hh =>
    have he : pushed = cancelPush a γ := congrArg Prod.snd (Finset.mem_singleton.mp hh)
    subst pushed
    change stackBalance ([γ] ++ s) + wordBalance ([a] ++ w) =
      stackBalance (cancelPush a γ ++ s) + wordBalance w
    rw [stackBalance_append, wordBalance_append, stackBalance_append, cancelPush_balance]
    omega

private theorem cancel_derives_balance {c d : PDA.Config Bool Unit (Option Bool)}
    (h : cancelPDA.Derives c d) :
    stackBalance c.stack + wordBalance c.input = stackBalance d.stack + wordBalance d.input := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (cancel_step_balance h)

private def cancelLetter (s : List Bool) (a : Bool) : List Bool :=
  match s with
  | [] => [a]
  | b :: t => if a = b then b :: b :: t else t

private theorem cancelLetter_consumed (a : Bool) (s w : List Bool) :
    cancelPDA.Step ⟨(), a :: w, VPA.stackCode s⟩
      ⟨(), w, VPA.stackCode (cancelLetter s a)⟩ := by
  cases s with
  | nil => exact PDA.Step.consume (M := cancelPDA) (Finset.mem_singleton_self _)
  | cons b s =>
    by_cases hab : a = b
    · have h : ((), [some b, some b]) ∈ cancelPDA.step () (some a) (some b) :=
        by simp [cancelPDA, cancelPush, hab]
      rw [cancelLetter, ite_eq_left hab]
      exact PDA.Step.consume (M := cancelPDA) (s := VPA.stackCode s) h
    · have h : ((), []) ∈ cancelPDA.step () (some a) (some b) :=
        by simp [cancelPDA, cancelPush, hab]
      rw [cancelLetter, ite_eq_right hab]
      exact PDA.Step.consume (M := cancelPDA) (s := VPA.stackCode s) h

private theorem cancel_read (w s : List Bool) :
    cancelPDA.Derives ⟨(), w, VPA.stackCode s⟩
      ⟨(), [], VPA.stackCode (w.foldl cancelLetter s)⟩ := by
  induction w generalizing s with
  | nil => exact Relation.ReflTransGen.refl
  | cons a w ih => exact Relation.ReflTransGen.head (cancelLetter_consumed a s w) (ih _)

private def OneColor (s : List Bool) : Prop := ∃ a : Bool, ∀ b ∈ s, b = a

private theorem cancel_oneColor {s : List Bool} (h : OneColor s) (a : Bool) :
    OneColor (cancelLetter s a) := by
  obtain ⟨color, hc⟩ := h
  cases s with
  | nil => exact ⟨a, fun b hb => List.mem_singleton.mp hb⟩
  | cons b s =>
    by_cases he : a = b
    · rw [cancelLetter, ite_eq_left he]
      refine ⟨color, fun y hy => ?_⟩
      exact (List.mem_cons.mp hy).elim
        (fun hy' => hy' ▸ hc b List.mem_cons_self) (hc y)
    · rw [cancelLetter, ite_eq_right he]
      exact ⟨color, fun y hy => hc y (List.mem_cons_of_mem _ hy)⟩

private theorem cancel_stack_oneColor (w s : List Bool) (hs : OneColor s) :
    OneColor (w.foldl cancelLetter s) := by
  induction w generalizing s with
  | nil => exact hs
  | cons a w ih => exact ih _ (cancel_oneColor hs a)

private theorem oneColor_stack_zero {s : List Bool} (h : OneColor s)
    (hb : stackBalance (VPA.stackCode s) = 0) : s = [] := by
  obtain ⟨a, ha⟩ := h
  have he : s = List.replicate s.length a := List.eq_replicate_length.mpr ha
  have hc := congrArg (VPA.stackCode (Γ := Bool)) he
  rw [hc, VPA.stackCode, List.map_replicate, stackBalance_append] at hb
  have hbottom : stackBalance [none] = 0 := by decide
  rw [hbottom, add_zero] at hb
  have count_other (x y : Option Bool) (hxy : x ≠ y) :
      (List.replicate s.length y).count x = 0 :=
    List.count_eq_zero_of_not_mem fun hmem => hxy (List.eq_of_mem_replicate hmem)
  apply List.length_eq_zero_iff.mp
  cases a with
  | false =>
    unfold stackBalance at hb
    rw [List.count_replicate_self, count_other (some true) (some false) (by decide)] at hb
    omega
  | true =>
    unfold stackBalance at hb
    rw [List.count_replicate_self, count_other (some false) (some true) (by decide)] at hb
    omega

private theorem cancelPDA_accepts : cancelPDA.accepts = equalLetterCounts := by
  ext w
  constructor
  · rintro ⟨q, hq⟩
    have h := cancel_derives_balance hq
    change stackBalance [none] + wordBalance w = stackBalance [] + wordBalance [] at h
    change w.count false = w.count true
    simp [stackBalance, wordBalance] at h
    omega
  · intro hw
    change w.count false = w.count true at hw
    let s := w.foldl cancelLetter []
    have hs := cancel_read w []
    have h := cancel_derives_balance hs
    change stackBalance [none] + wordBalance w =
      stackBalance (VPA.stackCode s) + wordBalance [] at h
    have hz : stackBalance (VPA.stackCode s) = 0 := by
      simp [stackBalance, wordBalance, hw] at h
      exact h.symm
    have he : s = [] := oneColor_stack_zero
      (cancel_stack_oneColor w [] ⟨false, by simp⟩) hz
    change cancelPDA.Derives (cancelPDA.initConfig w) ⟨(), [], VPA.stackCode s⟩ at hs
    rw [he] at hs
    have hfinish : cancelPDA.Step ⟨(), [], VPA.stackCode []⟩ ⟨(), [], []⟩ := by
      change cancelPDA.Step ⟨(), [], [none]⟩ ⟨(), [], []⟩
      exact PDA.Step.epsilon (M := cancelPDA) (γ := none) (s := []) (pushed := [])
        (Finset.mem_singleton_self _)
    exact ⟨(), Relation.ReflTransGen.tail hs hfinish⟩

/-- The language of Boolean words with equal letter counts is context-free. A pushdown
machine cancels unlike letters and empties its bottom marker only when all counts cancel. -/
theorem equalLetterCounts_isContextFree : equalLetterCounts.IsContextFree := by
  rw [← cancelPDA_accepts]
  exact Cslib.Language.PDA.isContextFree_accepts (T₀ := (Finset.univ : Finset Bool)) (by simp)

end Cslib.Automata.VisiblyPushdown
