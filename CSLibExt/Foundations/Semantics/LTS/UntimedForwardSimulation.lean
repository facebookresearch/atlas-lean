/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.LTS.UntimedAutomaton
public import Cslib.Foundations.Semantics.LTS.OmegaExecution

/-!
# Forward simulations of untimed automata

A forward simulation from an untimed automaton `A` to an untimed automaton `B` relates the
states of `A` to those of `B` so that every start state of `A` is related to a start state of
`B`, and every step of `A` from a state related to a state `u'` of `B` is matched by a move of
`B` from `u'` with the same visible action, ending in a related state. A refinement is a
function with the corresponding properties. Forward simulations are sound for trace inclusion:
if there is one from `A` to `B`, every finite or infinite trace of `A` is a trace of `B`.

## Main definitions

* `UntimedAutomaton.IsRefinement A B r`: `r` is a refinement from `A` to `B`.
* `UntimedAutomaton.IsForwardSimulation A B f`: `f` is a forward simulation from `A` to `B`.
* `UntimedAutomaton.ForwardSimLE A B`: there is a forward simulation from `A` to `B`.

## Main statements

* `UntimedAutomaton.traceLE_of_forwardSimLE`: a forward simulation from `A` to `B` gives trace
  inclusion `A.TraceLE B`; the relation `ForwardSimLE` is reflexive and transitive; every
  refinement is a forward simulation.

## Implementation notes

An infinite trace of `A` is the trace of an infinite execution with infinitely many external
actions. The proof cuts the execution after each external action into finite fragments, each
with exactly one external action, matches each fragment by a move of `B` with that action, and
concatenates finite executions of `B` for these moves with
`Cslib.LTS.OmegaExecution.flatten_mTr`. Each of them has at least one step, as it has an
external action, so the concatenation is infinite.

## References

* [N. Lynch and F. Vaandrager, *Forward and backward simulations, Part I: Untimed systems*
  (§3.1; §3.2, Propositions 3.7 and 3.9, Lemma 3.8, Theorem 3.10)][lynch1994forward]
* [N. Lynch and F. Vaandrager, *Forward and backward simulations, Part I: Untimed systems*,
  Information and Computation 121 (1995), 214–233 (not read)][lynch1995forwardIC]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.LTS.UntimedAutomaton

variable {State State' State'' Action : Type*}

/-- **Refinement.** Let $A$ and $B$ be untimed automata over the same set of external actions: each
has a set of states, a nonempty set of start states and a set of steps $s' \xrightarrow{a} s$, each
labelled by an external action or by the internal action $\tau$; their sets of states may differ.
For a finite word $\beta$ of external actions, a move $u' \overset{\beta}{\Longrightarrow}_B u$ of
$B$ is a finite sequence of steps of $B$ from $u'$ to $u$, possibly empty, whose labels, with every
$\tau$ deleted, form $\beta$; for an action $a$, $\hat a$ is the word $a$ when $a$ is external and
the empty word when $a = \tau$. A function $r$ from the states of $A$ to the states of $B$ is a
refinement from $A$ to $B$ when $r(s)$ is a start state of $B$ for every start state $s$ of $A$, and
$r(s') \overset{\hat a}{\Longrightarrow}_B r(s)$ for every step $s' \xrightarrow{a}_A s$ of $A$.

Source: [N. Lynch and F. Vaandrager, *Forward and backward simulations, Part I: Untimed systems*
(§2.1; §3.1)][lynch1994forward]. -/
def IsRefinement (A : UntimedAutomaton State Action) (B : UntimedAutomaton State' Action)
    (r : State → State') : Prop :=
  (∀ s ∈ A.start, r s ∈ B.start) ∧ ∀ s' a s, A.Tr s' a s → B.Move (r s') a.toList (r s)

/-- **Forward simulation.** Let $A$ and $B$ be untimed automata over the same set of external
actions: each has a set of states, a nonempty set of start states and a set of steps
$s' \xrightarrow{a} s$, each labelled by an external action or by the internal action $\tau$; their
sets of states may differ. For a finite word $\beta$ of external actions, a move
$u' \overset{\beta}{\Longrightarrow}_B u$ of $B$ is a finite sequence of steps of $B$ from $u'$ to
$u$, possibly empty, whose labels, with every $\tau$ deleted, form $\beta$; for an action $a$,
$\hat a$ is the word $a$ when $a$ is external and the empty word when $a = \tau$. A relation $f$
between the states of $A$ and the states of $B$ is a forward simulation from $A$ to $B$ when every
start state of $A$ is related by $f$ to some start state of $B$, and, for every step
$s' \xrightarrow{a}_A s$ of $A$ and every state $u'$ of $B$ related to $s'$, there is a state $u$ of
$B$ related to $s$ with a move $u' \overset{\hat a}{\Longrightarrow}_B u$.

Source: [N. Lynch and F. Vaandrager, *Forward and backward simulations, Part I: Untimed systems*
(§2.1; §3.2)][lynch1994forward]. -/
def IsForwardSimulation (A : UntimedAutomaton State Action) (B : UntimedAutomaton State' Action)
    (f : State → State' → Prop) : Prop :=
  (∀ s ∈ A.start, ∃ u ∈ B.start, f s u) ∧
    ∀ s' a s, A.Tr s' a s → ∀ u', f s' u' → ∃ u, f s u ∧ B.Move u' a.toList u

/-- **Forward simulation preorder.** Let $A$ and $B$ be untimed automata over the same set of
external actions: each has a set of states, a nonempty set of start states and a set of steps
$s' \xrightarrow{a} s$, each labelled by an external action or by the internal action $\tau$; their
sets of states may differ. For a finite word $\beta$ of external actions, a move
$u' \overset{\beta}{\Longrightarrow}_B u$ of $B$ is a finite sequence of steps of $B$ from $u'$ to
$u$, possibly empty, whose labels, with every $\tau$ deleted, form $\beta$; for an action $a$,
$\hat a$ is the word $a$ when $a$ is external and the empty word when $a = \tau$. Then $A \le_F B$
when there is a forward simulation from $A$ to $B$: a relation $f$ between the states of $A$ and the
states of $B$ such that every start state of $A$ is related to some start state of $B$, and, for
every step $s' \xrightarrow{a}_A s$ of $A$ and every state $u'$ of $B$ related to $s'$, some state
$u$ of $B$ related to $s$ has a move $u' \overset{\hat a}{\Longrightarrow}_B u$.

Source: [N. Lynch and F. Vaandrager, *Forward and backward simulations, Part I: Untimed systems*
(§2.1; §3.2)][lynch1994forward]. -/
def ForwardSimLE (A : UntimedAutomaton State Action) (B : UntimedAutomaton State' Action) :
    Prop :=
  ∃ f : State → State' → Prop, A.IsForwardSimulation B f

section

variable {A : UntimedAutomaton State Action} {B : UntimedAutomaton State' Action}

-- A step is a move along its visible action.
private theorem move_of_tr {s t : State} {a : Option Action} (h : A.Tr s a t) :
    A.Move s a.toList t :=
  A.move_iff_exists_mTr.2 ⟨[a], List.reduceOption_singleton a, LTS.MTr.single _ h⟩

-- Moves compose.
private theorem move_append {s t w : State} {β γ : List Action} (h₁ : A.Move s β t)
    (h₂ : A.Move t γ w) : A.Move s (β ++ γ) w := by
  obtain ⟨l₁, rfl, m₁⟩ := A.move_iff_exists_mTr.1 h₁
  obtain ⟨l₂, rfl, m₂⟩ := A.move_iff_exists_mTr.1 h₂
  exact A.move_iff_exists_mTr.2 ⟨l₁ ++ l₂, List.reduceOption_append l₁ l₂, LTS.MTr.comp _ m₁ m₂⟩

-- Lynch and Vaandrager, Lemma 3.8, for finite fragments: a fragment of `A` that starts at a state
-- related to `u` is matched by a move of `B` from `u` along its visible word, ending in a state
-- related to the end of the fragment.
private theorem exists_move_of_mTr {f : State → State' → Prop} (hf : A.IsForwardSimulation B f)
    {s t : State} {labels : List (Option Action)} (h : A.toLTS.MTr s labels t) {u : State'}
    (hu : f s u) : ∃ v, f t v ∧ B.Move u labels.reduceOption v := by
  induction h generalizing u with
  | refl => exact ⟨u, hu, B.move_iff_exists_mTr.2 ⟨[], rfl, .refl⟩⟩
  | @stepL s₁ a s₂ μs s₃ htr _ ih =>
    obtain ⟨u₂, hu₂, hm₁⟩ := hf.2 s₁ a s₂ htr u hu
    obtain ⟨v, hv, hm₂⟩ := ih hu₂
    refine ⟨v, hv, ?_⟩
    have hred : (a :: μs).reduceOption = a.toList ++ μs.reduceOption := by
      cases a <;> simp [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none]
    rw [hred]
    exact move_append hm₁ hm₂

-- Finite-trace inclusion under a forward simulation.
private theorem finiteTraces_le {f : State → State' → Prop} (hf : A.IsForwardSimulation B f) :
    A.finiteTraces ≤ B.finiteTraces := by
  intro β hβ
  obtain ⟨s, hs, t, labels, rfl, hm⟩ := A.mem_finiteTraces_iff.1 hβ
  obtain ⟨u, hu, hsu⟩ := hf.1 s hs
  obtain ⟨v, -, hmv⟩ := exists_move_of_mTr hf hm hsu
  obtain ⟨labels', h', hm'⟩ := B.move_iff_exists_mTr.1 hmv
  exact B.mem_finiteTraces_iff.2 ⟨u, hu, v, labels', h', hm'⟩

-- A sequence built step by step from a start value and a step relation that can always be
-- followed.
private theorem exists_seq {α : Type*} {p : ℕ → α → Prop} {r : ℕ → α → α → Prop} {a₀ : α}
    (h₀ : p 0 a₀) (hstep : ∀ k a, p k a → ∃ b, p (k + 1) b ∧ r k a b) :
    ∃ w : ℕ → α, w 0 = a₀ ∧ (∀ k, p k (w k)) ∧ ∀ k, r k (w k) (w (k + 1)) := by
  choose g hg using hstep
  let w' : (k : ℕ) → {a // p k a} := fun k ↦
    Nat.rec (motive := fun k ↦ {a // p k a}) ⟨a₀, h₀⟩ (fun k x ↦ ⟨g k x.1 x.2, (hg k x.1 x.2).1⟩) k
  exact ⟨fun k ↦ (w' k).1, rfl, fun k ↦ (w' k).2, fun k ↦ (hg k (w' k).1 (w' k).2).2⟩

-- In a list with exactly one external action, every other entry is internal.
private theorem eq_of_getElem_ne_none {l : List (Option Action)} {m n : ℕ} {x : Action}
    (hl : l = List.replicate m none ++ some x :: List.replicate n none) {r : ℕ}
    (hr : r < l.length) (hne : l[r] ≠ none) : r = m := by
  subst hl
  by_contra hrm
  apply hne
  rcases Nat.lt_or_gt_of_ne hrm with h | h
  · rw [List.getElem_append_left (by simpa using h)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    obtain ⟨j, hj⟩ : ∃ j, r - (List.replicate m (none : Option Action)).length = j + 1 :=
      ⟨r - m - 1, by simp; omega⟩
    simp only [hj, List.getElem_cons_succ, List.getElem_replicate]

-- Infinite-trace inclusion under a forward simulation.
private theorem omegaTrace_mem {f : State → State' → Prop} (hf : A.IsForwardSimulation B f)
    {ss : ωSequence State} {labels : ωSequence (Option Action)} (run : A.toNA.Run labels ss)
    {β : ωSequence Action} (htrace : OmegaTrace labels (.inr β)) : .inr β ∈ B.traces := by
  obtain ⟨index, hmono, hidx, hcov⟩ := htrace
  -- The cut points: `0`, then the position after each external action.
  let c : ℕ → ℕ := fun k ↦ Nat.casesOn k 0 fun k ↦ index k + 1
  have hc0 : c 0 = 0 := rfl
  have hcs (k : ℕ) : c (k + 1) = index k + 1 := rfl
  have hc_le (k : ℕ) : c k ≤ index k := by
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact hmono (Nat.lt_succ_self k)
  -- Between consecutive cut points, the only external action is the one at `index k`.
  have hnone (k j : ℕ) (hj₁ : c k ≤ j) (hj₂ : j < index k) : labels j = none := by
    by_contra hne
    obtain ⟨i, rfl⟩ := hcov j hne
    have hik : i < k := hmono.lt_iff_lt.1 hj₂
    cases k with
    | zero => omega
    | succ k =>
      have : k < i := hmono.lt_iff_lt.1 (by rw [hcs] at hj₁; omega)
      omega
  have hred (k : ℕ) : (labels.extract (c k) (c (k + 1))).reduceOption = [β k] := by
    rw [hcs, ωSequence.extract_succ_right (hc_le k), List.reduceOption_append, hidx k,
      List.reduceOption_singleton, Option.toList_some, List.append_left_eq_self,
      List.reduceOption_eq_nil_iff]
    refine ⟨_, List.eq_replicate_of_mem fun x hx ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < index k - c k := by simpa [ωSequence.length_extract] using hi
    rw [ωSequence.get_extract hi']
    exact hnone k _ (Nat.le_add_right _ _) (by omega)
  -- Each cut fragment of `A` is matched by a move of `B` with its one external action.
  have hstep (k : ℕ) (u : State') (hu : f (ss (c k)) u) :
      ∃ v, f (ss (c (k + 1))) v ∧ B.Move u [β k] v := by
    have hle : c k ≤ c (k + 1) := by
      rw [hcs]
      exact (hc_le k).trans (Nat.le_succ _)
    obtain ⟨v, hv, hm⟩ := exists_move_of_mTr hf (run.trans.extract_mTr hle) hu
    exact ⟨v, hv, hred k ▸ hm⟩
  obtain ⟨u₀, hu₀, hsu₀⟩ := hf.1 (ss 0) run.start
  obtain ⟨w, hw0, -, hw⟩ := exists_seq (p := fun k u ↦ f (ss (c k)) u)
    (r := fun k u v ↦ B.Move u [β k] v) hsu₀ hstep
  choose L hL using fun k ↦ B.move_iff_exists_mTr.1 (hw k)
  have hpos (k : ℕ) : 0 < (L k).length := by
    refine List.length_pos_iff_ne_nil.2 fun h ↦ ?_
    simpa [h] using (hL k).1
  let Ls : ωSequence (List (Option Action)) := ⟨L⟩
  obtain ⟨ss', hexec, hss'⟩ :=
    LTS.OmegaExecution.flatten_mTr (lts := B.toLTS) (ts := ⟨w⟩) (μls := Ls)
      (fun k ↦ (hL k).2) hpos
  refine ⟨ss', Ls.flatten, ⟨⟨?_, hexec⟩⟩, ?_⟩
  · have := hss' 0
    rw [ωSequence.cumLen_zero] at this
    rw [this]
    simpa [hw0] using hu₀
  -- The external positions of the concatenation: one in each fragment of `B`.
  choose m n hmn using fun k ↦ (List.reduceOption_eq_singleton_iff (L k) (β k)).1 (hL k).1
  have hlen (k : ℕ) : (L k).length = m k + 1 + n k := by
    rw [hmn k]; simp; omega
  have hval (k : ℕ) (h : m k < (L k).length) : (L k)[m k] = some (β k) := by
    have : (L k)[m k]? = some (some (β k)) := by rw [hmn k]; simp
    rw [List.getElem?_eq_getElem h] at this
    exact Option.some_inj.1 this
  refine ⟨fun k ↦ Ls.cumLen k + m k, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_,
    fun j hj ↦ ?_⟩
  · have := hlen k
    rw [ωSequence.cumLen_succ]
    change Ls.cumLen k + m k < Ls.cumLen k + (L k).length + m (k + 1)
    omega
  · have h : m k < (Ls k).length := by change m k < (L k).length; rw [hlen]; omega
    rw [ωSequence.flatten_get_add Ls h hpos]
    exact hval k h
  · have hmono' := ωSequence.cumLen_strictMono (ls := Ls) hpos
    have hl := Nat.segment_lower_bound hmono' ωSequence.cumLen_zero j
    have hu := Nat.segment_upper_bound hmono' ωSequence.cumLen_zero j
    generalize Nat.segment Ls.cumLen j = k at hl hu
    rw [ωSequence.cumLen_succ] at hu
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hr : r < (Ls k).length := by omega
    rw [ωSequence.flatten_get_add Ls hr hpos] at hj
    exact ⟨k, by rw [eq_of_getElem_ne_none (hmn k) hr hj]⟩

-- Trace inclusion under a forward simulation.
private theorem traces_subset {f : State → State' → Prop} (hf : A.IsForwardSimulation B f) :
    A.traces ⊆ B.traces := by
  rintro (xs | β) hβ
  · exact finiteTraces_le hf hβ
  · obtain ⟨ss, labels, ⟨run⟩, htrace⟩ := hβ
    exact omegaTrace_mem hf run htrace

end

/-- **Forward simulations are sound for trace inclusion.** Let $A$, $B$ and $C$ be untimed
automata over the same set of external actions: each has a set of states, a nonempty set of start
states and a set of steps $s' \xrightarrow{a} s$, each labelled by an external action or by the
internal action $\tau$; their sets of states may differ. For a finite word $\beta$ of external
actions, a move $u' \overset{\beta}{\Longrightarrow} u$ is a finite sequence of steps from $u'$ to
$u$, possibly empty, whose labels, with every $\tau$ deleted, form $\beta$; for an action $a$,
$\hat a$ is the word $a$ when $a$ is external and the empty word when $a = \tau$.

A forward simulation from $A$ to $B$ is a relation $f$ between their states such that every start
state of $A$ is related to some start state of $B$, and, for every step $s' \xrightarrow{a}_A s$
and every state $u'$ of $B$ related to $s'$, some state $u$ of $B$ related to $s$ has a move
$u' \overset{\hat a}{\Longrightarrow}_B u$; write $A \le_F B$ when there is one. A refinement from
$A$ to $B$ is a function $r$ from the states of $A$ to those of $B$ that maps start states to start
states and satisfies $r(s') \overset{\hat a}{\Longrightarrow}_B r(s)$ for every step
$s' \xrightarrow{a}_A s$. A trace of $A$ is the word of external actions, in order, along an
execution of $A$: a finite, possibly empty, or infinite sequence of consecutive steps from a start
state. An infinite execution with finitely many external actions has a finite trace. Then:

1. if $A \le_F B$, every finite or infinite trace of $A$ is a trace of $B$;
2. $A \le_F A$, and $A \le_F B$ and $B \le_F C$ imply $A \le_F C$;
3. every refinement $r$ from $A$ to $B$ is a forward simulation from $A$ to $B$, namely the
   relation that relates each state $s$ of $A$ to $r(s)$ only.

Source: [N. Lynch and F. Vaandrager, *Forward and backward simulations, Part I: Untimed systems*
(§2.1; §3.1; §3.2, Propositions 3.7 and 3.9 and Theorem 3.10)][lynch1994forward]. -/
theorem traceLE_of_forwardSimLE (A : UntimedAutomaton State Action)
    (B : UntimedAutomaton State' Action) (C : UntimedAutomaton State'' Action) :
    (A.ForwardSimLE B → A.TraceLE B) ∧ A.ForwardSimLE A ∧
      (A.ForwardSimLE B → B.ForwardSimLE C → A.ForwardSimLE C) ∧
      ∀ r : State → State', A.IsRefinement B r → A.IsForwardSimulation B fun s u ↦ u = r s := by
  refine ⟨fun ⟨f, hf⟩ ↦ traces_subset hf, ⟨Eq, fun s hs ↦ ⟨s, hs, rfl⟩,
    fun s' a s htr u' hu' ↦ ⟨s, rfl, hu' ▸ move_of_tr htr⟩⟩,
    fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨fun s w ↦ ∃ u, f s u ∧ g u w, ?_, ?_⟩,
    fun r hr ↦ ⟨fun s hs ↦ ⟨r s, hr.1 s hs, rfl⟩,
      fun s' a s htr u' hu' ↦ ⟨r s, rfl, hu' ▸ hr.2 s' a s htr⟩⟩⟩
  · intro s hs
    obtain ⟨u, hu, hsu⟩ := hf.1 s hs
    obtain ⟨w, hw, huw⟩ := hg.1 u hu
    exact ⟨w, hw, u, hsu, huw⟩
  · rintro s' a s htr w' ⟨u', hsu', huw'⟩
    obtain ⟨u, hsu, hm⟩ := hf.2 s' a s htr u' hsu'
    obtain ⟨labels, hlabels, hmtr⟩ := B.move_iff_exists_mTr.1 hm
    obtain ⟨w, huw, hmw⟩ := exists_move_of_mTr hg hmtr huw'
    exact ⟨w, ⟨u, hsu, huw⟩, hlabels ▸ hmw⟩

end Cslib.LTS.UntimedAutomaton
