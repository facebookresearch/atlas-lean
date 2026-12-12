/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# Transition annotations for runs visiting all states

Erasing a trace forgets its source and target labels. Endpoint checks are essential: an
accepted sequence of letters need not have been annotated with the correct states. A second,
direct DFA keeps the current state and the set of states visited, including the initial state.
-/

@[expose] public section

namespace DFA.CoverTrace

variable {A Q : Type} (M : DFA A Q)

/-- **Accepting words whose prefix runs cover the state space.**
For a deterministic finite automaton on letters in $A$ with states $Q$, keep an accepted word
if every state is reached on a prefix. Both the empty prefix and the whole word count.

Source: Hopcroft, Motwani and Ullman, *Introduction to Automata Theory, Languages, and
Computation*, third edition, Pearson New International Edition, §4.2, Example 4.17 and
Figure 4.7, pp. 144–147, <https://pearson.de/media/muster/ext/9781292056166.pdf>
(publisher sample, PDF dated February 2024).
The text specifies covering acceptance for finite state sets; the predicate on arbitrary state
types is defined here. -/
def covering : Language A := {w | w ∈ M.accepts ∧ ∀ q, ∃ p u, w = p ++ u ∧ M.eval p = q}

private abbrev Tag (A Q : Type) := Q × A × Q
private def erase (t : List (Tag A Q)) := t.map (fun e => e.2.1)
private def mark : Q → List A → List (Tag A Q)
  | _, [] => []
  | q, a::w => (q, a, M.step q a) :: mark (M.step q a) w
private def linked : Q → List (Tag A Q) → Prop
  | _, [] => True
  | q, (p,a,r)::t => p = q ∧ M.step p a = r ∧ linked r t
private theorem erase_mark (q : Q) (w : List A) : erase (mark M q w) = w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact congrArg (a :: ·) (ih _)
private theorem linked_iff (q : Q) (t : List (Tag A Q)) :
    linked M q t ↔ t = mark M q (erase t) := by
  induction t generalizing q with
  | nil => simp [linked,mark,erase]
  | cons e t ih =>
    rcases e with ⟨p,a,r⟩
    simp only [linked,erase,List.map_cons,mark,List.cons.injEq,Prod.mk.injEq,true_and,ih]; grind

private theorem destinations (start v : Q) (w : List A) :
    (v = start ∨ ∃ e ∈ mark M start w, e.2.2 = v) ↔
      ∃ pre post, w = pre ++ post ∧ M.evalFrom start pre = v := by
  induction w generalizing start with
  | nil => simp [mark,eq_comm]
  | cons a w ih =>
    have split : (∃ pre post, a::w = pre ++ post ∧ M.evalFrom start pre = v) ↔
        v = start ∨ ∃ pre post, w = pre ++ post ∧ M.evalFrom (M.step start a) pre = v := by
      constructor
      · rintro ⟨_ | ⟨b,pre⟩,post,eq,h⟩
        · exact Or.inl h.symm
        · obtain ⟨rfl,tail⟩ := List.cons.inj eq; exact Or.inr ⟨pre,post,tail,h⟩
      · rintro (rfl | ⟨pre,post,eq,h⟩)
        · exact ⟨[],_,rfl,rfl⟩
        · exact ⟨a::pre,post,by simp [eq],h⟩
    rw [split, ← ih]; simp [mark, eq_comm]

/-- **Locally checked alphabet of annotated runs.**
A letter carries a proposed source, input symbol and destination. The first source must be the
initial state; each tag must be a legal transition and connect to its successor. The erased word
must be accepted, and the initial state together with the destinations must cover $Q$. An empty
list has no endpoint test; its only visited state is the initial one.

Source: Hopcroft, Motwani and Ullman, *Introduction to Automata Theory, Languages, and
Computation*, third edition, Pearson New International Edition, §4.2, Example 4.17 and
Figure 4.7, pp. 144–147, <https://pearson.de/media/muster/ext/9781292056166.pdf>
(publisher sample, PDF dated February 2024).
The book restricts letters to actual transition triples. The all-triples alphabet with
explicit legality checking and the empty-trace convention are defined here. -/
@[no_expose] def annotated : Language (Q × A × Q) := {t | erase t ∈ M.accepts ∧ linked M M.start t ∧
  ∀ v, v = M.start ∨ ∃ e ∈ t, e.2.2 = v}

/-- **Projection and uniqueness of covering transition annotations.**
For a deterministic automaton and input word $w$, acceptance with every state visited is
equivalent to existence of a locally checked covering annotation projecting onto $w$. Whenever
such an annotation exists it is unique. The convention counts the initial visit before the
first symbol, so an accepting singleton automaton covers its state even on empty input.

Source: Hopcroft, Motwani and Ullman, *Introduction to Automata Theory, Languages, and
Computation*, third edition, Pearson New International Edition, §4.2, Example 4.17 and
Figure 4.7, pp. 144–147, <https://pearson.de/media/muster/ext/9781292056166.pdf>
(publisher sample, PDF dated February 2024).
The figure projects legal covering transitions onto their inputs. The existence-and-uniqueness
refinement, including the singleton empty trace, is proved here. -/
theorem projection (w : List A) :
    (w ∈ covering M ↔ ∃ t ∈ annotated M, t.map (fun e => e.2.1) = w) ∧
    (w ∈ covering M ↔ ∃! t, t ∈ annotated M ∧ t.map (fun e => e.2.1) = w) := by
  have unique {t : List (Tag A Q)} (h : t ∈ annotated M) (he : erase t = w) :
      t = mark M M.start w :=
    ((linked_iff M M.start t).mp h.2.1).trans (congrArg (mark M M.start) he)
  have canon (h : w ∈ covering M) : mark M M.start w ∈ annotated M := by
    have eq := erase_mark M M.start w
    exact ⟨eq.symm ▸ h.1, (linked_iff M ..).mpr (by rw [eq]),
      fun v => (destinations M ..).mpr (h.2 v)⟩
  have back {t} (h : t ∈ annotated M) (he : erase t = w) : w ∈ covering M := by
    obtain rfl := unique h he
    exact ⟨he ▸ h.1, fun v => (destinations M ..).mp (h.2.2 v)⟩
  constructor
  · exact ⟨fun h => ⟨_,canon h,erase_mark ..⟩, fun ⟨_,h,he⟩ => back h he⟩
  · exact ⟨fun h => ⟨_,⟨canon h,erase_mark ..⟩, fun _ ht => unique ht.1 ht.2⟩,
      fun ⟨_,⟨h,he⟩,_⟩ => back h he⟩

/-- **A finite monitor for covering acceptance.**
The monitor stores the simulated state and a finite set of previously seen states. On a letter
it advances the automaton and inserts the destination. It accepts exactly when the simulated
state is final and the recorded set is the entire state type.

Source: Hopcroft, Motwani and Ullman, *Introduction to Automata Theory, Languages, and
Computation*, third edition, Pearson New International Edition, §4.2, Example 4.17 and
Figure 4.7, pp. 144–147, <https://pearson.de/media/muster/ext/9781292056166.pdf>
(publisher sample, PDF dated February 2024).
The book proves regularity by closure operations. The explicit seen-state monitor is
constructed here. -/
def monitor [DecidableEq Q] : DFA A (Q × Finset Q) where
  start := (M.start,{M.start})
  step s a := let q := M.step s.1 a; (q, insert q s.2)
  accept := {s | s.1 ∈ M.accept ∧ ∀ v, v ∈ s.2}

private theorem monitor_run [DecidableEq Q] (q : Q) (S : Finset Q) (w : List A) :
    let o := (monitor M).evalFrom (q,S) w
    o.1 = M.evalFrom q w ∧ ∀ v, v ∈ o.2 ↔ v ∈ S ∨ ∃ e ∈ mark M q w, e.2.2 = v := by
  induction w generalizing q S with
  | nil => simp [mark]
  | cons a w ih =>
    have h := ih (M.step q a) (insert (M.step q a) S)
    refine ⟨h.1,fun v => ?_⟩
    simpa only [DFA.evalFrom_cons, monitor, Finset.mem_insert, mark, List.mem_cons] using
      ((h.2 v).trans (by grind))

private def tagCheck [DecidableEq Q] : DFA (Tag A Q) (Option Q) where
  start := some M.start
  step
    | none, _ => none
    | some q, (p,a,r) => if p = q ∧ M.step p a = r then some r else none
  accept := {z | z.isSome}
private theorem check_spec [DecidableEq Q] (q : Option Q) (t : List (Tag A Q)) :
    ((tagCheck M).evalFrom q t).isSome = true ↔ ∃ r, q = some r ∧ linked M r t := by
  induction t generalizing q with
  | nil => cases q <;> simp [linked]
  | cons e t ih =>
    rcases e with ⟨p,a,r⟩; cases q with
    | none => simpa [DFA.evalFrom_cons,tagCheck] using ih none
    | some q =>
      rw [DFA.evalFrom_cons]
      change ((tagCheck M).evalFrom (if _ then _ else _) _).isSome = true ↔ _
      split <;> simp_all [linked]; grind

/-- **Regularity before and after erasing state annotations.**
Given a DFA on $m$ states with decidable state equality, the covering language and its checked
annotated language are both regular. The direct covering monitor has $m2^m$ possible register
values (not necessarily reachable or minimal). An annotation checker can reject an invalid
start, a broken adjacent join or an illegal transition even if the erased word is accepted.

Source: Hopcroft, Motwani and Ullman, *Introduction to Automata Theory, Languages, and
Computation*, third edition, Pearson New International Edition, §4.2, Example 4.17 and
Figure 4.7, pp. 144–147, <https://pearson.de/media/muster/ext/9781292056166.pdf>
(publisher sample, PDF dated February 2024).
The book proves regularity of the covering language and the restricted annotated language. The
state bound $m2^m$ for this unminimized monitor and the all-triples checker are proved here. -/
theorem regular_and_size [Fintype Q] [DecidableEq Q] :
    (monitor M).accepts = covering M ∧ (annotated M).IsRegular ∧ (covering M).IsRegular ∧
      Fintype.card (Q × Finset Q) = Fintype.card Q * 2 ^ Fintype.card Q := by
  have direct : (monitor M).accepts = covering M := by
    ext w
    have h := monitor_run M M.start {M.start} w
    change (((monitor M).evalFrom (M.start,{M.start}) w).1 ∈ M.accept ∧ _) ↔
      M.evalFrom M.start w ∈ M.accept ∧ _
    rw [h.1]
    constructor
    · rintro ⟨fin,all⟩; refine ⟨fin,fun v => (destinations M ..).mp ?_⟩
      simpa using (h.2 v).mp (all v)
    · rintro ⟨fin,all⟩; refine ⟨fin,fun v => (h.2 v).mpr ?_⟩
      simpa using (destinations M ..).mpr (all v)
  refine ⟨direct,?_,⟨Q × Finset Q,inferInstance,monitor M,direct⟩,by simp⟩
  let D := ((monitor M).comap (fun e : Tag A Q => e.2.1)).inter (tagCheck M)
  refine ⟨_,inferInstance,D,?_⟩
  change (((monitor M).comap _).inter (tagCheck M)).accepts = _
  rw [DFA.accepts_inter, DFA.accepts_comap, direct]; ext t
  have ck := check_spec M (some M.start) t
  change (erase t ∈ covering M ∧ ((tagCheck M).evalFrom (some M.start) t).isSome = true) ↔ _
  constructor
  · rintro ⟨cov,valid⟩; obtain ⟨_,he,link⟩ := ck.mp valid; cases he
    have eq := (linked_iff M _ _).mp link
    refine ⟨cov.1,link,fun v => ?_⟩
    have h := (destinations M M.start v (erase t)).mpr (cov.2 v)
    rwa [← eq] at h
  · intro a
    exact ⟨(projection M _).1.mpr ⟨t,a,rfl⟩, ck.mpr ⟨_,rfl,a.2.1⟩⟩

end DFA.CoverTrace
