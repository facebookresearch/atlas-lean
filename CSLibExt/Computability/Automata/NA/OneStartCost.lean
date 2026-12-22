/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Option

/-! # The exact worst-case cost of requiring one initial NFA state -/

@[expose] public section

namespace NFA

variable {α Q : Type*}

/-- **Replacing a set of initial states by one state.** For a nondeterministic automaton on
an alphabet $A$, adjoin a fresh initial state. On its first letter it may take any transition
available from an old initial state. It accepts the empty word precisely if an old initial
state was accepting. All transitions consume one letter; none returns to the new state.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, §4.1, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the two
initial-state conventions on finite automata. The construction also allows infinite types. -/
def withOneStart (M : NFA α Q) : NFA α (Option Q) where
  step q a := Option.some '' (q.elim (M.stepSet M.start a) (fun r => M.step r a))
  start := {none}
  accept := {q | q.elim ([] ∈ M.accepts) (· ∈ M.accept)}

private theorem stepSome (M : NFA α Q) (S : Set Q) (a : α) :
    M.withOneStart.stepSet (Option.some '' S) a = Option.some '' M.stepSet S a := by
  ext v
  simp only [mem_stepSet, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, r, hr, rfl⟩
    exact ⟨r, ⟨q, hq, hr⟩, rfl⟩
  · rintro ⟨r, ⟨q, hq, hr⟩, rfl⟩
    exact ⟨some q, ⟨q, hq, rfl⟩, r, hr, rfl⟩

private theorem runSome (M : NFA α Q) (w : List α) (S : Set Q) :
    M.withOneStart.evalFrom (Option.some '' S) w = Option.some '' M.evalFrom S w := by
  induction w generalizing S with
  | nil => rfl
  | cons a w ih => simp only [evalFrom_cons, stepSome, ih]

/-- **Preservation without silent moves.** For any nondeterministic automaton whose initial
states form a set, its single-start construction accepts exactly the same finite words over
the same alphabet. If the original state set has $n$ elements, the new one has $n+1$;
the result includes an empty initial set and the input of length zero.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, §4.1, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for the distinction
between one and several starts. The explicit one-state overhead is proved here. -/
theorem withOneStart_accepts (M : NFA α Q) : M.withOneStart.accepts = M.accepts := by
  ext w
  cases w with
  | nil => simp [mem_accepts, withOneStart]
  | cons a w =>
    rw [mem_accepts, mem_accepts, evalFrom_cons, evalFrom_cons]
    change (∃ q ∈ M.withOneStart.accept, q ∈ M.withOneStart.evalFrom
      (M.withOneStart.stepSet {none} a) w) ↔ _
    rw [stepSet_singleton]
    change (∃ q ∈ M.withOneStart.accept, q ∈ M.withOneStart.evalFrom
      (Option.some '' M.stepSet M.start a) w) ↔ _
    rw [runSome]
    constructor
    · rintro ⟨_, ha, q, hq, rfl⟩; exact ⟨q, ha, hq⟩
    · rintro ⟨q, ha, hq⟩; exact ⟨some q, ha, q, hq, rfl⟩

private def oneLetterRuns (α : Type*) : NFA α α where
  step q a := {r | r = q ∧ q = a}
  start := Set.univ
  accept := Set.univ

private theorem runMono (S : Set α) (w : List α) (q : α) :
    q ∈ (oneLetterRuns α).evalFrom S w ↔ q ∈ S ∧ ∀ a ∈ w, a = q := by
  induction w generalizing S with
  | nil => simp
  | cons a w ih =>
    rw [evalFrom_cons, ih, mem_stepSet]
    change ((∃ r ∈ S, q = r ∧ r = a) ∧ _) ↔ _
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨⟨r, hr, rfl, rfl⟩, rest⟩
      exact ⟨hr, rfl, rest⟩
    · rintro ⟨hq, rfl, rest⟩
      exact ⟨⟨_, hq, rfl, rfl⟩, rest⟩

private theorem memRuns (w : List α) : w ∈ (oneLetterRuns α).accepts ↔ ∃ q, ∀ a ∈ w, a = q := by
  rw [mem_accepts]
  change (∃ q ∈ (Set.univ : Set α), q ∈ (oneLetterRuns α).evalFrom Set.univ w) ↔ _
  simp only [runMono, Set.mem_univ, true_and]

private theorem twoStep (M : NFA α Q) (i j : α) :
    [i,j] ∈ M.accepts ↔ ∃ q ∈ M.stepSet M.start i, ∃ r ∈ M.accept, r ∈ M.step q j := by
  simp only [mem_accepts, evalFrom_cons, evalFrom_nil, mem_stepSet]
  aesop

private theorem witnesses (M : NFA α Q) (hM : M.accepts = (oneLetterRuns α).accepts) :
    ∃ f : α → Q, Function.Injective f ∧
      ∀ a, f a ∈ M.stepSet M.start a ∧ ∃ r ∈ M.accept, r ∈ M.step (f a) a := by
  classical
  have h (a : α) : [a,a] ∈ M.accepts := by rw [hM, memRuns]; exact ⟨a, by simp⟩
  choose f first last using fun a => (twoStep M a a).mp (h a)
  refine ⟨f, ?_, fun a => ⟨first a, last a⟩⟩
  intro a b hab
  have pair := (twoStep M a b).mpr ⟨f a, first a, hab ▸ last b⟩
  rw [hM, memRuns] at pair
  obtain ⟨q, hq⟩ := pair
  exact (hq a (by simp)).trans (hq b (by simp)).symm

/-- **The extra initial state can be necessary.** For a finite alphabet with $d\ge2$ letters,
consider the empty word and all words consisting of repetitions of just one letter. A
nondeterministic automaton with no silent moves recognizes this language using $d$ states if
several starts are allowed, and $d+1$ if exactly one start is required. Neither count can be
reduced. Acceptance means that at least one run ends in an accepting state.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 4, §4.1, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, for allowing an
arbitrary initial set. The sharpness family and both lower bounds are proved here. -/
theorem oneStart_sharp (α : Type*) [Fintype α] [Nontrivial α] :
    ∃ M : NFA α α, (∀ w, w ∈ M.accepts ↔ ∃ a, ∀ b ∈ w, b = a) ∧
      M.withOneStart.accepts = M.accepts ∧ M.withOneStart.start = {none} ∧
      Fintype.card (Option α) = Fintype.card α + 1 ∧
      ∀ {Q : Type} [Fintype Q] (D : NFA α Q), D.accepts = M.accepts →
        Fintype.card α ≤ Fintype.card Q ∧
        (∀ q, D.start = {q} → Fintype.card α + 1 ≤ Fintype.card Q) := by
  refine ⟨oneLetterRuns α, memRuns, withOneStart_accepts _, rfl, Fintype.card_option, ?_⟩
  intro Q _ D hD
  obtain ⟨f, inj, good⟩ := witnesses D hD
  refine ⟨Fintype.card_le_of_injective _ inj, ?_⟩
  intro q hq
  have off (a : α) : f a ≠ q := by
    intro eq
    obtain ⟨b, hb⟩ := exists_ne a
    have first : q ∈ D.step q a := by simpa [hq, eq] using (good a).1
    have second : f b ∈ D.step q b := by simpa [hq] using (good b).1
    obtain ⟨r, hr, last⟩ := (good b).2
    have bad : [a,b,b] ∈ D.accepts := by
      rw [mem_accepts, hq]
      simp only [evalFrom_cons, evalFrom_nil, stepSet_singleton]
      exact ⟨r, hr, mem_stepSet.mpr ⟨f b, mem_stepSet.mpr ⟨q, first, second⟩, last⟩⟩
    rw [hD, memRuns] at bad
    obtain ⟨z, hz⟩ := bad
    exact hb ((hz b (by simp)).trans (hz a (by simp)).symm)
  have extra : Function.Injective (fun u : Option α => u.elim q f) := by
    intro a b e
    cases a <;> cases b
    · rfl
    · exact False.elim ((off _) e.symm)
    · exact False.elim ((off _) e)
    · exact congrArg some (inj e)
  simpa using Fintype.card_le_of_injective _ extra

end NFA
