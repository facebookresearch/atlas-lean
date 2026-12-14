/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.NFA

/-! # When flipping NFA final states complements its accepted language -/

@[expose] public section

namespace NFA

variable {α Q : Type*}

/-- **Reassigning the final states.** For a nondeterministic word automaton on an arbitrary
alphabet, keep the start states and all letter transitions, but choose a new subset $F$ of
states as final. A word is accepted when some run on the whole word ends in $F$. No transition
consumes the empty word.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Exercise 2.9, p. 84, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The
exercise asks whether flipping final states complements a binary NFA or DFA language. Changing to
an arbitrary final set on an epsilon-free machine with an arbitrary start set is defined here. -/
def withFinals (M : NFA α Q) (F : Set Q) : NFA α Q := {M with accept := F}

private theorem accepted {M : NFA α Q} {F : Set Q} {w : List α} :
    w ∈ (M.withFinals F).accepts ↔ ∃ q ∈ M.eval w, q ∈ F := by
  change (∃ q ∈ F, q ∈ M.eval w) ↔ ∃ q ∈ M.eval w, q ∈ F
  exact exists_congr fun _ => and_comm

private theorem flipSet (S F : Set Q) :
    ((∃ q ∈ S, q ∉ F) ↔ ¬ ∃ q ∈ S, q ∈ F) ↔ S.Nonempty ∧ (S ⊆ F ∨ Disjoint S F) := by
  classical
  constructor
  · intro h
    by_cases hit : ∃ q ∈ S, q ∈ F
    · obtain ⟨q, hq, hf⟩ := hit
      refine ⟨⟨q, hq⟩, Or.inl ?_⟩
      intro r hr
      by_contra no
      exact (h.mp ⟨r, hr, no⟩) ⟨q, hq, hf⟩
    · obtain ⟨q, hq, _⟩ := h.mpr hit
      exact ⟨⟨q, hq⟩, Or.inr (Set.disjoint_left.mpr (fun ⦃r⦄ hs hf => hit ⟨r, hs, hf⟩))⟩
  · rintro ⟨⟨q, hq⟩, hs | hd⟩
    · constructor
      · rintro ⟨r, hr, hn⟩; exact (hn (hs hr)).elim
      · intro hn; exact (hn ⟨q, hq, hs hq⟩).elim
    · exact ⟨fun _ ⟨_, hr, hf⟩ => Set.disjoint_left.mp hd hr hf,
        fun _ => ⟨q, hq, Set.disjoint_left.mp hd hq⟩⟩

/-- **Complementation for a specified final set.** Let $M$ be a nondeterministic automaton
with letter transitions, any set of start states, and any final set $F$. Replacing $F$ by its
complement accepts exactly the previously rejected words if and only if, after every finite
word, the set of possible endpoints is nonempty and is either contained in $F$ or disjoint
from $F$. Neither the state space nor the alphabet needs to be finite.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Exercise 2.9, p. 84, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The
exercise asks whether flipping final states complements a binary NFA or DFA language. The endpoint
criterion for a fixed final set is proved here, with no finiteness assumption. -/
theorem flip_finals_iff (M : NFA α Q) (F : Set Q) :
    (M.withFinals Fᶜ).accepts = (M.withFinals F).acceptsᶜ ↔
      ∀ w, (M.eval w).Nonempty ∧ (M.eval w ⊆ F ∨ Disjoint (M.eval w) F) := by
  constructor
  · intro h w
    apply (flipSet _ _).mp
    change (∃ q ∈ M.eval w, q ∈ Fᶜ) ↔ ¬ ∃ q ∈ M.eval w, q ∈ F
    rw [← accepted, ← accepted, h]
    rfl
  · intro h
    ext w
    change (w ∈ (M.withFinals Fᶜ).accepts) ↔ ¬ w ∈ (M.withFinals F).accepts
    rw [accepted, accepted]
    exact (flipSet _ _).mpr (h w)

/-- **Complementation for every final set.** Fix the starts and letter transitions of a
nondeterministic automaton on any state space and alphabet. Swapping final and nonfinal states
complements the accepted language for every choice of final set if and only if every finite
input word, including the empty word, reaches exactly one state.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Exercise 2.9, p. 84, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The
exercise asks whether flipping final states complements a binary NFA or DFA language. The
criterion quantified over all final sets is proved here for arbitrary state and letter types. -/
theorem flip_all_finals_iff (M : NFA α Q) :
    (∀ F : Set Q, (M.withFinals Fᶜ).accepts = (M.withFinals F).acceptsᶜ) ↔
      ∀ w, ∃ q, M.eval w = {q} := by
  simp only [flip_finals_iff]
  constructor
  · intro h w
    obtain ⟨q, hq⟩ := (h ∅ w).1
    refine ⟨q, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hq)⟩
    rcases (h {q} w).2 with sub | dis
    · exact sub
    · exact (Set.disjoint_left.mp dis hq rfl).elim
  · intro h F w
    obtain ⟨q, eq⟩ := h w
    rw [eq]
    refine ⟨⟨q, rfl⟩, ?_⟩
    by_cases hq : q ∈ F
    · exact Or.inl (Set.singleton_subset_iff.mpr hq)
    · exact Or.inr (Set.disjoint_singleton_left.mpr hq)

/-- **Determinism is needed only along reachable runs.** Consider a nondeterministic automaton
with no empty-word transitions, over any alphabet. Every finite word has a unique endpoint exactly
when there is one initial state and, from every state reached by some word, each letter has exactly
one successor. Transitions out of states unreachable from the initial set are unrestricted.

Source: Anil Maheshwari and Michiel Smid, *Introduction to Theory of Computation*, 29 August 2024,
Exercise 2.9, p. 84, <https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The
exercise asks whether flipping final states complements a binary NFA or DFA language. The local
reachable-successor characterization is proved here, not posed in the exercise. -/
theorem singleton_endpoints_iff (M : NFA α Q) :
    (∀ w, ∃ q, M.eval w = {q}) ↔ (∃ q, M.start = {q}) ∧
      ∀ w q, q ∈ M.eval w → ∀ a, ∃ r, M.step q a = {r} := by
  constructor
  · intro h
    refine ⟨h [], ?_⟩
    intro w q hq a
    obtain ⟨p, hp⟩ := h w
    have eq : q = p := by simpa only [hp, Set.mem_singleton_iff] using hq
    subst p
    simpa [eval_append_singleton, hp] using h (w ++ [a])
  · rintro ⟨⟨q, hq⟩, next⟩ w
    induction w using List.reverseRecOn with
    | nil => exact ⟨q, hq⟩
    | append_singleton w a ih =>
      obtain ⟨p, hp⟩ := ih
      simpa [eval_append_singleton, hp] using next w p (hp ▸ rfl) a

end NFA
