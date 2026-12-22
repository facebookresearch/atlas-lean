/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.EpsilonNA.Thompson
import Mathlib.Data.List.ReduceOption

/-! # A union machine with one silent dispatch and no synthetic final state -/

@[expose] public section

namespace SilentDispatch

open εNFA Cslib.Automata.Thompson

variable {α σ τ : Type*}

/-- **Union by a single silent dispatch to disjoint branches.**
Use a fresh nonaccepting start and tagged copies of both input epsilon-NFAs. Its only outgoing
moves enter the initial states of either branch silently. After entry all transitions and final
states belong to that branch; there is no fresh exit. Finite branch state sets stay finite.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.6, Theorem 2.6.1, Figure 2.1 and transition table, pp. 49–50, gives this
dispatcher for one initial state per operand. The tagged representation here also permits sets
of initial states inside the two branches. -/
def build (M : εNFA α σ) (N : εNFA α τ) : εNFA α (Option (σ ⊕ τ)) where
  start := {none}
  accept := some '' (union M N).accept
  step q c := match q with
    | none => {u | c = none ∧ u ∈ some '' (union M N).start}
    | some t => some '' (union M N).step t c

private theorem inside (M : εNFA α σ) (N : εNFA α τ) (s : σ ⊕ τ) (r : Option (σ ⊕ τ))
    (cs : List (Option α)) : (build M N).IsPath (some s) r cs ↔
      ∃ t, r = some t ∧ (union M N).IsPath s t cs := by
  induction cs generalizing s with
  | nil => simp [eq_comm]
  | cons c cs ih =>
    rw [isPath_cons_iff]
    constructor
    · rintro ⟨u,⟨a,ha,rfl⟩,h⟩
      obtain ⟨t,hr,ht⟩ := (ih a).mp h
      exact ⟨t,hr,.cons _ _ _ _ _ ha ht⟩
    · rintro ⟨t,rfl,h⟩
      obtain ⟨a,ha,ht⟩ := isPath_cons_iff.mp h
      exact ⟨some a,⟨a,ha,rfl⟩,(ih a).mpr ⟨t,rfl,ht⟩⟩

/-- **Raw paths from the fresh state select exactly one branch.**
The empty sequence stays at the hub. Every other successful path from it begins with a silent
label, then follows an original path starting in one selected operand and ending in the same
operand. The labels retained here include internal silent moves; consuming a letter at the hub,
crossing between branches, or returning to the hub is not an additional possibility.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, proof of Theorem 2.6.1, Figure 2.1 (p. 49) and displayed transition cases
(p. 50). This describes the diagram's paths before erasing the silent labels. -/
theorem paths (M : εNFA α σ) (N : εNFA α τ) (r : Option (σ ⊕ τ)) (cs : List (Option α)) :
    (build M N).IsPath none r cs ↔ (cs = [] ∧ r = none) ∨ ∃ xs, cs = none::xs ∧
      ((∃ s ∈ M.start, ∃ t, r = some (.inl t) ∧ M.IsPath s t xs) ∨
       (∃ s ∈ N.start, ∃ t, r = some (.inr t) ∧ N.IsPath s t xs)) := by
  cases cs with
  | nil =>
    constructor
    · intro h; cases h; exact Or.inl ⟨rfl,rfl⟩
    · rintro (⟨_,rfl⟩ | ⟨_,he,_⟩)
      · exact .nil _
      · contradiction
  | cons c cs =>
    rw [isPath_cons_iff]
    simp only [List.cons_ne_nil,false_and,false_or,List.cons.injEq]
    constructor
    · rintro ⟨u,⟨rfl,⟨s,hs,rfl⟩⟩,hr⟩
      obtain ⟨t,rfl,ht⟩ := (inside M N _ _ _).mp hr
      refine ⟨cs,⟨rfl,rfl⟩,?_⟩
      rcases hs with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
      · obtain ⟨b,rfl,hb⟩ := union_isPath_inl.mp ht
        exact Or.inl ⟨a,ha,b,rfl,hb⟩
      · obtain ⟨b,rfl,hb⟩ := union_isPath_inr.mp ht
        exact Or.inr ⟨a,ha,b,rfl,hb⟩
    · rintro ⟨xs,⟨rfl,rfl⟩,⟨s,hs,t,rfl,h⟩ | ⟨s,hs,t,rfl,h⟩⟩
      · refine ⟨some (.inl s),⟨rfl,⟨_,Or.inl ⟨s,hs,rfl⟩,rfl⟩⟩,?_⟩
        exact (inside M N _ _ _).mpr ⟨_,rfl,union_isPath_inl.mpr ⟨_,rfl,h⟩⟩
      · refine ⟨some (.inr s),⟨rfl,⟨_,Or.inr ⟨s,hs,rfl⟩,rfl⟩⟩,?_⟩
        exact (inside M N _ _ _).mpr ⟨_,rfl,union_isPath_inr.mpr ⟨_,rfl,h⟩⟩

/-- **Acceptance at an exact physical path length.**
An accepting path for a word $w$ at length $n$ starts at an allowed initial state and ends at
a final state, with exactly $n$ edges. Only nonsilent labels contribute letters to $w$. An
empty raw path can accept only when an initial state itself is final.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.6, Figure 2.1, pp. 49–50, distinguishes the silent entry from moves of the
operands. Counting all raw edges is used here to express the entry cost of this diagram. -/
def AtLength (M : εNFA α σ) (w : List α) (n : ℕ) : Prop :=
  ∃ s ∈ M.start, ∃ t ∈ M.accept, ∃ cs, M.IsPath s t cs ∧ cs.reduceOption = w ∧ cs.length = n

private theorem exists_cost (M : εNFA α σ) (w : List α) : w ∈ M.accepts ↔ ∃ n, AtLength M w n := by
  rw [mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨s,t,cs,hs,ht,rfl,h⟩; exact ⟨_,s,hs,t,ht,cs,h,rfl,rfl⟩
  · rintro ⟨_,s,hs,t,ht,cs,h,rfl,_⟩; exact ⟨s,t,cs,hs,ht,rfl,h⟩

/-- **The silent dispatcher shifts the accepting-length spectrum by exactly one.**
The union machine recognizes precisely the union of the two word languages. For each word,
its attainable raw path lengths are obtained by adding one to an attainable length of either
branch, with no extra final step. Even the empty word therefore needs at least one edge if it
is accepted. Silent cycles in the operands need not be excluded.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, Theorem 2.6.1 and Figure 2.1, pp. 48–50, constructs the union by this single
entry and keeps the old accepting states. The exact edge-length equality is derived from the
pictured transitions rather than asserted by abstract regular-language closure. -/
theorem union_spectrum (M : εNFA α σ) (N : εNFA α τ) :
    (∀ w n, AtLength (build M N) w n ↔ ∃ k, n = k+1 ∧ (AtLength M w k ∨ AtLength N w k)) ∧
    (build M N).accepts = M.accepts + N.accepts := by
  have H (w : List α) (n : ℕ) : AtLength (build M N) w n ↔
      ∃ k, n = k+1 ∧ (AtLength M w k ∨ AtLength N w k) := by
    constructor
    · rintro ⟨s,hs,t,ht,cs,h,rfl,rfl⟩
      obtain rfl : s = none := hs
      obtain ⟨q,hq,rfl⟩ := ht
      rcases (paths M N _ _).mp h with ⟨_,he⟩ | ⟨xs,rfl,hh⟩
      · contradiction
      · refine ⟨xs.length,rfl,?_⟩
        rcases hh with ⟨a,ha,b,hb,hp⟩ | ⟨a,ha,b,hb,hp⟩
        · obtain rfl := Option.some.inj hb
          exact Or.inl ⟨a,ha,b,by simpa [union] using hq,xs,hp,rfl,rfl⟩
        · obtain rfl := Option.some.inj hb
          exact Or.inr ⟨a,ha,b,by simpa [union] using hq,xs,hp,rfl,rfl⟩
    · rintro ⟨k,rfl,⟨s,hs,t,ht,cs,h,rfl,rfl⟩ | ⟨s,hs,t,ht,cs,h,rfl,rfl⟩⟩
      · refine ⟨none,rfl,some (.inl t),⟨_,Or.inl ⟨t,ht,rfl⟩,rfl⟩,none::cs,?_,rfl,rfl⟩
        exact (paths M N _ _).mpr (Or.inr ⟨cs,rfl,Or.inl ⟨s,hs,t,rfl,h⟩⟩)
      · refine ⟨none,rfl,some (.inr t),⟨_,Or.inr ⟨t,ht,rfl⟩,rfl⟩,none::cs,?_,rfl,rfl⟩
        exact (paths M N _ _).mpr (Or.inr ⟨cs,rfl,Or.inr ⟨s,hs,t,rfl,h⟩⟩)
  refine ⟨H,?_⟩
  ext w
  rw [Language.mem_add,exists_cost,exists_cost,exists_cost]
  simp only [H]
  aesop

end SilentDispatch
