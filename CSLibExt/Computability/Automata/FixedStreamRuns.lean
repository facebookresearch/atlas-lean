/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Run lengths in a fixed stream -/

@[expose] public section
namespace FixedRuns

/-- **A block of ones of the specified length occurs in a fixed bit stream.**
There must be a starting index at which all the next $n$ bits are one. The empty block
occurs in every stream.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.2, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source takes
the binary digits of pi; the fixed stream is a parameter here. -/
def occurs (s : Nat → Bool) (n : Nat) : Prop := ∃ i, ∀ j < n, s (i+j) = true

private theorem down {s : Nat → Bool} {n m : Nat} (h : occurs s n) (le : m ≤ n) : occurs s m := by
  obtain ⟨i,hi⟩ := h; exact ⟨i,fun j hj => hi _ (hj.trans_le le)⟩

/-- **The capped-length automaton for a finite maximum.**
For a given bound $k$, count input letters up to $k+1$ and then stay there. Every counter
value up to $k$ accepts; the overflow state does not. No test depends on the input letter.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.2, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The finite-cutoff
case is the decision procedure in the notes, realized as a DFA here. -/
def cap (A : Type*) (k : Nat) : DFA A (Fin (k + 2)) where
  start := 0
  step q _ := ⟨min (q.val+1) (k+1),by omega⟩
  accept := {q | q.val ≤ k}

private theorem counter {A : Type*} (k : Nat) (q : Fin (k + 2)) (w : List A) :
    ((cap A k).evalFrom q w).val = min (q.val+w.length) (k+1) := by
  induction w generalizing q with
  | nil => simp; omega
  | cons a w ih =>
    rw [DFA.evalFrom_cons,ih]; change min (min _ _ + _) _ = _
    simp only [List.length_cons]; omega

/-- **A fixed stream's run-length language has a nonuniform finite automaton.**
Given any bit stream, the lengths that occur as runs of ones are either all natural numbers
or exactly the lengths up to some finite maximum. In either case the language of input
words with one of those lengths is regular over any alphabet. This result does not select
a case effectively from a description of the stream.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.2, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This formalizes the
bounded/unbounded argument without assuming which case holds for pi. The source concludes that
the length language is decidable; its regularity is derived here. -/
theorem classification {A : Type*} (s : Nat → Bool) :
    ((∀ n, occurs s n) ∨ ∃ k, ∀ n, occurs s n ↔ n ≤ k) ∧
    Language.IsRegular {w : List A | occurs s w.length} := by
  classical
  have cases' : (∀ n, occurs s n) ∨ ∃ k, ∀ n, occurs s n ↔ n ≤ k := by
    by_cases h : ∀ n, occurs s n
    · exact Or.inl h
    · push Not at h
      let m := Nat.find h
      have miss : ¬occurs s m := Nat.find_spec h
      have pos : m ≠ 0 := by rintro e; rw [e] at miss; exact miss ⟨0,by simp⟩
      refine Or.inr ⟨m-1,fun n => ⟨fun ok => ?_,fun le => ?_⟩⟩
      · by_contra! big; exact miss (down ok (by omega))
      · by_contra no; have := Nat.find_min' h no; omega
  refine ⟨cases',?_⟩; rcases cases' with all | ⟨k,hk⟩
  · let M : DFA A Unit := ⟨fun _ _ => (),(),Set.univ⟩
    exact ⟨Unit,inferInstance,M,by ext w; exact iff_of_true trivial (all _)⟩
  · refine ⟨Fin (k + 2),inferInstance,cap A k,?_⟩; ext w
    change ((cap A k).evalFrom 0 w).val ≤ k ↔ occurs s w.length
    rw [counter,hk]; simp

/-- **Distinct capped lengths have distinct continuation languages.**
Over any inhabited alphabet every counter state of the cutoff machine is reachable. If
$i<j$, appending $k+1-j$ copies of any fixed letter makes state $j$ overflow while state
$i$ still accepts. Thus exactly $k+2$ right languages occur, even for cutoff zero.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 7, §7.2, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These reachability
and distinguishability witnesses are proved here. -/
theorem distinct {A : Type*} (a : A) (k : Nat) :
    (∀ q : Fin (k + 2), ∃ w, (cap A k).eval w = q) ∧
    Function.Injective (cap A k).acceptsFrom := by
  have sep (i j : Fin (k + 2)) (h : i < j) : (cap A k).acceptsFrom i ≠ (cap A k).acceptsFrom j := by
    intro e; let w := List.replicate (k+1-j.val) a
    have he := Set.ext_iff.mp e w
    change ((cap A k).evalFrom i w).val ≤ k ↔ ((cap A k).evalFrom j w).val ≤ k at he
    simp only [counter,w,List.length_replicate] at he; omega
  constructor
  · intro q; refine ⟨List.replicate q.val a,Fin.ext ?_⟩
    change ((cap A k).evalFrom 0 _).val = q.val; rw [counter,List.length_replicate]; simp; omega
  · intro i j he; rcases lt_trichotomy i j with h | h | h
    · exact (sep i j h he).elim
    · exact h
    · exact (sep j i h he.symm).elim

end FixedRuns
