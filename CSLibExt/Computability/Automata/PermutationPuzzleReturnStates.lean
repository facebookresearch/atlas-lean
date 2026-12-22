/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # Distinct reachable positions of a reversible puzzle have different return languages -/

@[expose] public section
namespace ReturnPuzzle

/-- **Create the return-to-start automaton for a system of reversible moves.**
The alphabet supplies a permutation of a position space for every move. Exactly the
solved position is accepting. The space need not be transitive: positions outside the
orbit of the solved position do not contribute to the state lower bound.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.4 and §3.8 (fooling sets), pp. 6–7 and 13–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This abstracts the
solved-state convention in the lecture's cube example. -/
def machine {A Q : Type*} (move : A → Equiv.Perm Q) (home : Q) : DFA A Q :=
  ⟨fun q a => move a q,home,{home}⟩

/-- **Reachable puzzle positions are pairwise distinguishable by undoing their prefixes.**
Let every letter $a$ act on positions by a permutation, with a letter $\mathrm{inv}(a)$ acting
as its inverse, and let $M$ be the return-to-start automaton with solved position $h$.
Suppose $D$ is a DFA with a finite state set $S$ accepting the same language as $M$, and
$(w_i)_{i\in I}$, with $I$ finite, are words whose endpoints from $h$ in $M$ are pairwise
distinct. Then, for every word $w$ and position $q$, the word obtained by reversing $w$ and
inverting its letters takes $q$ to $h$ if and only if $q$ is the endpoint of $w$ from $h$;
and $|I|\le|S|$. The bound is on the number of states of the recogniser $D$, not on the
number of positions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
§3.4 and §3.8 (fooling sets), pp. 6–7 and 13–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives a
reversible puzzle DFA and the fooling-set method. Applying the inverse-word separator to every
reachable position gives this bound. -/
theorem orbitBound {A Q S I : Type*} [Fintype I] [Fintype S] (move : A → Equiv.Perm Q)
    (inv : A → A) (undo : ∀ a, move (inv a) = (move a).symm) (home : Q) (D : DFA A S)
    (same : D.accepts = (machine move home).accepts) (words : I → List A)
    (different : Function.Injective (fun i => (machine move home).eval (words i))) :
    (∀ w q, (machine move home).evalFrom q (w.reverse.map inv)=home ↔
      q=(machine move home).eval w) ∧ Fintype.card I ≤ Fintype.card S := by
  let M := machine move home
  have cancel (w : List A) (p q : Q) : M.evalFrom q (w.reverse.map inv)=p ↔ q=M.evalFrom p w := by
    induction w generalizing p q with
    | nil => simp
    | cons a w ih =>
      simp only [List.reverse_cons,List.map_append,List.map_singleton,DFA.evalFrom_of_append,
        DFA.evalFrom_cons]
      change move (inv a) (M.evalFrom q (w.reverse.map inv))=p ↔ q=M.evalFrom (move a p) w
      rw [undo,Equiv.symm_apply_eq]; exact ih ..
  refine ⟨fun w q => cancel w home q,?_⟩
  apply Fintype.card_le_of_injective (fun i => D.eval (words i)); intro i j h
  let rev := (words i).reverse.map inv
  have right (v : List A) : v++rev ∈ M.accepts ↔ M.eval v=M.eval (words i) := by
    change M.evalFrom M.start (v++rev) ∈ M.accept ↔ _
    rw [DFA.evalFrom_of_append]; exact cancel (words i) home (M.eval v)
  have yes := (right (words i)).2 rfl
  have eq : words i++rev ∈ D.accepts ↔ words j++rev ∈ D.accepts := by
    change D.evalFrom D.start (_++_) ∈ D.accept ↔ D.evalFrom D.start (_++_) ∈ D.accept
    simp only [DFA.evalFrom_of_append]
    change D.eval (words i)=D.eval (words j) at h
    exact Iff.of_eq (congrArg (fun z => D.evalFrom z rev ∈ D.accept) h)
  rw [same] at eq; exact different ((right (words j)).1 (eq.1 yes)).symm

end ReturnPuzzle
