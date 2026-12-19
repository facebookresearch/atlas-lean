/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # Contextual stability after a bounded run of one letter -/

@[expose] public section
namespace RunCap

/-- **A block schedule expands to a word with the indicated number of copies of each letter.**
Blocks of length zero have no effect and consecutive blocks need not have distinct labels.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 16, p. 12; Lecture 3, state distinguishability, pp. 13–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
run contraction and distinguishing suffixes. Defined here. -/
def spell {A : Type*} (bs : List (A × Nat)) := bs.flatMap (fun (a,n) => List.replicate n a)

/-- **Clip the length of each listed block at the given cap.**
A cap of one retains a single symbol in every nonempty block, while a cap of zero erases
every block. The stated schedule, not a chosen canonical decomposition, sets the boundaries.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 16, p. 12; Lecture 3, state distinguishability, pp. 13–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
run contraction and distinguishing suffixes. Defined here. -/
def clip {A : Type*} (k : Nat) (bs : List (A × Nat)) :=
  bs.flatMap (fun (a,n) => List.replicate (min k n) a)

/-- **Capping all blocks preserves verdicts exactly when one extra copy is invisible at the cap.**
For a deterministic automaton, neither states nor letters need form finite types. The
local test ranges over reachable prefixes, every letter and every continuation. If it
passes, any number of blocks can be clipped even in an arbitrary surrounding context.
If it fails, a single block of length one more than the cap distinguishes the verdicts.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 16, p. 12; Lecture 3, state distinguishability, pp. 13–14,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
run contraction and distinguishing suffixes. Proved here. -/
theorem criterion {A Q : Type*} (M : DFA A Q) (k : Nat) :
    let ok := ∀ (p : List A) a s, p++List.replicate k a++s ∈ M.accepts ↔
      p++List.replicate (k+1) a++s ∈ M.accepts
    (ok ↔ ∀ (bs : List (A × Nat)) p s, p++spell bs++s ∈ M.accepts ↔
      p++clip k bs++s ∈ M.accepts) ∧
    (ok ↔ ∀ p a, M.acceptsFrom (M.eval (p++List.replicate k a))=
      M.acceptsFrom (M.eval (p++List.replicate (k+1) a))) := by
  intro ok; have grow (h : ok) (p s : List A) (a : A) (j : Nat) :
      p++List.replicate (k+j) a++s ∈ M.accepts ↔ p++List.replicate k a++s ∈ M.accepts := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have step := (h p a (List.replicate j a++s)).symm
      have re (m : Nat) : p++List.replicate m a++(List.replicate j a++s)=
          p++List.replicate (m+j) a++s := by simp only [List.replicate_add,List.append_assoc]
      rw [re,re] at step; simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using step.trans ih
  have join (p s : List A) : M.eval (p++s)=M.evalFrom (M.eval p) s := M.evalFrom_of_append ..
  constructor
  · constructor
    · intro h bs p s; induction bs generalizing p with
      | nil => rfl
      | cons b bs ih =>
        obtain ⟨a,n⟩ := b
        have one : p++List.replicate n a++(spell bs++s) ∈ M.accepts ↔
            p++List.replicate (min k n) a++(spell bs++s) ∈ M.accepts := by
          by_cases le : n≤k
          · simp [min_eq_right le]
          · have kl : k≤n := by omega
            have e : n=k+(n-k) := by omega
            simpa only [min_eq_left kl,←e] using grow h p (spell bs++s) a (n-k)
        have rest := ih (p++List.replicate (min k n) a)
        have hrest : p++List.replicate (min k n) a++(spell bs++s) ∈ M.accepts ↔
            p++List.replicate (min k n) a++(clip k bs++s) ∈ M.accepts := by
          simpa only [List.append_assoc] using rest
        simpa [spell,clip,List.append_assoc] using one.trans hrest
    · intro all p a s; simpa [spell,clip] using (all [(a,k+1)] p s).symm
  · constructor
    · intro h p a; ext s
      change M.evalFrom (M.eval _) s ∈ M.accept ↔ M.evalFrom (M.eval _) s ∈ M.accept
      simpa only [DFA.mem_accepts,join] using h p a s
    · intro h p a s; have eq := Set.ext_iff.mp (h p a) s
      change M.evalFrom (M.eval _) s ∈ M.accept ↔ M.evalFrom (M.eval _) s ∈ M.accept at eq
      simpa only [DFA.mem_accepts,join] using eq

end RunCap
