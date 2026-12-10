/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Count
import Mathlib.Data.List.TakeDrop

/-!
# Counting subsequence embeddings modulo a positive integer

For a fixed pattern $u$, a state records one residue for each prefix of $u$. When a new
letter arrives, an embedding either skips its position or uses it as the last position.
Both contributions come from the **old** state, so even two equal letters of $u$ must use
two different positions. The specification counts entries in `List.sublists`: each choice
of positions contributes an entry, even when several choices spell the same word.

For **binary $0110$ parity**, drop the constant empty-prefix coordinate. Write $(a,b,c,d)$
for the parities of the counts of $0$, $01$, $011$, and $0110$. Start at $(0,0,0,0)$ and
accept when $d=0$. On $0$ the new state is $(a+1,b,c,d+c)$; on $1$ it is $(a,b+a,c+b,d)$.
All additions are modulo $2$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, “Finite-State Machines”,
Exercise 1(h), printed p. 21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for the binary $0110$ parity case; the general residue construction is given here.
-/

@[expose] public section

namespace Cslib.Language

open scoped Computability

variable {α : Type*} [DecidableEq α] {m : ℕ}

private theorem count_nil_sublists (w : List α) : w.sublists.count [] = 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih => simp [List.count_append, ih, List.count_eq_zero_of_not_mem]

private theorem count_snoc_sublists (u w : List α) (a b : α) :
    (w ++ [a]).sublists.count (u ++ [b]) =
      w.sublists.count (u ++ [b]) + (if a = b then w.sublists.count u else 0) := by
  rw [List.sublists_concat, List.count_append]
  congr 1
  by_cases h : a = b
  · subst b
    simpa using
      List.count_map_of_injective w.sublists (· ++ [a]) (List.append_left_injective _) u
  · rw [ite_eq_right h]
    apply List.count_eq_zero_of_not_mem
    rintro hl
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hl
    exact h (by simpa using congrArg List.getLast? hv)

/-- **Prefix-count automaton.** Coordinate $i$ tracks the number of embeddings of the first
$i$ letters of $u$ modulo $m$. The empty prefix starts at $1$; all other coordinates start at
$0$. Reading $a$ adds the old coordinate $i$ to coordinate $i+1$ if the next pattern letter is
$a$. The automaton accepts when the full-pattern coordinate is $r$. For $m>0$ the state type
is finite, regardless of the size of the alphabet.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, “Finite-State Machines”,
Exercise 1(h), printed p. 21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for binary $0110$ parity; the general automaton is constructed here. -/
def subsequenceCountDFA (u : List α) (r : ZMod m) :
    DFA α (Fin (u.length + 1) → ZMod m) where
  start := Fin.cases 1 (fun _ => 0)
  step q a := Fin.cases (q 0) fun i => q i.succ + if a = u[i] then q i.castSucc else 0
  accept := {q | q (Fin.last u.length) = r}

/-- **Prefix-count invariant.** After reading $w$, coordinate $i$ is the count of the prefix
of $u$ of length $i$ in the list of all subsequences of $w$, cast to $\mathbb Z/m\mathbb Z$.
In particular the empty prefix is counted once, even when the input is empty.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, “Finite-State Machines”,
Exercise 1(h), printed p. 21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for binary $0110$ parity; the general prefix invariant is proved here. -/
theorem eval_subsequenceCountDFA (u : List α) (r : ZMod m) (w : List α)
    (i : Fin (u.length + 1)) :
    (subsequenceCountDFA u r).eval w i = (w.sublists.count (u.take i) : ZMod m) := by
  induction w using List.reverseRecOn generalizing i with
  | nil =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [subsequenceCountDFA]
    · have hn : u.take (j.val + 1) ≠ [] := by
        intro h
        simpa using congrArg List.length h
      simp [subsequenceCountDFA, hn]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton]
    refine Fin.cases ?_ (fun j => ?_) i
    · change (subsequenceCountDFA u r).eval w 0 = _
      simp only [ih, Fin.val_zero, List.take_zero, count_nil_sublists]
    · change (subsequenceCountDFA u r).eval w j.succ +
          (if a = u[j.val] then (subsequenceCountDFA u r).eval w j.castSucc else 0) = _
      rw [ih, ih]
      simp only [Fin.val_succ, Fin.val_castSucc, ← List.take_concat_get' u j j.isLt,
        count_snoc_sublists, Nat.cast_add]
      split <;> simp_all

/-- **Acceptance counts embeddings by position.** The automaton accepts exactly when the
number of increasing choices of positions in $w$ spelling $u$, reduced modulo $m$, is $r$.
Here the count is the multiplicity of $u$ among all subsequences, not a count of distinct words.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, “Finite-State Machines”,
Exercise 1(h), printed p. 21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for binary $0110$ parity; the general acceptance criterion is proved here. -/
theorem accepts_subsequenceCountDFA (u : List α) (r : ZMod m) :
    (subsequenceCountDFA u r).accepts = {w | (w.sublists.count u : ZMod m) = r} := by
  ext w
  change ((subsequenceCountDFA u r).eval w (Fin.last u.length) = r) ↔
    (w.sublists.count u : ZMod m) = r
  simp [eval_subsequenceCountDFA]

/-- **Regularity of subsequence-count residues.** Fix a pattern $u$ over an alphabet with
decidable equality, a positive modulus $m$, and a residue $r$. The words in which the number
of embeddings of $u$ is congruent to $r$ modulo $m$ form a regular language.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, “Finite-State Machines”,
Exercise 1(h), printed p. 21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for binary $0110$ with even count; the general residue theorem is proved here. -/
theorem isRegular_subsequenceCountResidue [NeZero m] (u : List α) (r : ZMod m) :
    Language.IsRegular {w : List α | (w.sublists.count u : ZMod m) = r} :=
  ⟨_, inferInstance, subsequenceCountDFA u r, accepts_subsequenceCountDFA u r⟩

/-- **Even number of embeddings of $0110$.** The binary words with an even number of
increasing position choices spelling $0110$ form a regular language. The two middle $1$s
must occupy different positions; selected positions need not be consecutive.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 3, “Finite-State Machines”,
Exercise 1(h), printed p. 21 (PDF p. 56),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This is the binary parity case asked for there, specialized from the general form proved here. -/
theorem isRegular_evenSubsequenceCount0110 :
    Language.IsRegular {w : List (Fin 2) | Even (w.sublists.count [0, 1, 1, 0])} := by
  simpa only [ZMod.natCast_eq_zero_iff_even] using
    isRegular_subsequenceCountResidue ([0, 1, 1, 0] : List (Fin 2)) (0 : ZMod 2)

end Cslib.Language
