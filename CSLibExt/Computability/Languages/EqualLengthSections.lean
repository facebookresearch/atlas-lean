/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Equal-length halves and middle thirds of regular languages

`IsRegular.leftHalf`, `IsRegular.rightHalf`, and `IsRegular.middleThird` show that extracting
one of these sections preserves regularity. The omitted blocks are constrained by their lengths,
not by their contents.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 6(t–v), pp. 18–19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise defines
the three equal-length sections and asks for regularity for a regular input language on a finite
alphabet. The proofs here also allow infinite alphabets.
-/

@[expose] public section

namespace Cslib.Language

variable {α : Type*}

/-- **Left halves of a language.**
The left halves of a language $L$ are the words $x$ for which $xy \in L$ for some word $y$
with $|x| = |y|$.

Source: J. Erickson, *Models of Computation* (Spring 2018), Lecture 4, Exercise 6(t), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
for finite alphabets; the unrestricted-alphabet form is defined here. -/
def leftHalf (L : Language α) : Language α :=
  {x | ∃ y, y.length = x.length ∧ x ++ y ∈ L}

/-- **Right halves of a language.**
The right halves of a language $L$ are the words $y$ for which $xy \in L$ for some word $x$
with $|x| = |y|$.

Source: J. Erickson, *Models of Computation* (Spring 2018), Lecture 4, Exercise 6(u), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
for finite alphabets; the unrestricted-alphabet form is defined here. -/
def rightHalf (L : Language α) : Language α :=
  {y | ∃ x, x.length = y.length ∧ x ++ y ∈ L}

/-- **Middle thirds of a language.**
The middle thirds of a language $L$ are the words $y$ for which $xyz \in L$ for some words
$x,z$ with $|x| = |y| = |z|$.

Source: J. Erickson, *Models of Computation* (Spring 2018), Lecture 4, Exercise 6(v), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>,
for finite alphabets; the unrestricted-alphabet form is defined here. -/
def middleThird (L : Language α) : Language α :=
  {y | ∃ x z, x.length = y.length ∧ z.length = y.length ∧ x ++ y ++ z ∈ L}

private def reachesIn {σ : Type*} (M : DFA α σ) (n : ℕ) (p q : σ) : Prop :=
  ∃ w : List α, w.length = n ∧ M.evalFrom p w = q

private theorem reachesIn_succ {σ : Type*} (M : DFA α σ) (n : ℕ) (p q : σ) :
    reachesIn M (n + 1) p q ↔ ∃ a, reachesIn M n (M.step p a) q := by
  constructor
  · rintro ⟨_ | ⟨a, w⟩, hlen, hq⟩
    · simp at hlen
    · exact ⟨a, w, Nat.succ.inj hlen, hq⟩
  · rintro ⟨a, w, hlen, hq⟩
    exact ⟨a :: w, by simp [hlen], hq⟩

-- Read the actual word from every state. Independently, maintain all pairs joined by a word
-- of the current length. The three constructions need only different acceptance predicates.
private theorem regular_of_summary {σ : Type} [Finite σ] (M : DFA α σ) (L : Language α)
    (P : (σ → σ) → (σ → σ → Prop) → Prop)
    (h : ∀ w, P (fun p ↦ M.evalFrom p w) (reachesIn M w.length) ↔ w ∈ L) : L.IsRegular := by
  classical
  let summary (w : List α) : (σ → σ) × (σ → σ → Prop) :=
    (fun p ↦ M.evalFrom p w, reachesIn M w.length)
  let N : DFA α ((σ → σ) × (σ → σ → Prop)) := {
    start := summary []
    step := fun s a ↦ (fun p ↦ M.step (s.1 p) a, fun p q ↦ ∃ b, s.2 (M.step p b) q)
    accept := {s | P s.1 s.2} }
  have run (w : List α) : N.eval w = summary w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [DFA.eval_append_singleton, ih]
      apply Prod.ext
      · funext p
        exact (M.evalFrom_append_singleton p w a).symm
      · funext p q
        simp [N, summary, reachesIn_succ]
  let _ := Fintype.ofFinite σ
  refine ⟨_, inferInstance, N, ?_⟩
  ext w
  rw [DFA.mem_accepts, run]
  exact h w

/-- **Regularity of left halves.**
If $L$ is regular, the language of words $x$ with $xy \in L$ for some $y$ of length $|x|$
is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 6(t), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the left halves of a regular language over a finite alphabet. The arbitrary-alphabet
theorem is proved here. -/
theorem IsRegular.leftHalf {L : Language α} (hL : L.IsRegular) : (leftHalf L).IsRegular := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  apply regular_of_summary M _ (fun f R ↦ ∃ q, R (f M.start) q ∧ q ∈ M.accept)
  intro w
  change (∃ q, reachesIn M w.length (M.eval w) q ∧ q ∈ M.accept) ↔
    ∃ y, y.length = w.length ∧ w ++ y ∈ M.accepts
  simp only [reachesIn, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, h⟩
    exact ⟨y, hy, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨_, ⟨y, hy, rfl⟩, h⟩

/-- **Regularity of right halves.**
If $L$ is regular, the language of words $y$ with $xy \in L$ for some $x$ of length $|y|$
is regular.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 6(u), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the right halves of a regular language over a finite alphabet. The
arbitrary-alphabet theorem is proved here. -/
theorem IsRegular.rightHalf {L : Language α} (hL : L.IsRegular) : (rightHalf L).IsRegular := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  apply regular_of_summary M _ (fun f R ↦ ∃ p, R M.start p ∧ f p ∈ M.accept)
  intro w
  change (∃ p, reachesIn M w.length M.start p ∧ M.evalFrom p w ∈ M.accept) ↔
    ∃ x, x.length = w.length ∧ x ++ w ∈ M.accepts
  simp only [reachesIn, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, ⟨x, hx, rfl⟩, h⟩

/-- **Regularity of middle thirds.**
If $L$ is regular, the language of words $y$ with $xyz \in L$ for some $x,z$ both of length
$|y|$ is regular. The two flanks need not be the same word.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, compilation of 28 December 2018,
Lecture 4, Exercise 6(v), p. 19,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks for
regularity of the middle thirds of a regular language over a finite alphabet. The
arbitrary-alphabet theorem is proved here. -/
theorem IsRegular.middleThird {L : Language α} (hL : L.IsRegular) : (middleThird L).IsRegular := by
  obtain ⟨σ, _, M, rfl⟩ := hL
  apply regular_of_summary M _ (fun f R ↦ ∃ p q, R M.start p ∧ R (f p) q ∧ q ∈ M.accept)
  intro w
  change (∃ p q, reachesIn M w.length M.start p ∧ reachesIn M w.length (M.evalFrom p w) q ∧
    q ∈ M.accept) ↔ ∃ x z, x.length = w.length ∧ z.length = w.length ∧ x ++ w ++ z ∈ M.accepts
  simp only [reachesIn, DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
  constructor
  · rintro ⟨_, _, ⟨x, hx, rfl⟩, ⟨z, hz, rfl⟩, h⟩
    exact ⟨x, z, hx, hz, h⟩
  · rintro ⟨x, z, hx, hz, h⟩
    exact ⟨_, _, ⟨x, hx, rfl⟩, ⟨z, hz, rfl⟩, h⟩

end Cslib.Language
