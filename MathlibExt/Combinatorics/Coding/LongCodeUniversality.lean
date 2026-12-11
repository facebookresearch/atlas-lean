/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# The longest encoding without repeated coordinates

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.35, p. 51 asks why the binary long code has
maximal repeat-free length. Here arbitrary alphabets are allowed, and equality, classification
and puncturing criteria are proved for fixed message labels.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.Coding.LongCodeUniversality

variable {M A I J : Type*}

/-- **Unique puncturing of the evaluation table.** Let $E$ send labels in $M$ to words on
coordinates $I$ over an alphabet $A$. Suppose any two distinct coordinates differ for at
least one label. The evaluation table sends $x$ to the word indexed by functions $f:M\to A$
whose entry at $f$ is $f(x)$. There is exactly one injection from $I$ into these functions
whose restriction of the evaluation table gives $E$ at every coordinate and every label.
Linearity, finiteness and distinctness of the encoded labels are not assumed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.35, p. 51 (binary long-code maximality;
statement for arbitrary alphabets). -/
theorem unique_puncturing (E : M → I → A) (h : ∀ i j : I, i ≠ j → ∃ x, E x i ≠ E x j) :
    ∃! e : I ↪ (M → A), ∀ x i, E x i = Function.eval x (e i) := by
  let col (i : I) (x : M) := E x i
  have hin : Function.Injective col := by
    intro i j hij
    by_contra hn
    obtain ⟨x, hx⟩ := h i j hn
    exact hx (congrFun hij x)
  refine ⟨⟨col, hin⟩, fun _ _ ↦ rfl, fun e he ↦ ?_⟩
  ext i x
  exact (he x i).symm

/-- **Maximum repeat-free length and its equality case.** Suppose $M,I,A$ are finite, and
every two different coordinates of $E:M\to A^I$ have different response functions on $M$.
Writing $m=|M|$ and $q=|A|$, its length is at most $q^m$. Equality holds precisely when a
bijection on coordinate labels identifies $E$ with the full evaluation table $(f(x))_f$,
where $f$ ranges over every function from $M$ to $A$. In particular the binary long code on
$2^k$ labels uses $2^{2^k}$ coordinates; up to reindexing it is the only extremizer for those
fixed message labels.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.35, p. 51 asks for maximal length for the binary
long code. Here the bound is $q^m$ for $m$ finite labels and $q$ symbols; equality is
characterized up to coordinate reindexing. -/
theorem length_and_equality [Fintype M] [Fintype I] [Fintype A] (E : M → I → A)
    (h : ∀ i j : I, i ≠ j → ∃ x, E x i ≠ E x j) :
    Fintype.card I ≤ Fintype.card A ^ Fintype.card M ∧
    (Fintype.card I = Fintype.card A ^ Fintype.card M ↔
      ∃ e : I ≃ (M → A), ∀ x i, E x i = Function.eval x (e i)) := by
  classical
  obtain ⟨f, hf, _⟩ := unique_puncturing E h
  refine ⟨by simpa using Fintype.card_le_of_injective f f.injective, ?_⟩
  constructor
  · intro he
    have hb := (Fintype.bijective_iff_injective_and_card f).2 ⟨f.injective, by simpa using he⟩
    exact ⟨Equiv.ofBijective f hb, hf⟩
  · rintro ⟨e, _⟩
    simpa using Fintype.card_congr e

/-- **Classification by coordinate response functions.** Fix a message set $M$, alphabet $A$,
and two encoders $E:M\to A^I$ and $D:M\to A^J$, neither having two coordinates with identical
responses on all messages. They are equal up to a bijective renaming of coordinates that fixes
every message label if and only if they have exactly the same set of response functions
$M\to A$. This includes infinite sets and allows an empty coordinate set.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.35, p. 51 (puncturing interpretation of the
long-code length bound; classification proved here). -/
theorem reindex_iff (E : M → I → A) (D : M → J → A)
    (hE : ∀ i j : I, i ≠ j → ∃ x, E x i ≠ E x j)
    (hD : ∀ i j : J, i ≠ j → ∃ x, D x i ≠ D x j) :
    (∃ e : I ≃ J, ∀ x i, E x i = D x (e i)) ↔
      Set.range (fun i x ↦ E x i) = Set.range (fun j x ↦ D x j) := by
  let f (i : I) (x : M) := E x i
  let g (j : J) (x : M) := D x j
  change _ ↔ Set.range f = Set.range g
  obtain ⟨e, he, _⟩ := unique_puncturing E hE
  obtain ⟨d, hd, _⟩ := unique_puncturing D hD
  have hf : f = ⇑e := funext fun i ↦ funext fun x ↦ he x i
  have hg : g = ⇑d := funext fun j ↦ funext fun x ↦ hd x j
  constructor
  · rintro ⟨p, hp⟩
    have hh : f = g ∘ p := funext fun i ↦ funext fun x ↦ hp x i
    rw [hh]; exact p.surjective.range_comp g
  · intro hh
    let e' := Equiv.ofInjective f (hf ▸ e.injective)
    let d' := Equiv.ofInjective g (hg ▸ d.injective)
    let r : Set.range f ≃ Set.range g := Equiv.subtypeEquivRight (fun z ↦ by rw [hh])
    refine ⟨(e'.trans r).trans d'.symm, fun x i ↦ ?_⟩
    have heq := congrArg Subtype.val (d'.apply_symm_apply (r (e' i)))
    exact (congrFun heq x).symm

/-- **Which puncturings still distinguish every message.** Choose any set $S$ of functions
from labels $M$ to symbols $A$. The restricted evaluation table, which sends $x$ to
$(f(x))_{f\in S}$, encodes distinct labels as distinct words exactly when each unequal pair of
labels is distinguished by a function in $S$. All coordinates of this restricted table are
already distinct as functions of the input label.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.35, p. 51 asks about repeat-free length of the
full binary long code. The criterion here instead characterizes which restrictions to selected
response functions still separate all message labels. -/
theorem separating_punctures (S : Set (M → A)) :
    (Function.Injective (fun (x : M) (f : S) ↦ f.val x) ↔
      ∀ x y : M, x ≠ y → ∃ f ∈ S, f x ≠ f y) ∧
    (∀ i j : S, i ≠ j → ∃ x, i.val x ≠ j.val x) := by
  classical
  refine ⟨⟨fun h x y hxy ↦ ?_, fun h x y he ↦ ?_⟩, fun i j hij ↦ ?_⟩
  · by_contra! hn
    exact hxy (h (funext fun f ↦ hn f f.property))
  · by_contra hxy
    obtain ⟨f, hf, hn⟩ := h x y hxy
    exact hn (congrFun he ⟨f, hf⟩)
  · by_contra! h
    exact hij (Subtype.ext (funext h))

end MathlibExt.Combinatorics.Coding.LongCodeUniversality
