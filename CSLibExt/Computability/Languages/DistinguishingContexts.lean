/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Regularity

/-!
# Distinguishing words by a prefix and a suffix

Two words distinguished in a common two-sided context must have different images in the syntactic
monoid. For a DFA on a $q$-element state set, there are at most $q^q$ such images. A prefix-only
test is the special case with an empty suffix.
-/

public section

namespace Cslib.Language

variable {α ι : Type*}

private theorem context_injective {L : Language α} {w : ι → List α}
    (h : ∀ i j, i ≠ j → ∃ u v : List α, ¬ (u ++ w i ++ v ∈ L ↔ u ++ w j ++ v ∈ L)) :
    Function.Injective (fun i => syntacticMorphism L (FreeMonoid.ofList (w i))) := by
  intro i j heq
  by_contra hij
  obtain ⟨u, v, huv⟩ := h i j hij
  apply huv
  have eqv := (syntacticMorphism_eq_iff L _ _).1 heq
  simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using
    eqv (FreeMonoid.ofList u) (FreeMonoid.ofList v)

/-- **Two-sided distinguishability bounds the size of a family of words.** Suppose a DFA with
$q$ states recognizes $L$. If each pair of distinct members of a finite indexed family of words
is distinguished by some common prefix and common suffix, the family has size at most $q^q$.
To distinguish a pair means that surrounding the two words by the same prefix and suffix
makes exactly one of the resulting words belong to $L$.

Source: J. Erickson, [*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 3, Exercise 5(b), p. 24, for the infinite-family nonregularity criterion
over the binary alphabet; the finite quantitative bound for arbitrary alphabets is proved here. -/
theorem card_le_of_distinguishing_contexts {Q : Type*} [Fintype Q] [Fintype ι] (M : DFA α Q)
    (w : ι → List α) (h : ∀ i j, i ≠ j → ∃ u v : List α,
      ¬ (u ++ w i ++ v ∈ M.accepts ↔ u ++ w j ++ v ∈ M.accepts)) :
    Fintype.card ι ≤ Fintype.card Q ^ Fintype.card Q := by
  classical
  let _ : Finite (SyntacticMonoid M.accepts) := finite_syntacticMonoid_of_finite_dfa M
  let _ := Fintype.ofFinite (SyntacticMonoid M.accepts)
  exact (Fintype.card_le_of_injective _ (context_injective h)).trans
    (card_syntacticMonoid_le_card_endofunction M)

/-- **Nonregularity from distinguishing contexts.** Let $F$ be an infinite set of words.
If each two distinct words $x,y\in F$ have words $u,v$ for which exactly one of $uxv,uyv$
belongs to $L$, then $L$ is not regular. The prefix or the suffix is permitted to be empty.

Source: J. Erickson, [*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 3, Exercise 5(a–b), p. 24, for infinite binary languages and ordered
acceptance witnesses; the arbitrary-alphabet form with either direction is proved here. -/
theorem not_isRegular_of_distinguishing_contexts {L : Language α} {F : Set (List α)}
    (hF : F.Infinite) (h : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ u v : List α,
      ¬ (u ++ x ++ v ∈ L ↔ u ++ y ++ v ∈ L)) : ¬ L.IsRegular := by
  intro hreg
  let _ := finite_syntacticMonoid_of_isRegular hreg
  have inj := context_injective (w := fun x : F => x.val) (L := L)
    (fun x y hxy => h x x.property y y.property (fun e => hxy (Subtype.ext e)))
  exact hF (Set.finite_coe_iff.mp (Finite.of_injective _ inj))

/-- **Nonregularity from distinguishing prefixes.** If every ordered pair of distinct words
$x,y$ of an infinite set has a prefix $u$ such that $ux\in L$ and $uy\notin L$, the
language $L$ is not regular.

Source: J. Erickson, [*Models of Computation*](https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf),
Spring 2018, Lecture 3, Exercise 5(a), p. 24, for infinite binary languages;
the arbitrary-alphabet statement is proved here. -/
theorem not_isRegular_of_distinguishing_prefixes {L : Language α} {F : Set (List α)}
    (hF : F.Infinite) (h : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ u : List α, u ++ x ∈ L ∧ u ++ y ∉ L) :
    ¬ L.IsRegular := by
  apply not_isRegular_of_distinguishing_contexts hF
  intro x hx y hy hne
  obtain ⟨u, hu, hv⟩ := h x hx y hy hne
  refine ⟨u, [], ?_⟩
  simp only [List.append_nil]
  exact fun e => hv (e.mp hu)

end Cslib.Language
