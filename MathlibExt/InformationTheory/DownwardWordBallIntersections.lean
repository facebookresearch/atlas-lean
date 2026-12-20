/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Intersections of downward binary error balls

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Vadhan uses open ordinary Hamming
balls for symmetric substitution errors. H. Zhou, A. Jiang and J. Bruck, *Nonuniform Codes for
Correcting Asymmetric Errors in Data Storage*,
§II, definition of the one-sided ball $S_s(x)$, and Lemma 2 (disjoint balls with
codeword-dependent budgets). The exact counts and the unequal-budget overlap test are derived
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DownwardWordBallIntersections
open Finset
variable {I M : Type*} [DecidableEq I]

/-- **Closed one-sided error ball.** Interpret a finite support as the positions containing
ones. Only deletions of ones are allowed, with an integer bound on the number deleted. All
received supports are subsets of the parent; an absent coordinate cannot be introduced.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The source uses relative symmetric
Hamming distance and open balls. H. Zhou, A. Jiang and J. Bruck,
*Nonuniform Codes for Correcting Asymmetric Errors in Data Storage*, §II: this is the ball
$S_s(x)$, read through supports. -/
def ball (A : Finset I) (t : ℕ) := A.powerset.filter fun U ↦ A.card-U.card ≤ t

/-- **Common received supports.** For two finite binary supports and separate deletion
budgets, an observation fits both if and only if it lies inside the intersection and is big
enough for both parents. In particular a common observation exists exactly when both parents
can afford to remove their exclusive ones. There is no factor of two or open-radius rounding.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 uses disjoint
ordinary decoding balls. H. Zhou, A. Jiang and J. Bruck, *Nonuniform Codes for
Correcting Asymmetric Errors in Data Storage*, §II (definition of $S_s(x)$) and the proofs of Lemmas
3 and 12 (the meet of two words decides
whether two equal-budget balls meet). This overlap test with unequal budgets is derived here. -/
theorem compatible (A B : Finset I) (s t : ℕ) :
    ball A s ∩ ball B t = (A ∩ B).powerset.filter (fun U ↦ max (A.card-s) (B.card-t) ≤ U.card) ∧
      ((ball A s ∩ ball B t).Nonempty ↔ (A \ B).card ≤ s ∧ (B \ A).card ≤ t) := by
  have mem (U : Finset I) : U ∈ ball A s ∩ ball B t ↔
      U ⊆ A ∩ B ∧ max (A.card-s) (B.card-t) ≤ U.card := by
    simp only [ball,mem_inter,mem_filter,mem_powerset, max_le_iff,subset_inter_iff]; grind
  have eq : ball A s ∩ ball B t =
      (A ∩ B).powerset.filter (fun U ↦ max (A.card-s) (B.card-t) ≤ U.card) :=
    Finset.ext fun U ↦ (mem U).trans (by simp)
  refine ⟨eq,?_⟩; rw [card_sdiff,card_sdiff,inter_comm B A]; constructor
  · rintro ⟨U,hU⟩; obtain ⟨sub,size⟩ := (mem U).mp hU; have le := card_le_card sub
    rw [max_le_iff] at size; omega
  · rintro ⟨a,b⟩; exact ⟨A ∩ B,(mem _).mpr ⟨Subset.rfl,max_le (by omega) (by omega)⟩⟩

/-- **Exact size of an asymmetric ball intersection.** Only the number of common ones, the
two parent sizes, and their integer deletion budgets matter. With $c = |A \cap B|$ and
$k = \max(|A| - s, |B| - t)$ (truncated subtraction), the intersection of the ball of $A$ with
budget $s$ and the ball of $B$ with budget $t$ has $\sum_{j=0}^{c} [k \le j] \binom{c}{j}$
elements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. The book characterizes list size by
ball occupancy. This finite closed-ball intersection enumerator is proved here. -/
theorem volume (A B : Finset I) (s t : ℕ) :
    let c := (A ∩ B).card; let k := max (A.card-s) (B.card-t)
    #(ball A s ∩ ball B t) = ∑ j ∈ range (c+1), if k ≤ j then c.choose j else 0 := by
  intro c k; rw [(compatible A B s t).1,card_filter]
  change (∑ U ∈ (A ∩ B).powerset, (fun j ↦ if k ≤ j then (1:ℕ) else 0) U.card) = _
  rw [sum_powerset_apply_card (fun j ↦ if k ≤ j then (1:ℕ) else 0)]
  apply sum_congr rfl; intro j _; by_cases e : k ≤ j <;> simp [e,c]

/-- **Unique decoding for parent-dependent downward budgets.** Given any encoding by finite
binary supports, every received support has at most one compatible message exactly when, for
each pair of distinct messages, one of them has more exclusive ones than its own deletion
budget. No fixed code rate, alphabet order, or global symmetric noise budget is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.4 and Proposition 5.5, pp. 133–134. Proposition 5.5 treats symmetric
Hamming errors. H. Zhou, A. Jiang and J. Bruck, *Nonuniform Codes for Correcting
Asymmetric Errors in Data Storage*, §II, Lemma 2 (pairwise disjoint balls $S_{t(x)}(x)$ with
codeword-dependent budgets). The pair criterion in terms of exclusive ones is
derived here.
-/
theorem unique (enc : M → Finset I) (t : M → ℕ) :
    (∀ U i j, U ∈ ball (enc i) (t i) → U ∈ ball (enc j) (t j) → i=j) ↔
      ∀ i j, i ≠ j → t i < (enc i \ enc j).card ∨ t j < (enc j \ enc i).card := by
  constructor
  · intro h i j ne; by_contra! bad
    obtain ⟨U,hU⟩ := (compatible (enc i) (enc j) (t i) (t j)).2.mpr bad
    exact ne (h U i j (mem_inter.mp hU).1 (mem_inter.mp hU).2)
  · intro h U i j a b; by_contra ne
    have large := h i j ne
    have low := (compatible (enc i) (enc j) (t i) (t j)).2.mp ⟨U,mem_inter.mpr ⟨a,b⟩⟩
    omega

end MathlibExt.InformationTheory.DownwardWordBallIntersections
