/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.SaddlePoint
import Mathlib.Tactic

/-!
# Finding pure saddle points from two-by-two restrictions

**Two-by-two pure solvability suffices on a finite rectangle.**
For row maximizing and column minimizing, a pure saddle uses one actual row and column.
On nonempty finite action sets, it is enough that every choice of two distinct rows and two
distinct columns has a pure saddle. A search using the greatest row minimum returns every
saddle. If it returns none, four entries already certify the failure of the local hypothesis.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.2, p. 50, asks for the local-to-global
implication. The search, ordered-payoff generalization and obstruction proof are given here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.LocalPureSaddle

open Finset

variable {I J V : Type*} [LinearOrder V]

/-- **A pure saddle inside a specified rectangle.**
For finite row and column sets $R,C$ and a linearly ordered row-payoff array $A$, a saddle
is an entry $(i,j)\in R\times C$ which is greatest in its column and least in its row.
Equivalently $A(r,j)\le A(i,c)$ for every $r\in R,c\in C$. This definition requires that
the two chosen actions belong to the rectangle, so an empty side precludes a saddle.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §2.2, p. 36, for the opposing payoff objectives, and
Exercise 2.2, p. 50, for the question; this formulation uses mathlib's saddle predicate. -/
def Pure (A : I → J → V) (R : Finset I) (C : Finset J) (i : I) (j : J) : Prop :=
  i ∈ R ∧ j ∈ C ∧ IsSaddlePointOn (↑C) (↑R) (Function.swap A) j i

/-- **Search by row guarantees and column caps.**
For a linearly ordered payoff array on nonempty finite sets $R,C$, compute $t$, the largest
among the row minima. Keep the rows whose entries are all at least $t$ and the columns whose
entries are all at most $t$. Return every intersection, without choosing arbitrarily among
ties. Row and column sets may have different sizes and either may be a singleton.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, §2.2, p. 36, uses the greatest row minimum. This finite
search and its application to Exercise 2.2, p. 50, are developed here. -/
def search (A : I → J → V) (R : Finset I) (C : Finset J) (hR : R.Nonempty) (hC : C.Nonempty) :
    Finset (I × J) :=
  let t := R.sup' hR fun i => C.inf' hC (A i)
  (R.filter fun i => ∀ j ∈ C, t ≤ A i j) ×ˢ (C.filter fun j => ∀ i ∈ R, A i j ≤ t)

private abbrev level (A : I → J → V) {R : Finset I} {C : Finset J}
    (hR : R.Nonempty) (hC : C.Nonempty) := R.sup' hR fun i => C.inf' hC (A i)

/-- **The search returns exactly the pure saddles.**
For any linearly ordered payoff array $A$ on nonempty finite row and column sets $R,C$,
the pair $(i,j)$ is returned if and only if it is a pure saddle belonging to that rectangle.
This equality of solution sets does not require any assumption about smaller submatrices.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.2, p. 50, asks when a pure saddle exists.
The exact search specification, including tied rows and columns, is proved here. -/
theorem mem_search_iff (A : I → J → V) {R : Finset I} {C : Finset J} (hR : R.Nonempty)
    (hC : C.Nonempty) (i : I) (j : J) : (i, j) ∈ search A R C hR hC ↔ Pure A R C i j := by
  simp only [search, mem_product, mem_filter, Pure]
  constructor
  · rintro ⟨⟨hi, row⟩, hj, col⟩
    exact ⟨hi, hj, fun c hc r hr => (col r hr).trans (row c hc)⟩
  · rintro ⟨hi, hj, saddle⟩
    have cap (r : I) (hr : r ∈ R) : A r j ≤ C.inf' hC (A i) :=
      le_inf' hC _ (fun c hc => saddle c hc r hr)
    refine ⟨⟨hi, fun c hc => sup'_le hR _ (fun r hr => ?_)⟩,
      hj, fun r hr => (cap r hr).trans (le_sup' (fun r => C.inf' hC (A r)) hi)⟩
    exact (inf'_le _ hj).trans ((cap r hr).trans (inf'_le _ hc))


/-- **A two-by-two obstruction at the greatest row minimum.**
Let $A$ have linearly ordered entries on nonempty finite row and column sets. Write $t$ for
the greatest row minimum. Either the search
returns a pair, or two distinct rows $a,b$ and columns $c,d$ have $A(a,c),A(b,d)\le t$
and $A(a,d),A(b,c)>t$. In particular equalities on the lower side of the cut are allowed.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.2, p. 50, poses the saddle-point implication.
The four-entry certificate and construction by maximum row coverage are proved here. -/
theorem search_or_obstruction (A : I → J → V) {R : Finset I} {C : Finset J} (hR : R.Nonempty)
    (hC : C.Nonempty) : let t := R.sup' hR fun i => C.inf' hC (A i)
    (search A R C hR hC).Nonempty ∨
      ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ C, ∃ d ∈ C, a ≠ b ∧ c ≠ d ∧
        A a c ≤ t ∧ A b d ≤ t ∧ t < A a d ∧ t < A b c := by
  let t := level A hR hC
  let high (r : I) := C.filter fun j => t < A r j
  -- First keep a row attaining the maximin. Independently pick a row whose strict upper
  -- set is largest, then a column attaining its minimum (necessarily at most the maximin).
  obtain ⟨i, hi, best⟩ := exists_mem_eq_sup' hR (fun r => C.inf' hC (A r))
  have guarantee (j : J) (hj : j ∈ C) : t ≤ A i j := best.trans_le (inf'_le _ hj)
  obtain ⟨a, ha, most⟩ := exists_mem_eq_sup' hR (fun r => (high r).card)
  obtain ⟨c, hc, minc⟩ := exists_mem_eq_inf' hC (A a)
  have ac : A a c ≤ t := minc.symm.trans_le (le_sup' (fun r => C.inf' hC (A r)) ha)
  by_cases done : ∀ b ∈ R, A b c ≤ t
  · left; exact ⟨(i, c), (mem_search_iff A hR hC i c).mpr
      ⟨hi, hc, fun j hj b hb => (done b hb).trans (guarantee j hj)⟩⟩
  · push Not at done
    obtain ⟨b, hb, bc⟩ := done
    have cb : c ∈ high b := mem_filter.mpr ⟨hc, bc⟩
    have ca : c ∉ high a := fun h => (mem_filter.mp h).2.not_ge ac
    -- If b covered every high column of a, the extra column c would violate maximality.
    have missing : ¬ high a ⊆ high b := fun sub => by
      have strict := card_lt_card (ssubset_iff_subset_not_subset.mpr ⟨sub, fun inv => ca (inv cb)⟩)
      exact strict.not_ge ((le_sup' (fun r => (high r).card) hb).trans_eq most)
    obtain ⟨d, da, db⟩ := Finset.not_subset.mp missing
    obtain ⟨hd, ad⟩ := mem_filter.mp da
    have bd : A b d ≤ t := le_of_not_gt (fun gt => db (mem_filter.mpr ⟨hd, gt⟩))
    exact Or.inr ⟨a, ha, b, hb, c, hc, d, hd, fun e => ca (e ▸ cb),
      fun e => ca (e ▸ da), ac, bd, ad, bc⟩

variable [DecidableEq I] [DecidableEq J]

private theorem no_corner {A : I → J → V} {a b : I} {c d : J} {t : V}
    (ac : A a c ≤ t) (bd : A b d ≤ t) (ad : t < A a d) (bc : t < A b c)
    {i : I} {j : J} : ¬ Pure A {a, b} {c, d} i j := by
  rintro ⟨hi, hj, h⟩
  simp only [mem_insert, mem_singleton] at hi hj
  have low : ∃ y ∈ ({c, d} : Finset J), A i y ≤ t := by
    rcases hi with rfl | rfl
    · exact ⟨c, by simp, ac⟩
    · exact ⟨d, by simp, bd⟩
  have high : ∃ x ∈ ({a, b} : Finset I), t < A x j := by
    rcases hj with rfl | rfl
    · exact ⟨b, by simp, bc⟩
    · exact ⟨a, by simp, ad⟩
  obtain ⟨x, hx, gt⟩ := high
  obtain ⟨y, hy, le⟩ := low
  exact gt.not_ge ((h y hy x hx).trans le)

/-- **A pure saddle exists if every two-by-two restriction has one.**
Suppose a payoff array with linearly ordered entries has nonempty finite row and column
sets $R,C$ with decidable equality on their index types. For every two distinct rows of
$R$ and two distinct columns of $C$, assume the corresponding four entries admit a pure
saddle among those very entries. Then the row-maximizing, column-minimizing game on the
whole rectangle has a pure saddle. With a singleton side the assumption is vacuous.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.2, p. 50, asks for the implication in a
zero-sum game. The threshold proof for finite rectangles over a linear order is given here. -/
theorem local_to_global (A : I → J → V) {R : Finset I} {C : Finset J} (hR : R.Nonempty)
    (hC : C.Nonempty) (localSaddle : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ c ∈ C, ∀ d ∈ C, c ≠ d →
      ∃ i j, Pure A {a, b} {c, d} i j) : ∃ i j, Pure A R C i j := by
  rcases search_or_obstruction A hR hC with found | bad
  · obtain ⟨⟨i, j⟩, h⟩ := found
    exact ⟨i, j,(mem_search_iff A hR hC i j).mp h⟩
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, ab, cd, ac, bd, ad, bc⟩ := bad
    obtain ⟨i, j, saddle⟩ := localSaddle a ha b hb ab c hc d hd cd
    exact (no_corner ac bd ad bc saddle).elim

/-- **Hereditary pure solvability is equivalent to the two-by-two test.**
Let $R,C$ be finite action sets with decidable equality on each index type, and let $A$
have linearly ordered payoffs. Every nonempty subrectangle admits a pure saddle if and
only if all restrictions to two distinct rows and two distinct columns do. The ambient
sets may be empty: in that case both assertions are vacuous. For a nonempty rectangle,
requiring this for every restriction is stronger than having a whole-game saddle alone.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.2, p. 50, poses the implication for the full
game. This equivalence for the family of all nonempty subrectangles is deduced here. -/
theorem hereditary_iff (A : I → J → V) (R : Finset I) (C : Finset J) :
    (∀ S ⊆ R, ∀ T ⊆ C, S.Nonempty → T.Nonempty → ∃ i j, Pure A S T i j) ↔
    ∀ a ∈ R, ∀ b ∈ R, a ≠ b → ∀ c ∈ C, ∀ d ∈ C, c ≠ d →
      ∃ i j, Pure A {a, b} {c, d} i j := by
  constructor
  · intro all a ha b hb _ c hc d hd _
    exact all {a, b} (insert_subset ha (singleton_subset_iff.mpr hb))
      {c, d} (insert_subset hc (singleton_subset_iff.mpr hd)) (by simp) (by simp)
  · intro pairs S sub T inc hs ht
    exact local_to_global A hs ht (fun a ha b hb ab c hc d hd cd =>
      pairs a (sub ha) b (sub hb) ab c (inc hc) d (inc hd) cd)

end MathlibExt.GameTheory.LocalPureSaddle
