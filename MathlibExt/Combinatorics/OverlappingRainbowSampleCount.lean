/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Joint rainbow counts for overlapping samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31 and Proposition 3.33, p. 72; §3.6, Problem 3.2, pp. 73–74. Vadhan defines
multiwise uniform hashing and asks about designs with small intersections. The exact joint
colorful-event count, rather than just a single sample probability, is derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.OverlappingRainbowSampleCount
variable {C L R B : Type*}

/-- **Allowed continuation of a shared colorful part.** Fix the injective colors on
the common elements. A private-part palette assignment must keep the combined common and
private list injective. Thus different private elements cannot collide with each other or
use a color already assigned to the common part.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31 and Proposition 3.33, p. 72; §3.6, Problem 3.2, pp. 73–74. Vadhan defines
multiwise uniform evaluations at distinct keys. This type records injectivity after a common
color assignment is known. -/
def Extension (e : C ↪ B) (L : Type*) := {f : L → B // Function.Injective (Sum.elim e f)}

/-- **Extension choices are injections into unused colors.** For a fixed shared
injection, a private continuation is equivalent to an injection into the complement of its
range. This bijection requires no cardinality or nonemptiness assumptions and still applies
when there are too few colors and both choice spaces are empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31 and Proposition 3.33, p. 72; §3.6, Problem 3.2, pp. 73–74. The book asks
about designs with controlled overlaps. Here the overlap consumes a concrete set of distinct
colors before either sample is completed. -/
def unused (e : C ↪ B) : Extension e L ≃ (L ↪ {y : B // y ∉ Set.range e}) where
  toFun f := {
    toFun := fun l ↦ ⟨f.val l,fun ⟨c,h⟩ ↦ by
      have bad : (Sum.inl c : C ⊕ L)=Sum.inr l := f.property
        (show Sum.elim e f.val (.inl c)=Sum.elim e f.val (.inr l) from h)
      contradiction⟩
    inj' := fun a b h ↦ Sum.inr.inj (f.property (a₁ := Sum.inr a) (a₂ := Sum.inr b)
      (congrArg Subtype.val h)) }
  invFun g := ⟨fun l ↦ (g l).val,by
    rintro (c|l) (d|k) h
    · exact congrArg Sum.inl (e.injective h)
    · exact False.elim ((g k).property ⟨c,h⟩)
    · exact False.elim ((g l).property ⟨d,h.symm⟩)
    · exact congrArg Sum.inr (g.injective (Subtype.ext h))⟩
  left_inv f := rfl
  right_inv g := by ext l; rfl

open Classical in
/-- **Exact simultaneous colorful count.** Let the common, left-private, right-private
and unobserved parts have sizes $c,l,r,u$, and let $q$ be the number of colors. A uniform
full coloring makes both samples rainbow in exactly $(q)_c(q-c)_l(q-c)_r q^u$ colorings,
where the falling factorial counts injections. The private parts may reuse each other's
colors. The expression also returns zero when a sample is too large. Dividing by the number
of full colorings gives probability when that sample space is nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.5, Definition 3.31 and Proposition 3.33, p. 72; §3.6, Problem 3.2, pp. 73–74. Vadhan treats
multiwise uniform hash functions and nearly disjoint designs. This count is for two simultaneous
injectivity events under a uniform full table. -/
theorem joint (C L R U B : Type*) [Fintype C] [Fintype L] [Fintype R] [Fintype U] [Fintype B] :
    Fintype.card (Σ e : C ↪ B, ((L ↪ {y : B // y ∉ Set.range e}) ×
      (R ↪ {y : B // y ∉ Set.range e})) × (U → B)) =
    (Fintype.card B).descFactorial (Fintype.card C)*
      (Fintype.card B-Fintype.card C).descFactorial (Fintype.card L)*
      (Fintype.card B-Fintype.card C).descFactorial (Fintype.card R)*
      (Fintype.card B)^(Fintype.card U) := by
  classical
  rw [Fintype.card_sigma]; simp only [Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun]
  have avail (e : C ↪ B) :
      Fintype.card {y : B // y ∉ Set.range e}=Fintype.card B-Fintype.card C := by
    rw [Fintype.card_subtype_compl (fun y ↦ y ∈ Set.range e),Fintype.card_range]
  simp_rw [avail,Finset.sum_const,Finset.card_univ,Fintype.card_embedding_eq,
    nsmul_eq_mul,Nat.cast_id]; ring

end MathlibExt.Combinatorics.OverlappingRainbowSampleCount
