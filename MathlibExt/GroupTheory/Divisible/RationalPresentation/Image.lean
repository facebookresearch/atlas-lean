/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Divisible.RationalPresentation.Quotient
import Mathlib.Tactic

/-!
# The image of rational evaluation
-/

@[expose] public noncomputable section
namespace AddCommGroup.RationalPresentation
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def part (G : Type*) [AddCommGroup G] : AddSubgroup G := (evaluation G).range

lemma part_divisible : Nonempty (DivisibleBy (part G) ℤ) :=
  divisible_of_surjection (evaluation G).rangeRestrict (evaluation G).rangeRestrict_surjective

/-- **The image of rational evaluation is the largest divisible subgroup.**
For any abelian group $G$, the image of the sum of all homomorphisms $\mathbb Q\to G$
is divisible and contains every subgroup divisible in its own right. This is internal
divisibility: the divisions must be possible in the subgroup, not just in the ambient group.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for the quotient presentation. Its image in an arbitrary
group and the maximality assertion are derived here. -/
theorem greatest : IsGreatest {D : AddSubgroup G | Nonempty (DivisibleBy D ℤ)} (part G) := by
  refine ⟨part_divisible, ?_⟩
  rintro D ⟨_⟩ x hx
  obtain ⟨f, hf⟩ := exists_line (⟨x, hx⟩ : D)
  exact ⟨.single (D.subtype.comp f) 1, (evaluation_single _ _).trans (congrArg Subtype.val hf)⟩

/-- **One rational line suffices to witness membership in the divisible part.**
An element of an abelian group belongs to the largest divisible subgroup precisely when
it is $f(1)$ for a single additive homomorphism $f:\mathbb Q\to G$. The same $f$
provides compatible divisions of that element.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for the presentation. This elementwise form is derived here. -/
lemma mem_part (x : G) : x ∈ part G ↔ ∃ f : ℚ →+ G, f 1 = x := by
  constructor
  · intro hx
    let _ := (part_divisible (G := G)).some
    obtain ⟨f, hf⟩ := exists_line (⟨x, hx⟩ : part G)
    exact ⟨(part G).subtype.comp f, congrArg Subtype.val hf⟩
  · rintro ⟨f, rfl⟩; exact ⟨.single f 1, evaluation_single f 1⟩

lemma mapsTo_part (h : G →+ H) {x : G} (hx : x ∈ part G) : h x ∈ part H := by
  obtain ⟨f, rfl⟩ := (mem_part x).mp hx
  exact (mem_part _).mpr ⟨h.comp f, rfl⟩

/-- **Postcomposition carries the marked rational presentation to that of the target.**
For a homomorphism $h:G\to H$, send the summand indexed by $f$ to the summand indexed by
$h\circ f$, keeping its rational coordinate. If labels coincide, their coefficients add.
Evaluating the resulting family in $H$ gives $h$ of its evaluation in $G$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for the existence of a rational presentation.
The compatibility for these marked presentations is derived here. -/
lemma evaluation_natural (h : G →+ H) (v : (ℚ →+ G) →₀ ℚ) :
    evaluation H (Finsupp.mapDomain (fun f => h.comp f) v) = h (evaluation G v) :=
  (Finsupp.sum_mapDomain_index_addMonoidHom id).trans (map_finsuppSum h v _).symm

end AddCommGroup.RationalPresentation
