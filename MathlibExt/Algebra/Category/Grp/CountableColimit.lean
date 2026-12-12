/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Basic.Countable.Basic

/-!
# Countability in filtered colimits and exact sequences of abelian groups

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.3, Exercise 19, printed p. 259.
-/

public section

open CategoryTheory Limits Function
namespace AddCommGrpCat

universe u

/-- **A filtered colimit of countable abelian groups over countably many objects is countable.**
In a small filtered diagram of abelian groups, suppose the object index is countable and
every group is countable. Then the underlying set of the colimit is countable. No
injectivity of the structure maps or countability of the sets of arrows is required.
The empty diagram is included as well.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 19, printed p. 259, for countable directed systems. The filtered-category
form is derived here. -/
theorem countable_filteredColimit {J : Type u} [SmallCategory J] [IsFilteredOrEmpty J] [Countable J]
    (F : J ⥤ AddCommGrpCat.{u}) [∀ j, Countable (F.obj j)] : Countable ↥(colimit F) := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    have initial := (isColimitEquivIsInitialOfIsEmpty _ (colimit.cocone F)) (colimit.isColimit F)
    have : Subsingleton ↥(colimit F) := AddCommGrpCat.subsingleton_of_isZero initial.isZero
    infer_instance
  | inr h =>
    let : IsFiltered J := ⟨⟩
    let q (a : Σ j, F.obj j) : ↥(colimit F) := colimit.ι F a.1 a.2
    apply Function.Surjective.countable (f := q)
    intro x
    obtain ⟨j,y,e⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget AddCommGrpCat) (colimit.isColimit F)) x
    exact ⟨⟨j,y⟩,e⟩

/-- **The middle abelian group of an exact three-term sequence with countable ends is countable.**
For homomorphisms $A\to B\to D$ exact at $B$, if $A$ and $D$ are countable then so is
$B$. Neither end map has to be injective or surjective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.3, Exercise 19, p. 259, poses the countability problem for
homology; this exact-sequence criterion used in the calculation is derived here. -/
theorem countable_middle (S : ShortComplex AddCommGrpCat.{u}) (h : S.Exact)
    [Countable S.X₁] [Countable S.X₃] : Countable S.X₂ := by
  let g := S.g.hom
  have : Countable g.ker := (S.exact_iff_surjective_abToCycles.mp h).countable
  have : Countable (S.X₂ ⧸ g.ker) :=
    (QuotientAddGroup.quotientKerEquivRange g).injective.countable
  exact (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := g.ker)).injective.countable

end AddCommGrpCat
