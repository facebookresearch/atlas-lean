/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua, Avocado
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierCorestrictionH3
public import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.SchreierRestrictionCorestrictionH3

/-!
# Degree-three restriction and canonical corestriction

Let `G` be a group, `k` a commutative ring, `H ≤ G` finite index, and `A` a representation.
The canonical maps satisfy `cor_H^G ∘ res_H^G = [G:H]` on `H³(G,A)`. If the image of this
index is a unit in `k`, restriction is injective.

-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]
variable {H : Subgroup G}

/-- Let `G` be a group, `k` a commutative ring, `H ≤ G` finite index, and `A : Rep k G`. For `x ∈
H³(G,A)`, `corestrictionH3 A (map H.subtype (𝟙 _) 3 x) = (H.index : k) • x`. The map inside
corestriction is restriction to `H` with unchanged coefficients. -/
theorem corestrictionH3_restriction
    (A : Rep k G) [H.FiniteIndex] (x : H3 A) :
    corestrictionH3 A
        (map (Subgroup.subtype H) (𝟙 _) 3 x) =
      (H.index : k) • x := by
  let T : H.RightTransversal := default
  rw [corestrictionH3_eq_of_rightTransversal A T]
  exact corestrictionH3OfRightTransversal_restriction A T x

/-- Let `G` be a group, `k` a commutative ring, `H ≤ G` finite index, and `A : Rep k G`. The
linear endomorphism of `H³(G,A)` obtained by restriction followed by canonical corestriction
is `corestrictionH3 A ∘ (map H.subtype (𝟙 _) 3).hom = (H.index : k) • LinearMap.id`. -/
theorem corestrictionH3_comp_restriction
    (A : Rep k G) [H.FiniteIndex] :
    (corestrictionH3 A).comp
        (map (A := A) (B := Rep.res (Subgroup.subtype H) A)
          (Subgroup.subtype H) (𝟙 _) 3).hom =
      (H.index : k) • LinearMap.id := by
  ext x
  exact corestrictionH3_restriction A x

/-- Let `G` be a group, `k` a commutative ring, `H ≤ G` finite index, and `A : Rep k G`. If
`IsUnit (H.index : k)`, then `map H.subtype (𝟙 _) 3 : H³(G,A) → H³(H,Rep.res H.subtype A)` is
injective. -/
theorem restrictionH3_injective_of_isUnit_index_canonical
    (A : Rep k G) [H.FiniteIndex]
    (hindex : IsUnit (H.index : k)) :
    Function.Injective
      (map (A := A) (B := Rep.res (Subgroup.subtype H) A)
        (Subgroup.subtype H) (𝟙 _) 3) := by
  intro x y hxy
  apply hindex.smul_left_cancel.mp
  rw [← corestrictionH3_restriction A x,
    ← corestrictionH3_restriction A y, hxy]

end groupCohomology
