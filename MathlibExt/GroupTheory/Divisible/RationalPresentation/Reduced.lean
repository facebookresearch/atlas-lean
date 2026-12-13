/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Divisible.RationalPresentation.Image
import Mathlib.Tactic

/-!
# Removing the divisible part
-/

public noncomputable section
namespace AddCommGroup.RationalPresentation
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private lemma retract_exists (G : Type*) [AddCommGroup G] :
    ∃ r : G →+ part G, r.comp (part G).subtype = AddMonoidHom.id _ := by
  let _ := (part_divisible (G := G)).some
  exact (Module.Baer.of_divisible (part G)).extension_property_addMonoidHom _
    Subtype.val_injective (AddMonoidHom.id _)

/-- **The quotient by the divisible part admits an additive section.**
For an abelian group $G$ with largest divisible subgroup $D$, the projection $G\to G/D$
has an additive right inverse. This is an existence statement, not a canonical choice
of a complement to $D$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for the rational presentation and Ext vanishing.
The splitting for its image in an arbitrary group is derived here. -/
theorem section_exists (G : Type*) [AddCommGroup G] :
    ∃ s : G ⧸ part G →+ G, (QuotientAddGroup.mk' (part G)).comp s = AddMonoidHom.id _ := by
  obtain ⟨r, hr⟩ := retract_exists G
  let d := AddMonoidHom.id G - (part G).subtype.comp r
  have hd : part G ≤ d.ker := by
    intro x hx
    have h := DFunLike.congr_fun hr (⟨x, hx⟩ : part G)
    change x - (r x).val = 0
    exact sub_eq_zero.mpr (congrArg Subtype.val h).symm
  refine ⟨QuotientAddGroup.lift _ d hd, AddMonoidHom.ext fun q => ?_⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (part G) q
  change QuotientAddGroup.mk' (part G) (x - (r x).val) = _
  have hz : (QuotientAddGroup.mk' (part G)) (r x).val = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr (r x).property
  rw [map_sub, hz, sub_zero]; rfl

/-- **No nonzero divisible subgroup remains after quotienting by the rational image.**
Let $D$ be the largest divisible subgroup of an abelian group $G$. The largest divisible
subgroup of $G/D$ is zero. In particular removing the rational image once suffices.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for the characterization by rational quotients.
The reduced-quotient assertion is derived here. -/
lemma quotient_reduced (G : Type*) [AddCommGroup G] : part (G ⧸ part G) = ⊥ := by
  obtain ⟨s, hs⟩ := section_exists G
  apply le_antisymm _ bot_le
  intro x hx
  have hm := mapsTo_part s hx
  have hz := (QuotientAddGroup.eq_zero_iff _).mpr hm
  exact (DFunLike.congr_fun hs x).symm.trans hz

/-- **Maps to a group without a divisible subgroup factor through the reduced quotient.**
If the divisible part of $H$ is zero, every homomorphism $G\to H$ factors uniquely through
$G/D$, where $D$ is the divisible part of $G$. This factorization does not use a splitting.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.F, Exercise 4, printed p. 320, for the rational presentation. The universal property of
the reduced quotient is derived here. -/
lemma desc_unique (hH : part H = ⊥) (h : G →+ H) :
    ∃! d : G ⧸ part G →+ H, d.comp (QuotientAddGroup.mk' _) = h := by
  have hk : part G ≤ h.ker := fun x hx => by
    have hm := mapsTo_part h hx
    rwa [hH, AddSubgroup.mem_bot] at hm
  refine ⟨QuotientAddGroup.lift _ h hk, rfl, fun d hd => ?_⟩
  apply AddMonoidHom.ext; intro q
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
  exact DFunLike.congr_fun hd x

end AddCommGroup.RationalPresentation
