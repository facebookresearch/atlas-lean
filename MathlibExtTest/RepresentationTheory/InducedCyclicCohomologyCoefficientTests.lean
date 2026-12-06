/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexInduction
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicCharacterClasses
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicTwoFourMaps

/-!
# Nonzero induced H1/H2 classes and a noninvertible coefficient map

The actual subgroup is the kernel of C4→C2. Native group-isomorphism maps
form its H1 character and H2 carry classes before induction. The finite-index
induction comparison transports them to the actual induced representation,
with no supplied cohomology chart. Projection of F2² is checked on the induced
H2 class and kills an independently formed nonzero second-coordinate class.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Rep groupCohomology

namespace InducedCyclicCohomologyCoefficientTests

private abbrev k := ZMod 2
private abbrev G := cyclicFour
private abbrev N := cyclicFourQuotient.ker
private abbrev V := k × k
private abbrev M : Rep k N := Rep.trivial k N V
private abbrev B : Rep k cyclicTwo := Rep.trivial k cyclicTwo V
private instance finiteIndex : N.FiniteIndex := inferInstance
private instance decidableCosets : DecidableRel (QuotientGroup.rightRel N) := fun _ _ => Classical.propDecidable _

private def i : cyclicTwo →* N where
  toFun g := ⟨cyclicTwoSubgroup g, by
    exact (show ∀ g : cyclicTwo, cyclicFourQuotient (cyclicTwoSubgroup g) = 1 by decide) g⟩
  map_one' := Subtype.ext cyclicTwoSubgroup.map_one
  map_mul' a b := Subtype.ext (cyclicTwoSubgroup.map_mul a b)
private theorem i_bijective : Function.Bijective i := by
  constructor
  · intro a b h
    exact (show Function.Injective cyclicTwoSubgroup by decide) (congrArg Subtype.val h)
  · intro n
    have h : ∃ g : cyclicTwo, cyclicTwoSubgroup g = n.val :=
      (show ∀ n : N, ∃ g : cyclicTwo, cyclicTwoSubgroup g = n.val by decide) n
    obtain ⟨g, hg⟩ := h
    exact ⟨g, Subtype.ext hg⟩
private def e : N ≃* cyclicTwo := (MulEquiv.ofBijective i i_bijective).symm
private def eH (n : ℕ) : groupCohomology M n ≅ groupCohomology B n :=
  groupCohomology.mapIso e (LinearEquiv.refl k V) (fun _ => rfl) n

private def pLinear : V →ₗ[k] V where
  toFun x := (x.1, 0)
  map_add' x y := rfl
  map_smul' a x := rfl
private def pN : M ⟶ M := Rep.ofHom ⟨pLinear, fun _ => rfl⟩
private def pB : B ⟶ B := Rep.ofHom ⟨pLinear, fun _ => rfl⟩
private abbrev induced : Rep k G := (indFunctor k N.subtype).obj M
private def inducedP : induced ⟶ induced := (indFunctor k N.subtype).map pN

private def native1 : H1 M := (eH 1).inv (cyclicCharacterClass 2 (by decide) (1, 1 : V))
private def native2 (v : V) : H2 M := (eH 2).inv (cyclicCarryClass (k := k) 2 v)
private def induced1 : groupCohomology induced 1 := (inductionIso N M 1).inv native1
private def induced2 (v : V) : groupCohomology induced 2 := (inductionIso N M 2).inv (native2 v)
private def read2 (x : groupCohomology induced 2) : H2 B := (eH 2).hom ((inductionIso N M 2).hom x)
private lemma read2_class (v : V) : read2 (induced2 v) = cyclicCarryClass (k := k) 2 v := by
  simp only [read2, induced2, native2, Iso.inv_hom_id_apply]
private lemma induced1_nonzero : induced1 ≠ 0 := by
  intro hz
  have h := congrArg (fun x => (eH 1).hom ((inductionIso N M 1).hom x)) hz
  have hv : (eH 1).hom ((inductionIso N M 1).hom induced1) =
      cyclicCharacterClass 2 (by decide) (1, 1 : V) := by
    simp only [induced1, native1, Iso.inv_hom_id_apply]
  rw [hv, map_zero, map_zero] at h
  exact cyclicCharacterClass_nonzero 2 (by decide) _ (by decide) h
private lemma induced2_nonzero (v : V) (hv : v ≠ 0) : induced2 v ≠ 0 := by
  intro hz
  have h := congrArg read2 hz
  rw [read2_class] at h
  have h0 : read2 0 = 0 := by simp only [read2, map_zero]
  rw [h0] at h
  exact cyclicCarryClass_two_nonzero v hv h

private lemma eH_coefficient (n : ℕ) : map (MonoidHom.id N) pN n ≫ (eH n).hom =
    (eH n).hom ≫ map (MonoidHom.id cyclicTwo) pB n := by
  have h := (resNatTrans (k := k) (f := e.symm.toMonoidHom) n).naturality pN
  exact h
private lemma induced_projection_value (v : V) :
    read2 (map (MonoidHom.id G) inducedP 2 (induced2 v)) =
      cyclicCarryClass (k := k) 2 (pLinear v) := by
  have h := congrArg (fun f => f (induced2 v)) (inductionIso_naturality N pN 2)
  have hE := congrArg (fun f => f (native2 v)) (eH_coefficient 2)
  change (inductionIso N M 2).hom (map (MonoidHom.id G) inducedP 2 (induced2 v)) =
    map (MonoidHom.id N) pN 2 ((inductionIso N M 2).hom (induced2 v)) at h
  rw [Iso.inv_hom_id_apply] at h
  change (eH 2).hom (map (MonoidHom.id N) pN 2 (native2 v)) =
    map (MonoidHom.id cyclicTwo) pB 2 ((eH 2).hom (native2 v)) at hE
  rw [Iso.inv_hom_id_apply] at hE
  rw [read2, h, hE, cyclicCarryClass_coefficient]
  rfl

example : induced1 ≠ 0 := induced1_nonzero
example : induced2 (1, 1) ≠ 0 := induced2_nonzero _ (by decide)
example : read2 (induced2 (1, 1)) = cyclicCarryClass (k := k) 2 (1, 1 : V) := read2_class _
example : read2 (map (MonoidHom.id G) inducedP 2 (induced2 (1, 1))) =
    cyclicCarryClass (k := k) 2 (1, 0 : V) := induced_projection_value _
example : map (MonoidHom.id G) inducedP 2 (induced2 (1, 1)) ≠ 0 := by
  intro hz
  have h := induced_projection_value (1, 1)
  rw [hz] at h
  have h0 : read2 0 = 0 := by simp only [read2, map_zero]
  rw [h0] at h
  exact cyclicCarryClass_two_nonzero (1, 0 : V) (by decide) h.symm
example : induced2 (0, 1) ≠ 0 ∧ map (MonoidHom.id G) inducedP 2 (induced2 (0, 1)) = 0 := by
  refine ⟨induced2_nonzero _ (by decide), ?_⟩
  have h := induced_projection_value (0, 1)
  change read2 (map (MonoidHom.id G) inducedP 2 (induced2 (0, 1))) = cyclicCarryClass 2 (0 : V) at h
  rw [cyclicCarryClass_zero] at h
  have hi : Function.Injective read2 :=
    ((ModuleCat.mono_iff_injective (eH 2).hom).1 inferInstance).comp
      ((ModuleCat.mono_iff_injective (inductionIso N M 2).hom).1 inferInstance)
  exact hi (h.trans (show read2 0 = 0 by simp only [read2, map_zero]).symm)
example : (inductionIso N M 2).hom =
    map N.subtype ((resIndAdjunction k N).counit.app M) 2 := inductionIso_hom_eq _ _ _

end InducedCyclicCohomologyCoefficientTests
