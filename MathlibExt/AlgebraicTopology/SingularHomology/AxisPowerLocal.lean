/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.AxisPowerTorus
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerTheory
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietoris
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.PairSequenceExact
import Mathlib.Tactic

/-! # Relative homology at an interior point of the folded torus -/
noncomputable section
open Set Topology CategoryTheory TopPair AlgebraicTopology AlgebraicTopology.OrderedTwoSetCover
namespace AxisPowerTorus
local notation "axes" => CyclicWedgeCover.base (0 : UnitAddCircle)

private def folded (m n : ℕ) : Set (Space m n) := project m n '' axes
private lemma pre_folded (m n : ℕ) (z) : project m n z ∈ folded m n ↔ z ∈ axes := by
  constructor
  · rintro ⟨a, ha, h⟩; rcases (project_eq ..).mp h with rfl | ⟨_, hb, _⟩
    · exact ha
    · exact hb
  · intro h; exact ⟨z, h, rfl⟩
private lemma closed_folded (m n : ℕ) : IsClosed (folded m n) := by
  rw [← (quotient_map m n).isClosed_preimage,
    show (project m n ⁻¹' folded m n) = axes from Set.ext (pre_folded m n)]
  exact (isClosed_eq continuous_fst continuous_const).union
    (isClosed_eq continuous_snd continuous_const)
private lemma away_inj (m n : ℕ) {a b} (ha : a ∉ axes)
    (e : project m n a = project m n b) : a = b :=
  ((project_eq ..).mp e).resolve_right (fun h ↦ ha h.1)
private lemma point_open (m n : ℕ) {a} (ha : a ∉ axes) : IsOpen ({project m n a}ᶜ : Set
    (Space m n)) := by
  rw [← (quotient_map m n).isOpen_preimage]
  have h : project m n ⁻¹' ({project m n a}ᶜ : Set (Space m n)) = {a}ᶜ := by
    ext z; change (project m n z ≠ project m n a) ↔ z ≠ a
    exact not_congr ⟨fun h ↦ (away_inj m n ha h.symm).symm, congrArg _⟩
  rw [h]; exact isClosed_singleton.isOpen_compl

private def cover {Y : Type} [TopologicalSpace Y] (A B : Set Y) (a : IsOpen A) (b : IsOpen B)
    (h : ∀ z, z ∈ A ∪ B) : OrderedTwoSetCover where
  X := TopCat.of Y
  left := A
  right := B
  interior_cover := by rw [a.interior_eq, b.interior_eq]; exact fun z _ ↦ h z
private def domain (a : UnitAddCircle × UnitAddCircle) (ha : a ∉ axes) :=
  cover {a}ᶜ axesᶜ isClosed_singleton.isOpen_compl
    (((isClosed_eq continuous_fst continuous_const).union
      (isClosed_eq continuous_snd continuous_const) : IsClosed axes).isOpen_compl)
    (fun z ↦ by by_cases h : z = a; · exact Or.inr (h ▸ ha)
                exact Or.inl h)
private def target (m n : ℕ) (a : UnitAddCircle × UnitAddCircle) (ha : a ∉ axes) :=
  cover {project m n a}ᶜ (folded m n)ᶜ (point_open m n ha) (closed_folded m n).isOpen_compl
    (fun z ↦ by by_cases h : z = project m n a; · exact Or.inr (h ▸ mt (pre_folded m n a).mp ha)
                exact Or.inl h)
private def onCover (m n : ℕ) (a) (ha : a ∉ axes) : domain a ha ⟶ target m n a ha where
  f := TopCat.ofHom (project m n)
  left_maps := fun _ hz e ↦ hz (away_inj m n ha e.symm).symm
  right_maps := fun _ hz ↦ mt (pre_folded m n _).mp hz

private lemma open_restriction (m n : ℕ) {A : Set (UnitAddCircle × UnitAddCircle)}
    {B : Set (Space m n)} (bo : IsOpen B) (hit : ∀ x, project m n x ∈ B ↔ x ∈ A)
    (off : A ⊆ axesᶜ) : IsHomeomorph (fun z : A ↦ (⟨project m n z.val, (hit _).mpr z.2⟩ : B)) := by
  let e := Homeomorph.setCongr (show project m n ⁻¹' B = A from Set.ext hit).symm
  have hq := (quotient_map m n).restrictPreimage_isOpen bo
  have q : IsQuotientMap (fun z : A ↦ (⟨project m n z.val, (hit _).mpr z.2⟩ : B)) :=
    hq.comp e.isQuotientMap
  exact isHomeomorph_iff_isQuotientMap_injective.mpr ⟨q, fun x _ h ↦
    Subtype.ext (away_inj m n (off x.2) (congrArg Subtype.val h))⟩
private lemma right_iso (m n : ℕ) (a) (ha : a ∉ axes) : IsIso (rightFunctor.map
    (onCover m n a ha)) := by
  apply (TopCat.isIso_iff_isHomeomorph _).mpr
  exact open_restriction m n (closed_folded m n).isOpen_compl
    (fun z ↦ not_congr (pre_folded m n z)) Subset.rfl
private lemma inter_iso (m n : ℕ) (a) (ha : a ∉ axes) : IsIso (interFunctor.map
    (onCover m n a ha)) := by
  apply (TopCat.isIso_iff_isHomeomorph _).mpr
  apply open_restriction m n ((point_open m n ha).inter
    (closed_folded m n).isOpen_compl) _ inter_subset_right
  intro x; apply and_congr _ (not_congr (pre_folded m n x))
  exact not_congr ⟨fun e ↦ (away_inj m n ha e.symm).symm, congrArg _⟩

/-- **The quotient does not change local homology off the two coordinate circles.**
At any point outside both axes, the quotient map induces an isomorphism on the integral
singular homology of the space relative to the complement of that point, in every degree.

Source: Derived for the quotient in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 9(d), p. 156. -/
public theorem local_iso (m n : ℕ) (a : UnitAddCircle × UnitAddCircle) (ha : a ∉ axes) (k : ℕ) :
    ∃ f : TopPair.excisionTarget (TopCat.of (UnitAddCircle × UnitAddCircle)) {a}ᶜ ⟶
      TopPair.excisionTarget (TopCat.of (Space m n)) {project m n a}ᶜ,
      TopPair.Hom.fst f = TopCat.ofHom (project m n) ∧
        IsIso ((relativeSingularHomologyFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) k).map f) := by
  let f := onCover m n a ha
  refine ⟨spaceLeftPairFunctor.map f, rfl, ?_⟩
  let E := singularHomologyIntData AddCommGrpCat (AddCommGrpCat.of ℤ)
  have r := right_iso m n a ha; have i := inter_iso m n a ha
  have hi (j : ℤ) : IsIso ((E.H j).map (TopPair.Hom.snd (rightInterPairFunctor.map f))) :=
    inferInstanceAs (IsIso ((E.H j).map (interFunctor.map (onCover m n a ha))))
  have hr (j : ℤ) : IsIso ((E.H j).map (TopPair.Hom.fst (rightInterPairFunctor.map f))) :=
    inferInstanceAs (IsIso ((E.H j).map (rightFunctor.map (onCover m n a ha))))
  have qi := HomologyTheoryData.IsExact.isIso_relativeMap_of_isIso_absoluteMaps E (k : ℤ)
    (rightInterPairFunctor.map f)
  have qo :=
    (HomologyTheoryData.IsExcisive.isIso_map_spaceLeftPairFunctor_map_iff E (k : ℤ) f).mp qi
  exact (NatIso.isIso_map_iff (relativeSingularHomologyNatToIntIso _ _ k) _).mp qo

end AxisPowerTorus
end
