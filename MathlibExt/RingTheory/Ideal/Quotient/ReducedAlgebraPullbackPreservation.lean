/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraPullback

/-!
# Pullback preservation by nilradical reduction

For a cospan of commutative algebras, reduction preserves its limit if and only if the
comparison on compatible pairs is surjective. In particular, it preserves a pullback along a
surjective map with nil kernel. The comparison for the chosen categorical pullbacks agrees
with the map sending a compatible pair to its two residue classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits

namespace CommAlgCat

universe u v

variable {R : Type u} [CommRing R] {A B C : CommAlgCat.{v} R} (f : A ⟶ C) (g : B ⟶ C)

/-- The pullback cone with tip the subalgebra of pairs having equal images. Its legs are the
native projections of `AlgHom.pullback`. -/
abbrev algPullbackCone : PullbackCone f g :=
  PullbackCone.mk (ofHom (AlgHom.pullbackFst f.hom g.hom))
    (ofHom (AlgHom.pullbackSnd f.hom g.hom)) (hom_ext (AlgHom.pullback_comm_sq f.hom g.hom))

/-- The cone of compatible pairs is limiting; its lift pairs the two maps of a test cone. -/
def algPullbackConeIsLimit : IsLimit (algPullbackCone f g) := by
  unfold algPullbackCone
  refine PullbackCone.IsLimit.mk _ (fun s ↦ ofHom ((s.fst.hom.prod s.snd.hom).codRestrict _ ?_))
    (fun _ ↦ hom_ext (AlgHom.ext fun _ ↦ rfl))
    (fun _ ↦ hom_ext (AlgHom.ext fun _ ↦ rfl)) ?_
  · intro x
    exact congrArg (fun k : _ ⟶ C ↦ k x) s.condition
  · intro s m h₁ h₂
    apply hom_ext
    apply AlgHom.ext
    intro x
    exact Subtype.ext (Prod.ext (congrArg (fun k : _ ⟶ A ↦ k x) h₁)
      (congrArg (fun k : _ ⟶ B ↦ k x) h₂))

local notation "Red" => reductionFunctor R

/-- Reduction preserves this cospan exactly when the comparison on compatible pairs is
surjective. The comparison is always injective, so surjectivity is sufficient. -/
theorem preservesLimit_cospan_reductionFunctor_iff :
    PreservesLimit (cospan f g) Red ↔ Function.Surjective (reductionPullbackComparison f g) := by
  constructor
  · intro h
    let := h
    let l := ((algPullbackCone f g).isLimitMapConeEquiv Red)
      (isLimitOfPreserves Red (algPullbackConeIsLimit f g))
    let e := l.conePointUniqueUpToIso (algPullbackConeIsLimit ((Red).map f) ((Red).map g))
    have he : e.hom = reductionPullbackComparison f g := by
      apply PullbackCone.IsLimit.hom_ext (algPullbackConeIsLimit ((Red).map f) ((Red).map g))
      · exact (l.conePointUniqueUpToIso_hom_comp _ WalkingCospan.left).trans
          (reductionPullbackComparison_fst f g).symm
      · exact (l.conePointUniqueUpToIso_hom_comp _ WalkingCospan.right).trans
          (reductionPullbackComparison_snd f g).symm
    rw [← he]
    exact (algEquivOfIso e).surjective
  · intro hs
    let e := isoMk (AlgEquiv.ofBijective (reductionPullbackComparison f g).hom
      ⟨reductionPullbackComparison_injective f g, hs⟩)
    have he : e.hom = reductionPullbackComparison f g := hom_ext rfl
    apply preservesLimit_of_preserves_limit_cone (algPullbackConeIsLimit f g)
    refine ((algPullbackCone f g).isLimitMapConeEquiv Red).symm ?_
    refine (algPullbackConeIsLimit ((Red).map f) ((Red).map g)).ofIsoLimit
      (PullbackCone.ext e ?_ ?_).symm
    · rw [he]
      exact (reductionPullbackComparison_fst f g).symm
    · rw [he]
      exact (reductionPullbackComparison_snd f g).symm

/-- The nilradical reduction functor preserves the pullback along a surjective first leg
whose kernel consists of nilpotent elements. -/
theorem preservesLimit_cospan_reductionFunctor (hf : Function.Surjective f)
    (hker : ∀ a : A, f a = 0 → IsNilpotent a) : PreservesLimit (cospan f g) Red :=
  (preservesLimit_cospan_reductionFunctor_iff f g).2
    (reductionPullbackComparison_surjective f g hf hker)

/-- The chosen categorical pullback identifies with the algebra of compatible pairs over the
same two legs. -/
def pullbackIsoAlgPullback [HasPullback f g] : pullback f g ≅ (algPullbackCone f g).pt :=
  (pullbackIsPullback f g).conePointUniqueUpToIso (algPullbackConeIsLimit f g)

/-- The identification with the compatible-pair algebra respects the first projection. -/
@[reassoc (attr := simp)]
theorem pullbackIsoAlgPullback_hom_fst [HasPullback f g] :
    (pullbackIsoAlgPullback f g).hom ≫ (algPullbackCone f g).fst = pullback.fst f g :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.left

/-- The identification with the compatible-pair algebra respects the second projection. -/
@[reassoc (attr := simp)]
theorem pullbackIsoAlgPullback_hom_snd [HasPullback f g] :
    (pullbackIsoAlgPullback f g).hom ≫ (algPullbackCone f g).snd = pullback.snd f g :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingCospan.right

/-- After identifying the two chosen pullbacks with their compatible-pair algebras, the
categorical comparison is the map taking the residue class in each coordinate. -/
@[reassoc]
theorem pullbackComparison_reductionFunctor [HasPullback f g]
    [HasPullback ((Red).map f) ((Red).map g)] :
    pullbackComparison Red f g ≫ (pullbackIsoAlgPullback ((Red).map f) ((Red).map g)).hom =
      (Red).map (pullbackIsoAlgPullback f g).hom ≫ reductionPullbackComparison f g := by
  apply PullbackCone.IsLimit.hom_ext (algPullbackConeIsLimit ((Red).map f) ((Red).map g))
  · simp only [Category.assoc, pullbackIsoAlgPullback_hom_fst,
      pullbackComparison_comp_fst]
    change (Red).map (pullback.fst f g) = _ ≫
      (reductionPullbackComparison f g ≫ ofHom (AlgHom.pullbackFst _ _))
    rw [reductionPullbackComparison_fst]
    change (Red).map (pullback.fst f g) =
      (Red).map (pullbackIsoAlgPullback f g).hom ≫ (Red).map (algPullbackCone f g).fst
    rw [← (Red).map_comp, pullbackIsoAlgPullback_hom_fst]
  · simp only [Category.assoc, pullbackIsoAlgPullback_hom_snd,
      pullbackComparison_comp_snd]
    change (Red).map (pullback.snd f g) = _ ≫
      (reductionPullbackComparison f g ≫ ofHom (AlgHom.pullbackSnd _ _))
    rw [reductionPullbackComparison_snd]
    change (Red).map (pullback.snd f g) =
      (Red).map (pullbackIsoAlgPullback f g).hom ≫ (Red).map (algPullbackCone f g).snd
    rw [← (Red).map_comp, pullbackIsoAlgPullback_hom_snd]

end CommAlgCat
