/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.QuotientInvariantsAdjunction
public import MathlibExt.CategoryTheory.Abelian.RightDerivedComparison

/-!
# Actual composite invariants

Taking quotient-group invariants of the normal-subgroup invariant
representation gives exactly the global invariant vectors. The forward map
forgets the inner membership proof; the inverse supplies both invariance
proofs from the original G-action. Naturality retains the original coefficient
map, and ordinary right derivation applies to that actual transformation.
-/

@[expose] public noncomputable section

universe uk ug uv

open CategoryTheory CategoryTheory.Limits

namespace Rep

variable {k : Type uk} [CommRing k] {G : Type ug} [Group G]
variable (N : Subgroup G) [N.Normal]

/-- Both invariant-submodule memberships are identified by their actual vector. -/
def compositeInvariantsLinearEquiv (M : Rep.{uv} k G) :
    (M.ρ.quotientToInvariants N).invariants ≃ₗ[k] M.ρ.invariants where
  toFun x := ⟨x.val.val, fun g => by
    exact congrArg (fun v : Representation.invariants (M.ρ.comp N.subtype) => v.val)
      (x.property ((QuotientGroup.mk' N) g))⟩
  invFun x := ⟨⟨x.val, fun n => x.property n.val⟩, fun q =>
    QuotientGroup.induction_on q (fun g => Subtype.ext (x.property g))⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := by apply Subtype.ext; rfl
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' a x := by apply Subtype.ext; rfl

/-- The composite functor is compared with global invariants by the actual vector map. -/
def compositeInvariantsIso :
    (quotientToInvariantsFunctor (k := k) N : Rep.{uv} k G ⥤ Rep.{uv} k (G ⧸ N)) ⋙
        invariantsFunctor k (G ⧸ N) ≅ invariantsFunctor k G :=
  NatIso.ofComponents (fun M => (compositeInvariantsLinearEquiv N M).toModuleIso) (by
    intro M M' f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl)

@[simp]
lemma compositeInvariantsIso_hom_apply (M : Rep.{uv} k G)
    (x : (M.ρ.quotientToInvariants N).invariants) :
    (((compositeInvariantsIso (k := k) N).hom.app M).hom x).val = x.val.val := rfl

/-- The derived composite comparison is the native derivation of the actual coefficient map. -/
def rightDerivedCompositeInvariantsIso [HasInjectiveResolutions (Rep.{uv} k G)] (n : ℕ) :
    (quotientToInvariantsFunctor (k := k) N ⋙ invariantsFunctor k (G ⧸ N)).rightDerived n ≅
      (invariantsFunctor k G).rightDerived n :=
  Functor.rightDerivedIsoOfNatIso (compositeInvariantsIso (k := k) N) n

/-- The actual injective model computes the induced comparison map. -/
lemma rightDerivedCompositeInvariantsIso_app [HasInjectiveResolutions (Rep.{uv} k G)]
    (M : Rep.{uv} k G) (I : InjectiveResolution M) (n : ℕ) :
    (rightDerivedCompositeInvariantsIso (k := k) N n).hom.app M =
      (I.isoRightDerivedObj
        (quotientToInvariantsFunctor (k := k) N ⋙ invariantsFunctor k (G ⧸ N)) n).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (compositeInvariantsIso (k := k) N).hom
            (.up ℕ)).app I.cocomplex) n ≫
        (I.isoRightDerivedObj (invariantsFunctor k G) n).inv :=
  I.rightDerived_app_eq (compositeInvariantsIso (k := k) N).hom n

end Rep
