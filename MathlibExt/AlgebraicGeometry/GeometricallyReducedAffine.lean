/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# Geometric reducedness of affine schemes over a field

For a field `k` and a `k`-algebra `A`, if `Spec A → Spec k` is geometrically reduced
(`AlgebraicGeometry.GeometricallyReduced`), then `A` is geometrically reduced over `k`
(`Algebra.IsGeometricallyReduced`): the base change of `Spec A` to `Spec k̄` is
`Spec (A ⊗[k] k̄)`, so `A ⊗[k] k̄` is reduced
(`AlgebraicGeometry.isGeometricallyReduced_of_geometricallyReduced`).

With the stability of geometric reducedness under precomposition with open immersions
(`AlgebraicGeometry.GeometricallyReduced.comp_of_isOpenImmersion`), this applies to the sections
over an affine open of a scheme geometrically reduced over `k`
(`AlgebraicGeometry.isGeometricallyReduced_sections_of_isAffineOpen`).

## Main results

* `AlgebraicGeometry.isGeometricallyReduced_of_geometricallyReduced`.
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

-- Precomposing a geometrically reduced morphism with an open immersion keeps it geometrically
-- reduced: a base change of `g ≫ f` is an open subscheme of the base change of `f`.
instance GeometricallyReduced.comp_of_isOpenImmersion {X Y Z : Scheme.{u}} (g : X ⟶ Y)
    (f : Y ⟶ Z) [IsOpenImmersion g] [GeometricallyReduced f] : GeometricallyReduced (g ≫ f) := by
  refine ⟨fun K _ y W fst snd h => ?_⟩
  have hP : IsReduced (pullback f y) :=
    GeometricallyReduced.geometrically_isReduced y (pullback.fst f y) (pullback.snd f y)
      (IsPullback.of_hasPullback f y)
  let l : W ⟶ pullback f y :=
    pullback.lift (fst ≫ g) snd (by rw [Category.assoc, h.w])
  have hsq : IsPullback l fst (pullback.fst f y) g :=
    IsPullback.of_right (by simpa [l] using h.flip) (by simp [l])
      (IsPullback.of_hasPullback f y).flip
  have : IsOpenImmersion l :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsOpenImmersion) hsq.flip
      inferInstance
  exact isReduced_of_isOpenImmersion l

/-- **An affine scheme geometrically reduced over a field has a geometrically reduced ring.** Let
`k` be a field and `A` a `k`-algebra. If the morphism `Spec A → Spec k` is geometrically reduced
(`AlgebraicGeometry.GeometricallyReduced`: every base change to the spectrum of a field is
reduced), then `A` is geometrically reduced over `k` (`Algebra.IsGeometricallyReduced`:
`k̄ ⊗[k] A` is reduced for the algebraic closure `k̄` of `k`). -/
theorem isGeometricallyReduced_of_geometricallyReduced {k A : Type u} [Field k] [CommRing A]
    [Algebra k A] [GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k A)))] :
    Algebra.IsGeometricallyReduced k A := by
  rw [Algebra.isGeometricallyReduced_field_iff]
  have hP : IsReduced (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))) :=
    GeometricallyReduced.geometrically_isReduced _ (pullback.fst _ _) (pullback.snd _ _)
      (IsPullback.of_hasPullback _ _)
  have : IsReduced (Spec (CommRingCat.of (A ⊗[k] AlgebraicClosure k))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso k A (AlgebraicClosure k)).inv
  have hAK : _root_.IsReduced (A ⊗[k] AlgebraicClosure k) := (affine_isReduced_iff _).mp this
  exact isReduced_of_injective (Algebra.TensorProduct.comm k (AlgebraicClosure k) A)
    (Algebra.TensorProduct.comm k (AlgebraicClosure k) A).injective

-- The sections over an affine open `U` of a scheme `X` geometrically reduced over `k`, with the
-- `k`-algebra structure whose spectrum map is `U → X → Spec k`, are geometrically reduced over
-- `k`.
theorem isGeometricallyReduced_sections_of_isAffineOpen {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [GeometricallyReduced f] {U : X.Opens}
    (hU : IsAffineOpen U) [Algebra k Γ(X, U)]
    (hf : Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U))) = hU.fromSpec ≫ f) :
    Algebra.IsGeometricallyReduced k Γ(X, U) := by
  have := hU.isOpenImmersion_fromSpec
  have : GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k Γ(X, U)))) := by
    rw [hf]
    infer_instance
  exact isGeometricallyReduced_of_geometricallyReduced

end AlgebraicGeometry
