/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Target pullbacks of relative spectrum points

For a fixed external algebra, relative spectrum points vary covariantly in the
internal target ring. A scalar-compatible square of ring morphisms that is a
pullback on carriers induces a pullback of the relative spectrum presheaves.
This only uses the supplied carrier pullback and does not assert that limits of
commutative ring objects are created by the carrier functor.
-/

public noncomputable section

namespace CategoryTheory.WeilSpectrum

open Limits MonoidalCategory CartesianMonoidalCategory Opposite
open scoped CommRingObj RingObj

universe u v w wK

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {k : Type wK} [CommRing k]

private def stageTargetMap {R S : CommRingObjCat C}
    (σ : k →+* (𝟙_ C ⟶ R.X)) (τ : k →+* (𝟙_ C ⟶ S.X))
    (f : R ⟶ S) (hf : ∀ a, σ a ≫ f.hom = τ a) (T : C) :
    letI := PolynomialLocus.scalarAlgebra R.X σ T
    letI := PolynomialLocus.scalarAlgebra S.X τ T
    (T ⟶ R.X) →ₐ[k] (T ⟶ S.X) := by
  letI := PolynomialLocus.scalarAlgebra R.X σ T
  letI := PolynomialLocus.scalarAlgebra S.X τ T
  exact { ((yonedaCommRing.map f).app (op T)).hom with
    commutes' := fun a ↦ by
      change (toUnit T ≫ σ a) ≫ f.hom = toUnit T ≫ τ a
      rw [Category.assoc, hf] }

variable (W : Type w) [CommRing W] [Algebra k W]

/-- A ring-object map respecting the global scalars sends relative spectrum points to points
in its target by postcomposition on generalized elements. -/
def targetMap {R S : CommRingObjCat C}
    (σ : k →+* (𝟙_ C ⟶ R.X)) (τ : k →+* (𝟙_ C ⟶ S.X))
    (f : R ⟶ S) (hf : ∀ a, σ a ≫ f.hom = τ a) :
    presheaf σ W ⟶ presheaf τ W where
  app T := by
    letI := PolynomialLocus.scalarAlgebra R.X σ T.unop
    letI := PolynomialLocus.scalarAlgebra S.X τ T.unop
    exact TypeCat.ofHom (fun x ↦ (stageTargetMap σ τ f hf T.unop).comp x)
  naturality U V q := by
    apply ConcreteCategory.hom_ext
    intro x
    let := PolynomialLocus.scalarAlgebra S.X τ V.unop
    apply AlgHom.ext
    intro a
    change (q.unop ≫ x a) ≫ f.hom = q.unop ≫ x a ≫ f.hom
    exact Category.assoc _ _ _

/-- The induced map on relative spectrum points evaluates an algebra element and then
composes with the original carrier map. -/
@[simp]
theorem targetMap_app_apply {R S : CommRingObjCat C}
    (σ : k →+* (𝟙_ C ⟶ R.X)) (τ : k →+* (𝟙_ C ⟶ S.X))
    (f : R ⟶ S) (hf : ∀ a, σ a ≫ f.hom = τ a) {T : C}
    (x : PointHom σ W T) (a : W) :
    ((targetMap W σ τ f hf).app (op T) x : PointHom τ W T) a = x a ≫ f.hom := by
  unfold targetMap
  rfl

section Pullback

variable {P R S A : CommRingObjCat C} {p : P ⟶ R} {q : P ⟶ S} {f : R ⟶ A} {g : S ⟶ A}
  (σP : k →+* (𝟙_ C ⟶ P.X)) (σR : k →+* (𝟙_ C ⟶ R.X)) (σS : k →+* (𝟙_ C ⟶ S.X))
  (σA : k →+* (𝟙_ C ⟶ A.X))
  (hp : ∀ a, σP a ≫ p.hom = σR a) (hq : ∀ a, σP a ≫ q.hom = σS a)
  (hf : ∀ a, σR a ≫ f.hom = σA a) (hg : ∀ a, σS a ≫ g.hom = σA a)
  (h : IsPullback p.hom q.hom f.hom g.hom)

private def pairedPoint {T : C} (x : PointHom σR W T) (y : PointHom σS W T)
    (hxy : ∀ a, x a ≫ f.hom = y a ≫ g.hom) : PointHom σP W T := by
  letI := PolynomialLocus.scalarAlgebra P.X σP T
  letI := PolynomialLocus.scalarAlgebra R.X σR T
  letI := PolynomialLocus.scalarAlgebra S.X σS T
  let l := stageTargetMap σP σR p hp T
  let r := stageTargetMap σP σS q hq T
  let z (a : W) := h.lift (x a) (y a) (hxy a)
  have hl (a : W) : l (z a) = x a := h.lift_fst _ _ _
  have hr (a : W) : r (z a) = y a := h.lift_snd _ _ _
  refine
    { toFun := z
      map_zero' := ?zero
      map_one' := ?one
      map_add' := ?add
      map_mul' := ?mul
      commutes' := ?scalar }
  case zero =>
    apply h.hom_ext
    · change l (z 0) = l 0
      rw [hl, map_zero, map_zero]
    · change r (z 0) = r 0
      rw [hr, map_zero, map_zero]
  case one =>
    apply h.hom_ext
    · change l (z 1) = l 1
      rw [hl, map_one, map_one]
    · change r (z 1) = r 1
      rw [hr, map_one, map_one]
  case add =>
    intro a b
    apply h.hom_ext
    · change l (z (a + b)) = l (z a + z b)
      rw [hl, map_add, map_add, hl, hl]
    · change r (z (a + b)) = r (z a + z b)
      rw [hr, map_add, map_add, hr, hr]
  case mul =>
    intro a b
    apply h.hom_ext
    · change l (z (a * b)) = l (z a * z b)
      rw [hl, map_mul, map_mul, hl, hl]
    · change r (z (a * b)) = r (z a * z b)
      rw [hr, map_mul, map_mul, hr, hr]
  case scalar =>
    intro a
    apply h.hom_ext
    · change l (z (algebraMap k W a)) = l (algebraMap k (T ⟶ P.X) a)
      exact (hl _).trans ((x.commutes a).trans (l.commutes a).symm)
    · change r (z (algebraMap k W a)) = r (algebraMap k (T ⟶ P.X) a)
      exact (hr _).trans ((y.commutes a).trans (r.commutes a).symm)

include h in
/-- A scalar-compatible square that is a pullback on ring carriers induces an actual
pullback of relative spectrum presheaves for the fixed external algebra `W`. At each
stage the projections are literal postcomposition by `p.hom` and `q.hom`, and each
compatible pair lifts by the given carrier pullback. -/
theorem targetIsPullback : IsPullback
    (targetMap W σP σR p hp) (targetMap W σP σS q hq)
    (targetMap W σR σA f hf) (targetMap W σS σA g hg) := by
  apply IsPullback.of_forall_isPullback_app
  intro T
  let := PolynomialLocus.scalarAlgebra P.X σP T.unop
  let := PolynomialLocus.scalarAlgebra R.X σR T.unop
  let := PolynomialLocus.scalarAlgebra S.X σS T.unop
  let := PolynomialLocus.scalarAlgebra A.X σA T.unop
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    apply AlgHom.ext
    intro a
    change (x a ≫ p.hom) ≫ f.hom = (x a ≫ q.hom) ≫ g.hom
    rw [Category.assoc, Category.assoc, h.w]
  · intro x y ⟨h₁, h₂⟩
    apply AlgHom.ext
    intro a
    apply h.hom_ext
    · exact congrArg (fun z : PointHom σR W T.unop ↦ z a) h₁
    · exact congrArg (fun z : PointHom σS W T.unop ↦ z a) h₂
  · intro x y hxy
    have hxy' (a : W) : x a ≫ f.hom = y a ≫ g.hom :=
      congrArg (fun z : PointHom σA W T.unop ↦ z a) hxy
    refine ⟨pairedPoint W σP σR σS hp hq h x y hxy', ?_, ?_⟩
    · exact AlgHom.ext (fun a ↦ h.lift_fst (x a) (y a) (hxy' a))
    · exact AlgHom.ext (fun a ↦ h.lift_snd (x a) (y a) (hxy' a))

end Pullback

end CategoryTheory.WeilSpectrum
