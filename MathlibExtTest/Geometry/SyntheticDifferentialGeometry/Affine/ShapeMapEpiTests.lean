/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeMapEpi
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.NormNum

/-!
# Point lifts along a diagonal and a localization

The diagonal polynomial algebra map lifts evaluation at two via the first projection.
Localization at `X` also lifts that evaluation, but it cannot lift evaluation at zero:
the image of `X` has a multiplicative inverse in the localization.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat
open SyntheticDifferentialGeometry.Affine

namespace ShapeMapEpiTests

private abbrev P := Polynomial ℝ
private abbrev S := Localization.Away (Polynomial.X : P)
private abbrev A := CommAlgCat.of ℝ P
private abbrev D := CommAlgCat.of ℝ (P × P)
private abbrev L := CommAlgCat.of ℝ S
private abbrev T := CommAlgCat.of ℝ ℝ
private abbrev stage : Locusᵒᵖ := op (op T)
private abbrev Tred := (reductionFunctor ℝ).obj T
private abbrev q : T ⟶ Tred := (reductionUnit ℝ).app T

private def atReal (a : ℝ) : A ⟶ Tred := ofHom (q.hom.comp (Polynomial.aeval a))
private def diagonal : A ⟶ D := ofHom ((AlgHom.id ℝ P).prod (AlgHom.id ℝ P))
private def first : D ⟶ A := ofHom (AlgHom.fst ℝ P P)
private abbrev diagonalShape := infinitesimalShape.map (uliftYoneda.{0}.map diagonal.op)

/-- The actual shaped diagonal maps the first-projection lift to evaluation at two. -/
example : diagonalShape.app stage (ULift.up (first ≫ atReal 2).op) =
    ULift.up (atReal 2).op ∧
    (diagonalShape.app stage (ULift.up (first ≫ atReal 2).op)).down.unop.hom
      Polynomial.X = q.hom 2 := by
  refine ⟨rfl, ?_⟩
  change q.hom (Polynomial.aeval (2 : ℝ) Polynomial.X) = q.hom 2
  rw [Polynomial.aeval_X]

private def loc : A ⟶ L := ofHom (IsScalarTower.toAlgHom ℝ P S)
private abbrev locShape := infinitesimalShape.map (uliftYoneda.{0}.map loc.op)

example : Function.Injective loc.hom :=
  IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero)

private theorem invertibleAtTwo (m : Submonoid.powers (Polynomial.X : P)) :
    IsUnit (Polynomial.aeval (2 : ℝ) (m : P)) := by
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp m.property
  rw [← hn, map_pow, Polynomial.aeval_X]
  exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℝ) ≠ 0)).pow n

private def liftTwo : L ⟶ Tred :=
  ofHom (q.hom.comp (IsLocalization.liftAlgHom (f := Polynomial.aeval (2 : ℝ)) invertibleAtTwo))

/-- Localization genuinely lifts evaluation at two. -/
example : locShape.app stage (ULift.up liftTwo.op) = ULift.up (atReal 2).op ∧
    (locShape.app stage (ULift.up liftTwo.op)).down.unop.hom Polynomial.X = q.hom 2 := by
  have hl (p : P) : (liftTwo.hom (algebraMap P S p)) = q.hom (Polynomial.aeval (2 : ℝ) p) :=
    congrArg q.hom (IsLocalization.lift_eq invertibleAtTwo p)
  constructor
  · apply ULift.ext
    apply Quiver.Hom.unop_inj
    apply CommAlgCat.hom_ext
    exact AlgHom.ext hl
  · exact (hl Polynomial.X).trans (congrArg q.hom (Polynomial.aeval_X (2 : ℝ)))

private theorem zeroPoint_no_lift (y : (infinitesimalShape.obj
    (uliftYoneda.{0}.obj (op L))).obj stage) :
    locShape.app stage y ≠ ULift.up (atReal 0).op := by
  intro hy
  let g : L ⟶ Tred := y.down.unop
  have hx := congrArg (fun z ↦ z.down.unop.hom (Polynomial.X : P)) hy
  change g.hom (algebraMap P S Polynomial.X) = q.hom (Polynomial.aeval (0 : ℝ) Polynomial.X) at hx
  rw [Polynomial.aeval_X, map_zero] at hx
  let denom : Submonoid.powers (Polynomial.X : P) := ⟨Polynomial.X, ⟨1, pow_one _⟩⟩
  have hmul : IsLocalization.mk' S 1 denom * algebraMap P S Polynomial.X = 1 :=
    (IsLocalization.mk'_spec S 1 denom).trans (map_one _)
  have h := congrArg g.hom hmul
  rw [map_mul, hx, mul_zero, map_one] at h
  have hinj : Function.Injective q.hom := (ConcreteCategory.bijective_of_isIso q).1
  exact zero_ne_one (hinj (by simpa only [map_zero, map_one] using h) : (0 : ℝ) = 1)

private theorem not_epi_locShape : ¬ Epi locShape := by
  intro h
  obtain ⟨y, hy⟩ := (CategoryTheory.epi_iff_surjective (locShape.app stage)).mp
    ((NatTrans.epi_iff_epi_app locShape).mp h stage) (ULift.up (atReal 0).op)
  exact zeroPoint_no_lift y hy

example : Epi diagonalShape := by
  apply (epi_shapeMap_uliftYoneda_iff diagonal).mpr
  refine ⟨⟨⟨(reductionReflector ℝ).map first, ?_⟩⟩⟩
  rw [← Functor.map_comp, show diagonal ≫ first = 𝟙 A from rfl]
  exact (reductionReflector ℝ).map_id A

example : ¬ IsSplitMono ((reductionReflector ℝ).map loc) :=
  fun h ↦ not_epi_locShape ((epi_shapeMap_uliftYoneda_iff loc).mpr h)

end ShapeMapEpiTests
