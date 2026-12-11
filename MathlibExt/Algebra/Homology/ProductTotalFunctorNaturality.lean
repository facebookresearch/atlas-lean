/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalFunctorComparison

/-!
# Naturality of positive product-total comparisons

The comparison commutes with the actual total map of a bicomplex morphism and
with a natural transformation of coefficient functors. Both maps are formed
by the total functor in the opposite category. The proofs use the same
chosen product projections; they do not introduce replacement total models.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace HomologicalComplex₂

private theorem oppositeTotalMap_projection
    {C : Type uC} [Category.{vC} C] [Preadditive C]
    {P Q : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)}
    [P.HasTotal (.down ℤ)] [Q.HasTotal (.down ℤ)] (w : P ⟶ Q)
    (p q n : ℤ) (h : p + q = n) :
    (((HomologicalComplex.unopFunctor C (.down ℤ)).map
        (HomologicalComplex₂.total.map w (.down ℤ)).op).f n) ≫
        P.oppositeTotalProjection p q n h =
      Q.oppositeTotalProjection p q n h ≫ ((w.f p).f q).unop := by
  change ((HomologicalComplex₂.total.map w (.down ℤ)).f n).unop ≫
      (P.ιTotal (.down ℤ) p q n h).unop =
    (Q.ιTotal (.down ℤ) p q n h).unop ≫ ((w.f p).f q).unop
  rw [← unop_comp, HomologicalComplex₂.ιTotal_map, unop_comp]

section InputNaturality

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ : C ⥤ D) [Φ.Additive]
  {P Q : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)}
  [P.HasTotal (.down ℤ)] [Q.HasTotal (.down ℤ)]

local notation "PΦ" =>
  ((Φ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj P
local notation "QΦ" =>
  ((Φ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj Q

variable [PΦ.HasTotal (.down ℤ)] [QΦ.HasTotal (.down ℤ)]
  [∀ n : ℤ, PreservesLimit
    (Discrete.functor (fun r : ℕ => Opposite.unop ((P.X (n - (r : ℤ))).X (r : ℤ)))) Φ]
  [∀ n : ℤ, PreservesLimit
    (Discrete.functor (fun r : ℕ => Opposite.unop ((Q.X (n - (r : ℤ))).X (r : ℤ)))) Φ]

/-- The actual bicomplex map and its coefficient image commute with the
positive product-total comparison. Unop reverses the bicomplex map direction. -/
@[reassoc]
theorem oppositeTotalFunctorIso_naturality
    (hP : ∀ p q : ℤ, q < 0 → IsZero ((P.X p).X q))
    (hQ : ∀ p q : ℤ, q < 0 → IsZero ((Q.X p).X q)) (w : P ⟶ Q) :
    (Φ.mapHomologicalComplex (.up ℤ)).map
        ((HomologicalComplex.unopFunctor C (.down ℤ)).map
          (HomologicalComplex₂.total.map w (.down ℤ)).op) ≫
        (oppositeTotalFunctorIso Φ P hP).hom =
      (oppositeTotalFunctorIso Φ Q hQ).hom ≫
        (HomologicalComplex.unopFunctor D (.down ℤ)).map
          (HomologicalComplex₂.total.map
            (((Φ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).map w)
            (.down ℤ)).op := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (PΦ.oppositeTotalPositiveFanIsLimit
    (fun p q hq => Φ.op.map_isZero (hP p q hq)) n).hom_ext
  intro j
  cases j with
  | mk r =>
    let p : ℤ := n - (r : ℤ)
    have h : p + (r : ℤ) = n := by dsimp [p]; omega
    let u := (HomologicalComplex.unopFunctor C (.down ℤ)).map
      (HomologicalComplex₂.total.map w (.down ℤ)).op
    let v := (HomologicalComplex.unopFunctor D (.down ℤ)).map
      (HomologicalComplex₂.total.map
        (((Φ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).map w)
        (.down ℤ)).op
    change (Φ.map (u.f n) ≫ (oppositeTotalFunctorIso Φ P hP).hom.f n) ≫
        PΦ.oppositeTotalProjection p (r : ℤ) n h =
      ((oppositeTotalFunctorIso Φ Q hQ).hom.f n ≫ v.f n) ≫
        PΦ.oppositeTotalProjection p (r : ℤ) n h
    simp only [oppositeTotalFunctorIso_hom_f, Category.assoc]
    rw [oppositeTotalFunctorXIso_hom_projection Φ P hP p (r : ℤ) n h,
      ← Φ.map_comp, oppositeTotalMap_projection, Φ.map_comp]
    have hv : v.f n ≫ PΦ.oppositeTotalProjection p (r : ℤ) n h =
        QΦ.oppositeTotalProjection p (r : ℤ) n h ≫ Φ.map (((w.f p).f (r : ℤ)).unop) :=
      oppositeTotalMap_projection
        (((Φ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).map w)
        p (r : ℤ) n h
    rw [hv, ← Category.assoc,
      oppositeTotalFunctorXIso_hom_projection Φ Q hQ p (r : ℤ) n h]

end InputNaturality

section CoefficientNaturality

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (α : Φ ⟶ Ψ)
  (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [P.HasTotal (.down ℤ)]

local notation "PΦ" =>
  ((Φ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj P
local notation "PΨ" =>
  ((Ψ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj P

variable [PΦ.HasTotal (.down ℤ)] [PΨ.HasTotal (.down ℤ)]
  [∀ n : ℤ, PreservesLimit
    (Discrete.functor (fun r : ℕ => Opposite.unop ((P.X (n - (r : ℤ))).X (r : ℤ)))) Φ]
  [∀ n : ℤ, PreservesLimit
    (Discrete.functor (fun r : ℕ => Opposite.unop ((P.X (n - (r : ℤ))).X (r : ℤ)))) Ψ]

/-- Coefficient naturality uses the actual mapped bicomplex transformation,
followed by totalization and passage from the opposite category. -/
@[reassoc]
theorem oppositeTotalFunctorIso_coefficient_naturality
    (hz : ∀ p q : ℤ, q < 0 → IsZero ((P.X p).X q)) :
    (α.mapHomologicalComplex (.up ℤ)).app P.oppositeTotalComplex ≫
        (oppositeTotalFunctorIso Ψ P hz).hom =
      (oppositeTotalFunctorIso Φ P hz).hom ≫
        (HomologicalComplex.unopFunctor D (.down ℤ)).map
          (HomologicalComplex₂.total.map
            (((α.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).app P)
            (.down ℤ)).op := by
  apply HomologicalComplex.hom_ext
  intro n
  apply (PΨ.oppositeTotalPositiveFanIsLimit
    (fun p q hq => Ψ.op.map_isZero (hz p q hq)) n).hom_ext
  intro j
  cases j with
  | mk r =>
    let p : ℤ := n - (r : ℤ)
    have h : p + (r : ℤ) = n := by dsimp [p]; omega
    let w := (((α.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).app P)
    let v := (HomologicalComplex.unopFunctor D (.down ℤ)).map
      (HomologicalComplex₂.total.map w (.down ℤ)).op
    change (α.app (P.oppositeTotalComplex.X n) ≫
        (oppositeTotalFunctorIso Ψ P hz).hom.f n) ≫
        PΨ.oppositeTotalProjection p (r : ℤ) n h =
      ((oppositeTotalFunctorIso Φ P hz).hom.f n ≫ v.f n) ≫
        PΨ.oppositeTotalProjection p (r : ℤ) n h
    simp only [oppositeTotalFunctorIso_hom_f, Category.assoc]
    rw [oppositeTotalFunctorXIso_hom_projection Ψ P hz p (r : ℤ) n h,
      ← α.naturality]
    have hv : v.f n ≫ PΨ.oppositeTotalProjection p (r : ℤ) n h =
        PΦ.oppositeTotalProjection p (r : ℤ) n h ≫
          α.app (Opposite.unop ((P.X p).X (r : ℤ))) :=
      oppositeTotalMap_projection w p (r : ℤ) n h
    rw [hv, ← Category.assoc,
      oppositeTotalFunctorXIso_hom_projection Φ P hz p (r : ℤ) n h]

end CoefficientNaturality

end HomologicalComplex₂
