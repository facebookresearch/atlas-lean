/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ProductTotalPositiveDegree
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive functors and positive product totals

The unop of an integer coproduct total in the opposite category is a product
total with its original degree labels. When negative resolution cells vanish,
its actual positive diagonal cone is limiting. An additive functor preserving
these particular limits therefore gives an isomorphism to the total of the
mapped bicomplex. The differential retains the first-coordinate sign of the
original total.

Only the two actual totals and preservation of their positive diagonal limits
are required. Preservation of all countable products is sufficient, and an
additive right adjoint has this preservation property. No exactness, flatness,
horizontal bound or augmentation quasi-isomorphism is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (Φ : C ⥤ D) [Φ.Additive]
  (P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [P.HasTotal (.down ℤ)]

local notation "PΦ" =>
  ((Φ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj P

/-- An additive right adjoint supplies the mapped actual total. Its opposite
preserves the original diagonal coproducts, so no target product-existence
or exactness assumption is needed for this specialization. -/
theorem hasTotal_mapOppositeBicomplex_of_rightAdjoint [Φ.IsRightAdjoint] :
    PΦ.HasTotal (.down ℤ) := by
  intro n
  let I := {i : ℤ × ℤ //
    ComplexShape.π (.down ℤ) (.down ℤ) (.down ℤ) i = n}
  let X : I → Cᵒᵖ := fun i => (P.X i.val.1).X i.val.2
  letI : HasCoproduct X := (inferInstance : P.HasTotal (.down ℤ)) n
  change HasCoproduct (fun i : I => Φ.op.obj (X i))
  let c : Cofan (fun i : I => Φ.op.obj (X i)) :=
    Cofan.mk (Φ.op.obj (∐ X)) (fun i => Φ.op.map (Sigma.ι X i))
  have hc : IsColimit c :=
    isColimitCofanMkObjOfIsColimit Φ.op X (Sigma.ι X) (coproductIsCoproduct X)
  exact HasColimit.mk ⟨{ cocone := c, isColimit := hc }⟩

variable [PΦ.HasTotal (.down ℤ)]

private theorem mappedNegativeCellIsZero
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r))
    (q r : ℤ) (hr : r < 0) : IsZero ((PΦ.X q).X r) :=
  Φ.op.map_isZero (hz q r hr)

variable [∀ n : ℤ, PreservesLimit
  (Discrete.functor (fun r : ℕ => Opposite.unop ((P.X (n - (r : ℤ))).X (r : ℤ)))) Φ]

private def mappedPositiveFan (n : ℤ) :
    Fan (fun r : ℕ => Φ.obj (Opposite.unop ((P.X (n - (r : ℤ))).X (r : ℤ)))) :=
  Fan.mk (Φ.obj (P.oppositeTotalComplex.X n))
    (fun r => Φ.map (P.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega)))

private def mappedPositiveFanIsLimit
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r)) (n : ℤ) :
    IsLimit (mappedPositiveFan Φ P n) :=
  isLimitFanMkObjOfIsLimit Φ
    (fun r : ℕ => Opposite.unop ((P.X (n - (r : ℤ))).X (r : ℤ)))
    (fun r => P.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega))
    (P.oppositeTotalPositiveFanIsLimit hz n)

/-- Preservation of the actual positive diagonal product identifies the two
total objects in degree `n`. Both objects are the chosen total objects. -/
def oppositeTotalFunctorXIso
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r)) (n : ℤ) :
    Φ.obj (P.oppositeTotalComplex.X n) ≅ PΦ.oppositeTotalComplex.X n :=
  IsLimit.conePointUniqueUpToIso
    (mappedPositiveFanIsLimit Φ P hz n)
    (PΦ.oppositeTotalPositiveFanIsLimit (mappedNegativeCellIsZero Φ P hz) n)

@[reassoc]
theorem oppositeTotalFunctorXIso_hom_positiveProjection
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r)) (n : ℤ) (r : ℕ) :
    (oppositeTotalFunctorXIso Φ P hz n).hom ≫
        PΦ.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega) =
      Φ.map (P.oppositeTotalProjection (n - (r : ℤ)) (r : ℤ) n (by omega)) :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (mappedPositiveFanIsLimit Φ P hz n)
    (PΦ.oppositeTotalPositiveFanIsLimit (mappedNegativeCellIsZero Φ P hz) n)
    (Discrete.mk r)

/-- The comparison preserves every original projection, including the zero
negative-resolution coordinates. -/
@[reassoc]
theorem oppositeTotalFunctorXIso_hom_projection
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r))
    (q r n : ℤ) (h : q + r = n) :
    (oppositeTotalFunctorXIso Φ P hz n).hom ≫ PΦ.oppositeTotalProjection q r n h =
      Φ.map (P.oppositeTotalProjection q r n h) := by
  by_cases hr : 0 ≤ r
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = r :=
      ⟨r.toNat, Int.toNat_of_nonneg hr⟩
    subst r
    have hq : q = n - (s : ℤ) := by omega
    subst q
    exact oppositeTotalFunctorXIso_hom_positiveProjection Φ P hz n s
  · apply Quiver.Hom.op_inj
    exact (mappedNegativeCellIsZero Φ P hz q r (by omega)).eq_of_src _ _

/-- The inverse comparison preserves the mapped original projections. -/
@[reassoc]
theorem oppositeTotalFunctorXIso_inv_map_projection
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r))
    (q r n : ℤ) (h : q + r = n) :
    (oppositeTotalFunctorXIso Φ P hz n).inv ≫
        Φ.map (P.oppositeTotalProjection q r n h) =
      PΦ.oppositeTotalProjection q r n h := by
  rw [← oppositeTotalFunctorXIso_hom_projection Φ P hz q r n h,
    ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem map_units_smul {X Y : C} (a : ℤˣ) (f : X ⟶ Y) :
    Φ.map (a • f) = a • Φ.map f := by
  change Φ.map (a.val • f) = a.val • Φ.map f
  exact Φ.map_zsmul

private theorem comp_units_smul {X Y Z : D} (a : ℤˣ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    f ≫ (a • g) = a • (f ≫ g) := by
  change f ≫ (a.val • g) = a.val • (f ≫ g)
  exact Preadditive.comp_zsmul f g a.val

private theorem oppositeTotalFunctorXIso_comm
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r)) (n : ℤ) :
    (oppositeTotalFunctorXIso Φ P hz n).hom ≫ PΦ.oppositeTotalComplex.d n (n + 1) =
      Φ.map (P.oppositeTotalComplex.d n (n + 1)) ≫
        (oppositeTotalFunctorXIso Φ P hz (n + 1)).hom := by
  apply (PΦ.oppositeTotalPositiveFanIsLimit (mappedNegativeCellIsZero Φ P hz)
    (n + 1)).hom_ext
  intro j
  cases j with
  | mk r =>
    let q : ℤ := n + 1 - (r : ℤ)
    have h : q + (r : ℤ) = n + 1 := by dsimp [q]; omega
    have hh : q - 1 + (r : ℤ) = n := by omega
    have hv : q + ((r : ℤ) - 1) = n := by omega
    have ht := PΦ.oppositeTotal_d_projection q (r : ℤ) n h
    change PΦ.oppositeTotalComplex.d n (n + 1) ≫
        PΦ.oppositeTotalProjection q (r : ℤ) (n + 1) h =
      PΦ.oppositeTotalProjection (q - 1) (r : ℤ) n hh ≫
          Φ.map (((P.d q (q - 1)).f (r : ℤ)).unop) +
        (ComplexShape.down ℤ).ε q •
          (PΦ.oppositeTotalProjection q ((r : ℤ) - 1) n hv ≫
            Φ.map (((P.X q).d (r : ℤ) ((r : ℤ) - 1)).unop)) at ht
    have hs := P.oppositeTotal_d_projection q (r : ℤ) n h
    change ((oppositeTotalFunctorXIso Φ P hz n).hom ≫
        PΦ.oppositeTotalComplex.d n (n + 1)) ≫
          PΦ.oppositeTotalProjection q (r : ℤ) (n + 1) h =
      (Φ.map (P.oppositeTotalComplex.d n (n + 1)) ≫
        (oppositeTotalFunctorXIso Φ P hz (n + 1)).hom) ≫
          PΦ.oppositeTotalProjection q (r : ℤ) (n + 1) h
    simp only [Category.assoc]
    calc
      (oppositeTotalFunctorXIso Φ P hz n).hom ≫
          (PΦ.oppositeTotalComplex.d n (n + 1) ≫
            PΦ.oppositeTotalProjection q (r : ℤ) (n + 1) h) =
        (oppositeTotalFunctorXIso Φ P hz n).hom ≫
          (PΦ.oppositeTotalProjection (q - 1) (r : ℤ) n hh ≫
              Φ.map (((P.d q (q - 1)).f (r : ℤ)).unop) +
            (ComplexShape.down ℤ).ε q •
              (PΦ.oppositeTotalProjection q ((r : ℤ) - 1) n hv ≫
                Φ.map (((P.X q).d (r : ℤ) ((r : ℤ) - 1)).unop))) :=
        congrArg (fun f => (oppositeTotalFunctorXIso Φ P hz n).hom ≫ f) ht
      _ = Φ.map (P.oppositeTotalProjection (q - 1) (r : ℤ) n hh) ≫
            Φ.map (((P.d q (q - 1)).f (r : ℤ)).unop) +
          (ComplexShape.down ℤ).ε q •
            (Φ.map (P.oppositeTotalProjection q ((r : ℤ) - 1) n hv) ≫
              Φ.map (((P.X q).d (r : ℤ) ((r : ℤ) - 1)).unop)) := by
        rw [Preadditive.comp_add, comp_units_smul, ← Category.assoc,
          oppositeTotalFunctorXIso_hom_projection Φ P hz (q - 1) (r : ℤ) n hh,
          ← Category.assoc,
          oppositeTotalFunctorXIso_hom_projection Φ P hz q ((r : ℤ) - 1) n hv]
      _ = Φ.map (P.oppositeTotalProjection (q - 1) (r : ℤ) n hh ≫
            ((P.d q (q - 1)).f (r : ℤ)).unop +
          (ComplexShape.down ℤ).ε q •
            (P.oppositeTotalProjection q ((r : ℤ) - 1) n hv ≫
              ((P.X q).d (r : ℤ) ((r : ℤ) - 1)).unop)) := by
        rw [Φ.map_add, map_units_smul, Φ.map_comp, Φ.map_comp]
      _ = Φ.map (P.oppositeTotalComplex.d n (n + 1) ≫
          P.oppositeTotalProjection q (r : ℤ) (n + 1) h) := congrArg Φ.map hs.symm
      _ = Φ.map (P.oppositeTotalComplex.d n (n + 1)) ≫
          ((oppositeTotalFunctorXIso Φ P hz (n + 1)).hom ≫
            PΦ.oppositeTotalProjection q (r : ℤ) (n + 1) h) := by
        rw [oppositeTotalFunctorXIso_hom_projection Φ P hz q (r : ℤ) (n + 1) h,
          Φ.map_comp]

/-- An additive functor preserving the actual positive diagonal products commutes
with the chosen product total as a cochain complex, with its original signs. -/
def oppositeTotalFunctorIso
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r)) :
    (Φ.mapHomologicalComplex (.up ℤ)).obj P.oppositeTotalComplex ≅
      PΦ.oppositeTotalComplex :=
  HomologicalComplex.Hom.isoOfComponents
    (oppositeTotalFunctorXIso Φ P hz)
    (by
      intro i j hij
      change i + 1 = j at hij
      subst j
      exact oppositeTotalFunctorXIso_comm Φ P hz i)

@[simp]
theorem oppositeTotalFunctorIso_hom_f
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r)) (n : ℤ) :
    (oppositeTotalFunctorIso Φ P hz).hom.f n =
      (oppositeTotalFunctorXIso Φ P hz n).hom := rfl

@[simp]
theorem oppositeTotalFunctorIso_inv_f
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r)) (n : ℤ) :
    (oppositeTotalFunctorIso Φ P hz).inv.f n =
      (oppositeTotalFunctorXIso Φ P hz n).inv := rfl

/-- The cochain comparison preserves every original total projection. -/
@[reassoc]
theorem oppositeTotalFunctorIso_hom_f_projection
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r))
    (q r n : ℤ) (h : q + r = n) :
    (oppositeTotalFunctorIso Φ P hz).hom.f n ≫ PΦ.oppositeTotalProjection q r n h =
      Φ.map (P.oppositeTotalProjection q r n h) :=
  oppositeTotalFunctorXIso_hom_projection Φ P hz q r n h

/-- Differential readouts after the comparison are the coefficient images of
the original differential readouts, with the same two signed terms. -/
@[reassoc]
theorem oppositeTotalFunctorIso_hom_d_projection
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r))
    (q r n m : ℤ) (h : q + r = m) :
    (oppositeTotalFunctorIso Φ P hz).hom.f n ≫ PΦ.oppositeTotalComplex.d n m ≫
        PΦ.oppositeTotalProjection q r m h =
      Φ.map (P.oppositeTotalComplex.d n m ≫ P.oppositeTotalProjection q r m h) := by
  have hc : (oppositeTotalFunctorIso Φ P hz).hom.f n ≫ PΦ.oppositeTotalComplex.d n m =
      Φ.map (P.oppositeTotalComplex.d n m) ≫
        (oppositeTotalFunctorIso Φ P hz).hom.f m :=
    (oppositeTotalFunctorIso Φ P hz).hom.comm n m
  rw [← Category.assoc, hc, Category.assoc,
    oppositeTotalFunctorIso_hom_f_projection Φ P hz q r m h, ← Φ.map_comp]

/-- An independently chosen input and coordinate reader give the same
differential readback before and after the coefficient comparison. -/
theorem oppositeTotalFunctorIso_read_d_projection
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r))
    {X Y : C} (q r n m : ℤ) (h : q + r = m)
    (u : X ⟶ P.oppositeTotalComplex.X n) (v : Opposite.unop ((P.X q).X r) ⟶ Y) :
    Φ.map u ≫ (oppositeTotalFunctorIso Φ P hz).hom.f n ≫
        PΦ.oppositeTotalComplex.d n m ≫ PΦ.oppositeTotalProjection q r m h ≫ Φ.map v =
      Φ.map (u ≫ P.oppositeTotalComplex.d n m ≫ P.oppositeTotalProjection q r m h ≫ v) := by
  calc
    _ = Φ.map u ≫ ((oppositeTotalFunctorIso Φ P hz).hom.f n ≫
          PΦ.oppositeTotalComplex.d n m ≫ PΦ.oppositeTotalProjection q r m h) ≫
          Φ.map v := by simp only [Category.assoc]
    _ = Φ.map u ≫ Φ.map (P.oppositeTotalComplex.d n m ≫
          P.oppositeTotalProjection q r m h) ≫ Φ.map v := by
        rw [oppositeTotalFunctorIso_hom_d_projection Φ P hz q r n m h]
    _ = _ := by simp only [Φ.map_comp, Category.assoc]

/-- The inverse comparison preserves the coefficient image of each projection. -/
@[reassoc]
theorem oppositeTotalFunctorIso_inv_f_map_projection
    (hz : ∀ q r : ℤ, r < 0 → IsZero ((P.X q).X r))
    (q r n : ℤ) (h : q + r = n) :
    (oppositeTotalFunctorIso Φ P hz).inv.f n ≫
        Φ.map (P.oppositeTotalProjection q r n h) =
      PΦ.oppositeTotalProjection q r n h :=
  oppositeTotalFunctorXIso_inv_map_projection Φ P hz q r n h

end HomologicalComplex₂
