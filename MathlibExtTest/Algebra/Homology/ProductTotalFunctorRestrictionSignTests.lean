/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ProductTotalFunctorNaturality
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Restriction of scalars on an actual infinite positive product total

The horizontal complex is unbounded and has a nonzero square-zero matrix in
every integer degree. Every nonnegative resolution cell is the two-coordinate
`ZMod 4` module. Its actual product total therefore has infinitely many nonzero
diagonal cells in each degree. The resolution differential from zero to one is
the identity. At original coordinate one the signed readout is minus
the input, which distinguishes three from one and zero in `ZMod 4`.

Restriction of scalars to integers is a right adjoint. Its product
comparison reads the same signed value, although the coefficient module has
nonzero four-torsion. The coefficient transformation is the actual scalar-two
natural transformation; its induced total map is read through the comparison.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace MathlibExtTest.ProductTotalFunctorRestrictionSigns

private abbrev R := ZMod 4
private abbrev C := ModuleCat.{0} R
private abbrev D := ModuleCat.{0} ℤ
private abbrev M : C := ModuleCat.of R (R × R)
private abbrev Φ : C ⥤ D := ModuleCat.restrictScalars (Int.castRingHom R)

private def nilpotentLinear : (R × R) →ₗ[R] (R × R) where
  toFun x := (0, x.1)
  map_add' x y := by ext <;> simp
  map_smul' a x := by ext <;> simp

private def N : M ⟶ M := ModuleCat.ofHom nilpotentLinear

private theorem N_square : N ≫ N = 0 := by
  apply ModuleCat.hom_injective
  ext x
  rfl

private def V₀ : ChainComplex Cᵒᵖ ℕ :=
  ChainComplex.of (fun _ => Opposite.op M)
    (fun r => if r = 0 then 𝟙 _ else 0)
    (by
      intro r
      have h : r + 1 ≠ 0 := by omega
      simp [h])

private def N₀ : V₀ ⟶ V₀ where
  f _ := N.op
  comm' i j hij := by
    change j + 1 = i at hij
    subst i
    by_cases hj : j = 0 <;> simp [V₀, ChainComplex.of_d, hj]

private theorem N₀_square : N₀ ≫ N₀ = 0 := by
  apply HomologicalComplex.hom_ext
  intro r
  change N.op ≫ N.op = (0 : Opposite.op M ⟶ Opposite.op M)
  rw [← op_comp, N_square, op_zero]

private abbrev e : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  ComplexShape.embeddingUpNat.op

private abbrev V : ChainComplex Cᵒᵖ ℤ := V₀.extend e
private abbrev NV : V ⟶ V := HomologicalComplex.extendMap N₀ e

private theorem NV_square : NV ≫ NV = 0 := by
  change HomologicalComplex.extendMap N₀ e ≫ HomologicalComplex.extendMap N₀ e = 0
  rw [← HomologicalComplex.extendMap_comp, N₀_square, HomologicalComplex.extendMap_zero]

private def P : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ) :=
  ChainComplex.of (fun _ : ℤ => V) (fun _ => NV) (by intro n; exact NV_square)

private instance instPHasTotal : P.HasTotal (.down ℤ) := fun _ => by infer_instance

private theorem P_negative (q r : ℤ) (hr : r < 0) : IsZero ((P.X q).X r) := by
  change IsZero (V.X r)
  exact V₀.isZero_extend_X e r (fun n hn => by
    change (n : ℤ) = r at hn
    omega)

private abbrev chart (r : ℕ) : V.X (r : ℤ) ≅ Opposite.op M :=
  V₀.extendXIso e (i := r) (i' := (r : ℤ)) rfl

private def cell (q : ℤ) (r : ℕ) : M ≅ Opposite.unop ((P.X q).X (r : ℤ)) where
  hom := (chart r).hom.unop
  inv := (chart r).inv.unop
  hom_inv_id := by rw [← unop_comp, Iso.inv_hom_id, unop_id]
  inv_hom_id := by rw [← unop_comp, Iso.hom_inv_id, unop_id]

private theorem vertical_read :
    (cell 1 0).hom ≫ ((P.X 1).d 1 0).unop ≫ (cell 1 1).inv = 𝟙 M := by
  have h₀ : V₀.d 1 0 = 𝟙 (Opposite.op M) := by simp [V₀, ChainComplex.of_d]
  have h := V₀.extend_d_eq e (i := 1) (j := 0) (i' := 1) (j' := 0) rfl rfl
  have h' : ((P.X 1).d 1 0).unop = (cell 1 0).inv ≫ (cell 1 1).hom := by
    change (V.d 1 0).unop = (chart 0).inv.unop ≫ (chart 1).hom.unop
    rw [h, h₀, Category.id_comp, unop_comp]
  rw [h']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]

private theorem horizontal_read :
    (cell 1 0).hom ≫ ((P.d 2 1).f 0).unop ≫ (cell 2 0).inv = N := by
  have h := HomologicalComplex.extendMap_f N₀ e (i := 0) (i' := (0 : ℤ)) rfl
  have h' : ((P.d 2 1).f 0).unop = (cell 1 0).inv ≫ N ≫ (cell 2 0).hom := by
    change (NV.f 0).unop = (chart 0).inv.unop ≫ N ≫ (chart 0).hom.unop
    rw [h, unop_comp, unop_comp]
    simp only [Category.assoc]
  rw [h']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

private def inputFan : Fan
    (fun r : ℕ => Opposite.unop ((P.X (1 - (r : ℤ))).X (r : ℤ))) :=
  Fan.mk M (fun r => if r = 0 then (cell (1 - (r : ℤ)) r).hom else 0)

private def input : M ⟶ P.oppositeTotalComplex.X 1 :=
  (P.oppositeTotalPositiveFanIsLimit P_negative 1).lift inputFan

private theorem input_projection (r : ℕ) :
    input ≫ P.oppositeTotalProjection (1 - (r : ℤ)) (r : ℤ) 1 (by omega) =
      if r = 0 then (cell (1 - (r : ℤ)) r).hom else 0 :=
  (P.oppositeTotalPositiveFanIsLimit P_negative 1).fac inputFan (Discrete.mk r)

private theorem input_zero : input ≫ P.oppositeTotalProjection 1 0 1 (by omega) =
    (cell 1 0).hom := by simpa using input_projection 0

private theorem input_one : input ≫ P.oppositeTotalProjection 0 1 1 (by omega) = 0 :=
  by simpa using input_projection 1

private theorem input_negative : input ≫ P.oppositeTotalProjection 2 (-1) 1 (by omega) = 0 := by
  apply Quiver.Hom.op_inj
  exact (P_negative 2 (-1) (by omega)).eq_of_src _ _

private def signedRead : M ⟶ M :=
  input ≫ P.oppositeTotalComplex.d 1 2 ≫
    P.oppositeTotalProjection 1 1 2 rfl ≫ (cell 1 1).inv

private theorem signedRead_eq : signedRead = -(𝟙 M) := by
  calc
    signedRead = (input ≫ (P.oppositeTotalComplex.d 1 2 ≫
        P.oppositeTotalProjection 1 1 2 rfl)) ≫ (cell 1 1).inv :=
      by simp only [signedRead, Category.assoc]
    _ = (input ≫ (P.oppositeTotalProjection 0 1 1 (by omega) ≫
          ((P.d 1 0).f 1).unop + (ComplexShape.down ℤ).ε 1 •
          (P.oppositeTotalProjection 1 0 1 (by omega) ≫ ((P.X 1).d 1 0).unop))) ≫
          (cell 1 1).inv := by rw [P.oppositeTotal_d_projection 1 1 1 rfl]
    _ = ((ComplexShape.down ℤ).ε 1 •
        ((cell 1 0).hom ≫ ((P.X 1).d 1 0).unop)) ≫ (cell 1 1).inv := by
      rw [Preadditive.comp_add, Linear.comp_units_smul, ← Category.assoc input,
        input_one, zero_comp, zero_add, ← Category.assoc input, input_zero]
    _ = (ComplexShape.down ℤ).ε 1 •
        ((cell 1 0).hom ≫ ((P.X 1).d 1 0).unop ≫ (cell 1 1).inv) := by
      rw [Linear.units_smul_comp]
      simp only [Category.assoc]
    _ = (ComplexShape.down ℤ).ε 1 • (𝟙 M) := by rw [vertical_read]
    _ = -(𝟙 M) := by simp [ComplexShape.ε_down_ℤ]

private def firstRead : M ⟶ M :=
  input ≫ P.oppositeTotalComplex.d 1 2 ≫
    P.oppositeTotalProjection 2 0 2 (by omega) ≫ (cell 2 0).inv

private theorem firstRead_eq : firstRead = N := by
  calc
    firstRead = (input ≫ (P.oppositeTotalComplex.d 1 2 ≫
        P.oppositeTotalProjection 2 0 2 (by omega))) ≫ (cell 2 0).inv :=
      by simp only [firstRead, Category.assoc]
    _ = (input ≫ (P.oppositeTotalProjection 1 0 1 (by omega) ≫
          ((P.d 2 1).f 0).unop + (ComplexShape.down ℤ).ε 2 •
          (P.oppositeTotalProjection 2 (-1) 1 (by omega) ≫ ((P.X 2).d 0 (-1)).unop))) ≫
          (cell 2 0).inv := by rw [P.oppositeTotal_d_projection 2 0 1 (by omega)]
    _ = ((cell 1 0).hom ≫ ((P.d 2 1).f 0).unop) ≫ (cell 2 0).inv := by
      rw [Preadditive.comp_add, Linear.comp_units_smul, ← Category.assoc input,
        input_zero, ← Category.assoc input, input_negative, zero_comp,
        smul_zero, add_zero]
    _ = N := by simpa only [Category.assoc] using horizontal_read

private abbrev PΦ :=
  ((Φ.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex (.down ℤ)).obj P

private instance instMappedPHasTotal : PΦ.HasTotal (.down ℤ) :=
  hasTotal_mapOppositeBicomplex_of_rightAdjoint Φ P

private def mappedSignedRead : Φ.obj M ⟶ Φ.obj M :=
  Φ.map input ≫ (oppositeTotalFunctorIso Φ P P_negative).hom.f 1 ≫
    PΦ.oppositeTotalComplex.d 1 2 ≫ PΦ.oppositeTotalProjection 1 1 2 rfl ≫
      Φ.map (cell 1 1).inv

private theorem mappedSignedRead_eq : mappedSignedRead = -(𝟙 (Φ.obj M)) := by
  rw [mappedSignedRead,
    oppositeTotalFunctorIso_read_d_projection Φ P P_negative 1 1 1 2 rfl input (cell 1 1).inv]
  change Φ.map signedRead = -(𝟙 (Φ.obj M))
  rw [signedRead_eq, Φ.map_neg, Φ.map_id]

private def mappedFirstRead : Φ.obj M ⟶ Φ.obj M :=
  Φ.map input ≫ (oppositeTotalFunctorIso Φ P P_negative).hom.f 1 ≫
    PΦ.oppositeTotalComplex.d 1 2 ≫ PΦ.oppositeTotalProjection 2 0 2 (by omega) ≫
      Φ.map (cell 2 0).inv

private theorem mappedFirstRead_eq : mappedFirstRead = Φ.map N := by
  rw [mappedFirstRead,
    oppositeTotalFunctorIso_read_d_projection Φ P P_negative 2 0 1 2
      (by omega) input (cell 2 0).inv]
  change Φ.map firstRead = Φ.map N
  rw [firstRead_eq]

private def coefficientTransformation : Φ ⟶ Φ := (2 : ℤ) • 𝟙 Φ

private def coefficientTotalMap : PΦ.oppositeTotalComplex ⟶ PΦ.oppositeTotalComplex :=
  (HomologicalComplex.unopFunctor D (.down ℤ)).map
    (HomologicalComplex₂.total.map
      (((coefficientTransformation.op.mapHomologicalComplex (.down ℤ)).mapHomologicalComplex
        (.down ℤ)).app P) (.down ℤ)).op

private def mappedInputRead : Φ.obj M ⟶ Φ.obj M :=
  Φ.map input ≫ (oppositeTotalFunctorIso Φ P P_negative).hom.f 1 ≫
    PΦ.oppositeTotalProjection 1 0 1 (by omega) ≫ Φ.map (cell 1 0).inv

private theorem mappedInputRead_eq : mappedInputRead = 𝟙 (Φ.obj M) := by
  calc
    mappedInputRead = Φ.map input ≫
        (((oppositeTotalFunctorIso Φ P P_negative).hom.f 1 ≫
          PΦ.oppositeTotalProjection 1 0 1 (by omega)) ≫ Φ.map (cell 1 0).inv) :=
      by simp only [mappedInputRead, Category.assoc]
    _ = Φ.map (input ≫ P.oppositeTotalProjection 1 0 1 (by omega) ≫ (cell 1 0).inv) := by
      rw [oppositeTotalFunctorIso_hom_f_projection]
      simp only [Φ.map_comp, Category.assoc]
    _ = 𝟙 (Φ.obj M) := by
      rw [← Category.assoc input, input_zero, Iso.hom_inv_id, Φ.map_id]

private def coefficientRead : Φ.obj M ⟶ Φ.obj M :=
  Φ.map input ≫ (oppositeTotalFunctorIso Φ P P_negative).hom.f 1 ≫
    coefficientTotalMap.f 1 ≫ PΦ.oppositeTotalProjection 1 0 1 (by omega) ≫
      Φ.map (cell 1 0).inv

private theorem coefficientRead_eq : coefficientRead = coefficientTransformation.app M := by
  have hn := oppositeTotalFunctorIso_coefficient_naturality Φ Φ
    coefficientTransformation P P_negative
  have hn₁ := congrArg
    (fun f : (Φ.mapHomologicalComplex (.up ℤ)).obj P.oppositeTotalComplex ⟶
      PΦ.oppositeTotalComplex => f.f 1) hn
  have hc : coefficientTransformation.app (P.oppositeTotalComplex.X 1) ≫
      (oppositeTotalFunctorIso Φ P P_negative).hom.f 1 =
    (oppositeTotalFunctorIso Φ P P_negative).hom.f 1 ≫ coefficientTotalMap.f 1 := hn₁
  have hi : Φ.map input ≫ coefficientTransformation.app (P.oppositeTotalComplex.X 1) =
      coefficientTransformation.app M ≫ Φ.map input :=
    coefficientTransformation.naturality input
  calc
    coefficientRead = Φ.map input ≫
        ((oppositeTotalFunctorIso Φ P P_negative).hom.f 1 ≫ coefficientTotalMap.f 1) ≫
          PΦ.oppositeTotalProjection 1 0 1 (by omega) ≫ Φ.map (cell 1 0).inv :=
      by simp only [coefficientRead, Category.assoc]
    _ = Φ.map input ≫
        (coefficientTransformation.app (P.oppositeTotalComplex.X 1) ≫
          (oppositeTotalFunctorIso Φ P P_negative).hom.f 1) ≫
          PΦ.oppositeTotalProjection 1 0 1 (by omega) ≫ Φ.map (cell 1 0).inv := by rw [hc]
    _ = (Φ.map input ≫ coefficientTransformation.app (P.oppositeTotalComplex.X 1)) ≫
          (oppositeTotalFunctorIso Φ P P_negative).hom.f 1 ≫
          PΦ.oppositeTotalProjection 1 0 1 (by omega) ≫ Φ.map (cell 1 0).inv :=
      by simp only [Category.assoc]
    _ = coefficientTransformation.app M ≫ mappedInputRead := by
      rw [hi]
      simp only [mappedInputRead, Category.assoc]
    _ = coefficientTransformation.app M := by rw [mappedInputRead_eq, Category.comp_id]

private theorem coefficient_value : coefficientRead.hom ((1 : R), 0) = ((2 : R), 0) := by
  rw [coefficientRead_eq]
  change (2 : ℤ) • (((1 : R), 0) : Φ.obj M) = ((2 : R), 0)
  norm_num

private theorem signed_value : mappedSignedRead.hom ((1 : R), 0) = ((3 : R), 0) := by
  rw [mappedSignedRead_eq]
  change (-(1 : R), -(0 : R)) = ((3 : R), 0)
  norm_num

example : mappedSignedRead.hom ((1 : R), 0) = ((3 : R), 0) := signed_value

example : mappedSignedRead.hom ((1 : R), 0) ≠ ((1 : R), 0) := by
  rw [signed_value]
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁

example : mappedSignedRead.hom ((1 : R), 0) ≠ 0 := by
  rw [signed_value]
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁

example : mappedFirstRead.hom ((1 : R), 0) = ((0 : R), 1) := by
  rw [mappedFirstRead_eq]
  rfl

example : (4 : ℤ) • (((1 : R), 0) : Φ.obj M) = 0 ∧
    (((1 : R), 0) : Φ.obj M) ≠ 0 := by
  constructor
  · change ((4 : R) * (1 : R), (4 : R) * (0 : R)) = ((0 : R), 0)
    norm_num
  · intro h
    have h₁ := congrArg Prod.fst h
    norm_num at h₁

example : coefficientRead.hom ((1 : R), 0) = ((2 : R), 0) := coefficient_value

example : coefficientRead.hom ((1 : R), 0) ≠ 0 := by
  rw [coefficient_value]
  intro h
  have h₁ := congrArg Prod.fst h
  norm_num at h₁

end MathlibExtTest.ProductTotalFunctorRestrictionSigns
