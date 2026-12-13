/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Ring.Prod
public import MathlibExt.CategoryTheory.Abelian.RightDerived.SourceEquivalenceComposition
public import MathlibExt.CategoryTheory.Abelian.RightDerived.ZeroFamilyDimension
public import Mathlib.Tactic.NormNum

/-!
# Nonzero degree-zero classes after swapping integer scalar factors

Restriction along the factor swap of `ℤ × ℤ` exchanges its two idempotent scalar
actions. The identity coefficient functor and forgetting scalars then give an exact
functor to abelian groups. Its original degree-zero unit yields classes whose
canonical pre/postcomposition reader recovers `(1,0)`, `(0,1)` and their multiples.
Multiplication by two is a noninvertible coefficient transformation and has the
same doubling action on these classes. Replacing the target by the zero functor
removes every nonzero degree witness.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.IntegerProductSwapDimension

/-- The integer product ring with its two orthogonal coordinate idempotents. -/
abbrev R := ℤ × ℤ

/-- Modules over the integer product ring. -/
abbrev C := ModuleCat.{0} R

/-- The regular module whose underlying abelian group is `ℤ × ℤ`. -/
abbrev regular : C := ModuleCat.of R R

/-- Restriction along the ring automorphism exchanging the two scalar factors. -/
abbrev sourceChange : C ⥤ C := ModuleCat.restrictScalars
  (RingEquiv.prodComm : R ≃+* R).toRingHom

/-- The identity additive coefficient functor on product-ring modules. -/
abbrev coefficient : C ⥤ C := 𝟭 C

/-- The exact faithful forgetful functor on coefficient modules. -/
abbrev underlying : C ⥤ AddCommGrpCat.{0} := forget₂ C AddCommGrpCat

/-- The coefficient functor after swapping source scalars and forgetting target scalars. -/
abbrev received : C ⥤ AddCommGrpCat.{0} := (sourceChange ⋙ coefficient) ⋙ underlying

/-- The canonical degree-zero reader through the postcomposition comparison,
source comparison and original degree-zero identification of the identity functor. -/
def reader : (received.rightDerived 0).obj regular ⟶ underlying.obj (sourceChange.obj regular) :=
  ((sourceChange ⋙ coefficient).rightDerivedCompIso underlying 0).hom.app regular ≫
    underlying.map ((sourceChange.rightDerivedPrecompIso coefficient 0).hom.app regular) ≫
      underlying.map (coefficient.rightDerivedZeroIsoSelf.hom.app (sourceChange.obj regular))

/-- The degree-zero cohomology class obtained from the original unit on a raw integer pair. -/
def classOf (z : R) : (received.rightDerived 0).obj regular :=
  received.toRightDerivedZero.app regular z

/-- Multiplication by two as an additive coefficient transformation. -/
def twiceCoefficient : coefficient ⟶ coefficient := 2 • 𝟙 coefficient

/-- Multiplication by two on the received abelian-group-valued functor. -/
def twiceReceived : received ⟶ received := 2 • 𝟙 received

/-- The source scalar action exchanges the two coordinates of each scalar. -/
theorem sourceChange_smul (a b x y : ℤ) :
    (a, b) • ((x, y) : sourceChange.obj regular) = (b * x, a * y) := rfl

/-- The canonical reader is a retraction of the original degree-zero unit. -/
theorem unit_reader : received.toRightDerivedZero.app regular ≫ reader = 𝟙 _ := by
  have hu : received.toRightDerivedZero.app regular ≫
      ((sourceChange ⋙ coefficient).rightDerivedCompIso underlying 0).hom.app regular ≫
        underlying.map ((sourceChange.rightDerivedPrecompIso coefficient 0).hom.app regular) =
      underlying.map (coefficient.toRightDerivedZero.app (sourceChange.obj regular)) :=
    congrArg (fun t => t.app regular)
      (Functor.toRightDerivedZero_pre_postcomposition sourceChange coefficient underlying)
  change received.toRightDerivedZero.app regular ≫
      ((sourceChange ⋙ coefficient).rightDerivedCompIso underlying 0).hom.app regular ≫
        underlying.map ((sourceChange.rightDerivedPrecompIso coefficient 0).hom.app regular) ≫
          underlying.map (coefficient.rightDerivedZeroIsoSelf.hom.app
            (sourceChange.obj regular)) = 𝟙 _
  calc
    _ = (received.toRightDerivedZero.app regular ≫
        ((sourceChange ⋙ coefficient).rightDerivedCompIso underlying 0).hom.app regular ≫
          underlying.map ((sourceChange.rightDerivedPrecompIso coefficient 0).hom.app regular)) ≫
        underlying.map (coefficient.rightDerivedZeroIsoSelf.hom.app
          (sourceChange.obj regular)) := by simp only [Category.assoc]
    _ = underlying.map (coefficient.toRightDerivedZero.app (sourceChange.obj regular)) ≫
        underlying.map (coefficient.rightDerivedZeroIsoSelf.hom.app
          (sourceChange.obj regular)) := congrArg (fun f => f ≫ _) hu
    _ = _ := by
      rw [← underlying.map_comp, Functor.rightDerivedZeroIsoSelf_inv_hom_id_app, Functor.map_id]

/-- Reading a class made by the original unit recovers the raw pair. -/
theorem reader_classOf (z : R) : reader (classOf z) = z :=
  congrArg (fun f => f z) unit_reader

/-- A raw pair gives the zero cohomology class exactly when the pair is zero. -/
theorem classOf_eq_zero_iff (z : R) : classOf z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have h := congrArg (fun t => reader t) hz
    simpa only [reader_classOf, reader.hom.map_zero] using h
  · rintro rfl
    exact (received.toRightDerivedZero.app regular).hom.map_zero

/-- The first coordinate gives a nonzero original degree-zero class. -/
theorem class_first_ne_zero : classOf (1, 0) ≠ 0 := by
  rw [classOf_eq_zero_iff]
  norm_num

/-- The second coordinate gives a nonzero original degree-zero class. -/
theorem class_second_ne_zero : classOf (0, 1) ≠ 0 := by
  rw [classOf_eq_zero_iff]
  norm_num

/-- The two coordinate classes remain distinct after the source and target changes. -/
theorem class_first_ne_second : classOf (1, 0) ≠ classOf (0, 1) := by
  intro h
  have hr := congrArg (fun t => reader t) h
  rw [reader_classOf, reader_classOf] at hr
  norm_num at hr

/-- The received doubling transformation is induced by the original coefficient doubling. -/
theorem twiceReceived_eq_whisker :
    twiceReceived = whiskerRight (whiskerLeft sourceChange twiceCoefficient) underlying := by
  ext X
  change 2 • (𝟙 (underlying.obj (coefficient.obj (sourceChange.obj X)))) =
    underlying.map (2 • (𝟙 (coefficient.obj (sourceChange.obj X))))
  rw [Functor.map_nsmul, Functor.map_id]

/-- The induced coefficient transformation doubles each raw integer coordinate. -/
theorem twiceReceived_apply (z : R) : twiceReceived.app regular z = (2 * z.1, 2 * z.2) := by
  change (2 : ℕ) • z = (2 * z.1, 2 * z.2)
  ext <;> simp only [two_nsmul, two_mul, Prod.fst_add, Prod.snd_add]

/-- The derived coefficient transformation acts on the original classes by doubling. -/
theorem rightDerived_twice_classOf (z : R) :
    (NatTrans.rightDerived twiceReceived 0).app regular (classOf z) =
      classOf (2 * z.1, 2 * z.2) := by
  have h := congrArg (fun f => f z)
    (NatTrans.rightDerived_toRightDerivedZero twiceReceived regular)
  exact h.trans (congrArg classOf (twiceReceived_apply z))

/-- The first class reads `(2,0)` after one derived coefficient doubling. -/
theorem reader_twice_first :
    reader ((NatTrans.rightDerived twiceReceived 0).app regular (classOf (1, 0))) = (2, 0) := by
  norm_num [rightDerived_twice_classOf, reader_classOf]

/-- Two successive derived coefficient doublings send the first readout to `(4,0)`. -/
theorem reader_twice_twice_first :
    reader ((NatTrans.rightDerived twiceReceived 0).app regular
      ((NatTrans.rightDerived twiceReceived 0).app regular (classOf (1, 0)))) = (4, 0) := by
  norm_num [rightDerived_twice_classOf, reader_classOf]

/-- The received functor has cohomological dimension zero with a nonzero witness. -/
theorem received_hasDimension_zero : FunctorFamily.HasDimension received.rightDerived 0 := by
  have hn : ¬ IsZero coefficient := by
    intro h
    have hs := (ModuleCat.isZero_iff_subsingleton (coefficient.obj regular)).mp (h.obj regular)
    have hp : ((1, 0) : R) = (0, 0) := hs.elim _ _
    have hf := congrArg Prod.fst hp
    norm_num at hf
  have hd := (Functor.rightDerived_hasDimension_zero_iff_of_exact coefficient).mpr hn
  exact (Functor.rightDerived_hasDimension_pre_postcomposition_iff
    sourceChange coefficient underlying 0).mpr hd

/-- Derived doubling is not an isomorphism: its underlying image cannot contain `(1,0)`. -/
theorem not_isIso_rightDerived_twice :
    ¬ IsIso ((NatTrans.rightDerived twiceReceived 0).app regular) := by
  intro h
  letI := h
  have hc := congrArg
    (fun f => f ≫ received.rightDerivedZeroIsoSelf.hom.app regular)
    (NatTrans.rightDerived_toRightDerivedZero twiceReceived regular)
  have he : twiceReceived.app regular = received.toRightDerivedZero.app regular ≫
      (NatTrans.rightDerived twiceReceived 0).app regular ≫
        received.rightDerivedZeroIsoSelf.hom.app regular := by
    simpa only [Category.assoc, Functor.rightDerivedZeroIsoSelf_inv_hom_id_app,
      Category.comp_id] using hc.symm
  letI : IsIso (twiceReceived.app regular) := by
    rw [he]
    infer_instance
  have hs := (AddCommGrpCat.epi_iff_surjective (twiceReceived.app regular)).mp
    (inferInstance : Epi (twiceReceived.app regular))
  obtain ⟨z, hz⟩ := hs (1, 0)
  rw [twiceReceived_apply] at hz
  have hf := congrArg Prod.fst hz
  change 2 * z.1 = 1 at hf
  have hd : (2 : ℤ) ∣ 1 := ⟨z.1, hf.symm⟩
  norm_num at hd

/-- The exact zero target functor on product-ring modules. -/
abbrev zeroTarget : C ⥤ AddCommGrpCat.{0} := 0

/-- The source-changed coefficient functor followed by the zero target. -/
abbrev zeroReceived : C ⥤ AddCommGrpCat.{0} := (sourceChange ⋙ coefficient) ⋙ zeroTarget

/-- The zero target preserves finite limits and finite colimits. -/
theorem zeroTarget_exact : PreservesFiniteLimits zeroTarget ∧ PreservesFiniteColimits zeroTarget := by
  letI : PreservesLimits zeroTarget :=
    zeroTarget.preservesLimitsOfSize_of_isZero (isZero_zero _)
  letI : PreservesColimits zeroTarget :=
    zeroTarget.preservesColimitsOfSize_of_isZero (isZero_zero _)
  exact ⟨inferInstance, inferInstance⟩

/-- The exact zero target removes every possible top-degree nonzero witness. -/
theorem zeroReceived_not_hasDimension (d : ℕ) :
    ¬ FunctorFamily.HasDimension zeroReceived.rightDerived d := by
  have hz : IsZero zeroReceived := zeroReceived.isZero_iff.mpr (fun X => Functor.zero_obj _)
  exact (Functor.rightDerived_isZeroFamily_of_isZero zeroReceived hz).not_hasDimension d

/-- The comparisons for two source swaps agree with their successive comparisons in every degree. -/
theorem double_swap_comparison (n : ℕ) :
    ((sourceChange ⋙ sourceChange).rightDerivedPrecompIso coefficient n).hom =
      (sourceChange.rightDerivedPrecompIso (sourceChange ⋙ coefficient) n).hom ≫
        whiskerLeft sourceChange (sourceChange.rightDerivedPrecompIso coefficient n).hom :=
  Functor.rightDerivedPrecompIso_comp_hom sourceChange sourceChange coefficient n

end MathlibExtTest.IntegerProductSwapDimension
