/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.CochainComplexOpposite
public import MathlibExt.Algebra.Homology.Embedding.DownNatToInt

/-!
# A native unbounded cochain complex of disks

The degree-m cochain disk is the native two-term identity complex in
degrees m,m+1. Any endomorphism of its coefficient object gives a map
from disk m+1 to disk m at their common degree; consecutive such maps
compose to zero. Native extension and integer reindexing place this
chain of disks in outer cochain degrees 0,−1,−2,….

This constructs the actual source complex used by the unrestricted
convergence test. No CE record or infinity quotient is asserted here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC

namespace HomologicalComplex

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasZeroObject C]

/-- The original native identity disk in nonnegative cochain degrees. -/
abbrev cochainDisk (V : C) (m : ℕ) : CochainComplex C ℕ :=
  HomologicalComplex.double (𝟙 V) (show (ComplexShape.up ℕ).Rel m (m + 1) by rfl)

/-- The actual common-degree map from one native disk to its predecessor. -/
def cochainDiskBackwardStep (V : C) (f : V ⟶ V) (m : ℕ) :
    cochainDisk V (m + 1) ⟶ cochainDisk V m :=
  HomologicalComplex.mkHomFromDouble (f := 𝟙 V)
    (show (ComplexShape.up ℕ).Rel (m + 1) ((m + 1) + 1) by rfl) (by omega)
    (f ≫ (HomologicalComplex.doubleXIso₁ (𝟙 V)
      (show (ComplexShape.up ℕ).Rel m (m + 1) by rfl) (by omega)).inv)
    0 (by
      rw [HomologicalComplex.double_d_eq_zero₀ (𝟙 V)
        (show (ComplexShape.up ℕ).Rel m (m + 1) by rfl)
        (m + 1) ((m + 1) + 1) (by omega), comp_zero, Category.id_comp])
    (by intro n hn; exact zero_comp _)

/-- Away from the actual common degree, the native disk map is zero. -/
theorem cochainDiskBackwardStep_f_zero (V : C) (f : V ⟶ V) (m n : ℕ)
    (hn : n ≠ m + 1) : (cochainDiskBackwardStep V f m).f n = 0 := by
  by_cases hlast : n = (m + 1) + 1
  · subst n
    unfold cochainDiskBackwardStep
    rw [HomologicalComplex.mkHomFromDouble_f₁, comp_zero]
  · exact (HomologicalComplex.isZero_double_X (𝟙 V)
      (show (ComplexShape.up ℕ).Rel (m + 1) ((m + 1) + 1) by rfl) n hn hlast).
        eq_of_src _ _

/-- Both actual common-degree charts recover the original coefficient
endomorphism. No component or coefficient map is altered. -/
@[reassoc]
theorem cochainDiskBackwardStep_common (V : C) (f : V ⟶ V) (m : ℕ) :
    (HomologicalComplex.doubleXIso₀ (𝟙 V)
        (show (ComplexShape.up ℕ).Rel (m + 1) ((m + 1) + 1) by rfl)).inv ≫
      (cochainDiskBackwardStep V f m).f (m + 1) ≫
      (HomologicalComplex.doubleXIso₁ (𝟙 V)
        (show (ComplexShape.up ℕ).Rel m (m + 1) by rfl) (by omega)).hom = f := by
  unfold cochainDiskBackwardStep
  rw [HomologicalComplex.mkHomFromDouble_f₀]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Consecutive disk maps compose to zero because their common degrees
are different, using the original native double-complex uniqueness theorem. -/
@[reassoc]
theorem cochainDiskBackwardStep_comp_zero (V : C) (f : V ⟶ V) (m : ℕ) :
    cochainDiskBackwardStep V f (m + 1) ≫ cochainDiskBackwardStep V f m = 0 := by
  apply HomologicalComplex.from_double_hom_ext
  · change (cochainDiskBackwardStep V f (m + 1)).f ((m + 1) + 1) ≫
      (cochainDiskBackwardStep V f m).f ((m + 1) + 1) = 0
    rw [cochainDiskBackwardStep_f_zero V f m ((m + 1) + 1) (by omega), comp_zero]
  · change (cochainDiskBackwardStep V f (m + 1)).f (((m + 1) + 1) + 1) ≫
      (cochainDiskBackwardStep V f m).f (((m + 1) + 1) + 1) = 0
    rw [cochainDiskBackwardStep_f_zero V f (m + 1) (((m + 1) + 1) + 1) (by omega),
      zero_comp]

/-- The actual natural-number chain complex of native cochain disks. -/
def diskChainComplex (V : C) (f : V ⟶ V) : ChainComplex (CochainComplex C ℕ) ℕ :=
  ChainComplex.of (cochainDisk V) (cochainDiskBackwardStep V f)
    (cochainDiskBackwardStep_comp_zero V f)

/-- The native integer extension and sign-free negative reindexing give
an actual unbounded outer cochain complex. -/
def unboundedDiskCochainComplex (V : C) (f : V ⟶ V) :
    CochainComplex (CochainComplex C ℕ) ℤ :=
  (ChainComplex.cochainComplexEquivalence (CochainComplex C ℕ)).functor.obj
    ((ComplexShape.embeddingDownNatToInt.extendFunctor (CochainComplex C ℕ)).obj
      (diskChainComplex V f))

/-- The original outer degree q is the same extended-chain degree −q. -/
theorem unboundedDiskCochainComplex_X (V : C) (f : V ⟶ V) (q : ℤ) :
    (unboundedDiskCochainComplex V f).X q =
      ((ComplexShape.embeddingDownNatToInt.extendFunctor (CochainComplex C ℕ)).obj
        (diskChainComplex V f)).X (-q) := rfl

/-- Every actual negative outer degree retains the original native disk
through the native integer-extension chart. -/
def unboundedDiskCochainComplexNatIso (V : C) (f : V ⟶ V) (m : ℕ) :
    (unboundedDiskCochainComplex V f).X (-(m : ℤ)) ≅ cochainDisk V m :=
  (((ComplexShape.embeddingDownNatToInt.extendFunctor (CochainComplex C ℕ)).obj
      (diskChainComplex V f)).XIsoOfEq (show -(-(m : ℤ)) = (m : ℤ) by simp)) ≪≫
    (diskChainComplex V f).extendXIso ComplexShape.embeddingDownNatToInt
      (show ComplexShape.embeddingDownNatToInt.f m = (m : ℤ) from rfl)

/-- Positive outer degrees are zero by the original native extension
support property, without a bounded-below hypothesis. -/
theorem unboundedDiskCochainComplex_isZero_positive
    (V : C) (f : V ⟶ V) (q : ℤ) (hq : 0 < q) :
    IsZero ((unboundedDiskCochainComplex V f).X q) :=
  (diskChainComplex V f).isZero_extend_X ComplexShape.embeddingDownNatToInt (-q) (by
    intro m hm
    change (m : ℤ) = -q at hm
    omega)

/-- Every component of a positive outer degree is zero in the original
coefficient category, by the actual zero-complex identity. -/
theorem unboundedDiskCochainComplex_component_isZero_positive
    (V : C) (f : V ⟶ V) (q : ℤ) (n : ℕ) (hq : 0 < q) :
    IsZero (((unboundedDiskCochainComplex V f).X q).X n) := by
  have h := (IsZero.iff_id_eq_zero _).mp (unboundedDiskCochainComplex_isZero_positive V f q hq)
  have hn := congrArg (fun φ => φ.f n) h
  change (𝟙 (((unboundedDiskCochainComplex V f).X q).X n)) = 0 at hn
  exact (IsZero.iff_id_eq_zero _).mpr hn

/-- The original lower cell in every actual negative-degree disk. -/
def unboundedDiskLowCellIso (V : C) (f : V ⟶ V) (m : ℕ) :
    (((unboundedDiskCochainComplex V f).X (-(m : ℤ))).X m) ≅ V :=
  (HomologicalComplex.eval C (.up ℕ) m).mapIso (unboundedDiskCochainComplexNatIso V f m) ≪≫
    HomologicalComplex.doubleXIso₀ (𝟙 V)
      (show (ComplexShape.up ℕ).Rel m (m + 1) by rfl)

/-- The original upper cell in the same actual negative-degree disk. -/
def unboundedDiskHighCellIso (V : C) (f : V ⟶ V) (m : ℕ) :
    (((unboundedDiskCochainComplex V f).X (-(m : ℤ))).X (m + 1)) ≅ V :=
  (HomologicalComplex.eval C (.up ℕ) (m + 1)).mapIso
      (unboundedDiskCochainComplexNatIso V f m) ≪≫
    HomologicalComplex.doubleXIso₁ (𝟙 V)
      (show (ComplexShape.up ℕ).Rel m (m + 1) by rfl) (by omega)

/-- Every other original cell of a negative-degree disk is zero through
the native disk support and the actual negative-degree chart. -/
theorem unboundedDiskCochainComplex_component_isZero_outside
    (V : C) (f : V ⟶ V) (m n : ℕ) (hn : n ≠ m) (hn' : n ≠ m + 1) :
    IsZero (((unboundedDiskCochainComplex V f).X (-(m : ℤ))).X n) :=
  (HomologicalComplex.isZero_double_X (𝟙 V)
    (show (ComplexShape.up ℕ).Rel m (m + 1) by rfl) n hn hn').of_iso
      ((HomologicalComplex.eval C (.up ℕ) n).mapIso (unboundedDiskCochainComplexNatIso V f m))

@[reassoc]
private theorem conjugate_iso_d {X Y : CochainComplex C ℕ} (e : X ≅ Y) (m n : ℕ) :
    ((HomologicalComplex.eval C (.up ℕ) m).mapIso e).inv ≫ X.d m n ≫
        ((HomologicalComplex.eval C (.up ℕ) n).mapIso e).hom = Y.d m n := by
  change e.inv.f m ≫ X.d m n ≫ e.hom.f n = Y.d m n
  rw [e.inv.comm_assoc, ← HomologicalComplex.comp_f, e.inv_hom_id,
    HomologicalComplex.id_f, Category.comp_id]

/-- The actual internal disk differential is the original identity
under the native cell charts. -/
@[reassoc]
theorem unboundedDiskLowCellIso_d_high (V : C) (f : V ⟶ V) (m : ℕ) :
    (unboundedDiskLowCellIso V f m).inv ≫
        ((unboundedDiskCochainComplex V f).X (-(m : ℤ))).d m (m + 1) ≫
        (unboundedDiskHighCellIso V f m).hom = 𝟙 V := by
  simp only [unboundedDiskLowCellIso, unboundedDiskHighCellIso,
    Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [conjugate_iso_d_assoc]
  rw [HomologicalComplex.double_d (𝟙 V)
    (show (ComplexShape.up ℕ).Rel m (m + 1) by rfl) (by omega)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.id_comp, Category.comp_id]

/-- The actual original outer differential is the shared-degree disk
endomorphism after the native negative-degree charts. -/
@[reassoc]
theorem unboundedDiskCochainComplexNatIso_d (V : C) (f : V ⟶ V) (m : ℕ) :
    (unboundedDiskCochainComplexNatIso V f (m + 1)).inv ≫
        (unboundedDiskCochainComplex V f).d (-((m + 1 : ℕ) : ℤ)) (-(m : ℤ)) ≫
        (unboundedDiskCochainComplexNatIso V f m).hom =
      cochainDiskBackwardStep V f m := by
  change
    ((((diskChainComplex V f).extend ComplexShape.embeddingDownNatToInt).XIsoOfEq
      (show -(-((m + 1 : ℕ) : ℤ)) = ((m + 1 : ℕ) : ℤ) by simp)) ≪≫
        (diskChainComplex V f).extendXIso ComplexShape.embeddingDownNatToInt rfl).inv ≫
      ((diskChainComplex V f).extend ComplexShape.embeddingDownNatToInt).d
        (-(-((m + 1 : ℕ) : ℤ))) (-(-(m : ℤ))) ≫
      ((((diskChainComplex V f).extend ComplexShape.embeddingDownNatToInt).XIsoOfEq
        (show -(-(m : ℤ)) = (m : ℤ) by simp)) ≪≫
          (diskChainComplex V f).extendXIso ComplexShape.embeddingDownNatToInt rfl).hom = _
  simp only [neg_neg, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Iso.refl_inv, Iso.trans_hom, Iso.trans_inv,
    Category.comp_id, Category.id_comp]
  rw [HomologicalComplex.extend_d_eq (diskChainComplex V f)
    ComplexShape.embeddingDownNatToInt rfl rfl]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  exact ChainComplex.of_d _ _ m

/-- The same original outer differential, evaluated at one actual
inner cochain degree. -/
@[reassoc]
theorem unboundedDiskCochainComplexNatIso_d_f (V : C) (f : V ⟶ V) (m n : ℕ) :
    ((HomologicalComplex.eval C (.up ℕ) n).mapIso
        (unboundedDiskCochainComplexNatIso V f (m + 1))).inv ≫
      ((unboundedDiskCochainComplex V f).d (-((m + 1 : ℕ) : ℤ)) (-(m : ℤ))).f n ≫
      ((HomologicalComplex.eval C (.up ℕ) n).mapIso
        (unboundedDiskCochainComplexNatIso V f m)).hom =
        (cochainDiskBackwardStep V f m).f n := by
  have h := congrArg (fun φ => φ.f n) (unboundedDiskCochainComplexNatIso_d V f m)
  simpa only [HomologicalComplex.comp_f] using h

/-- The actual outer differential between the lower and upper disk
cells is the original shared coefficient endomorphism. -/
@[reassoc]
theorem unboundedDiskLowCellIso_outer_d_high (V : C) (f : V ⟶ V) (m : ℕ) :
    (unboundedDiskLowCellIso V f (m + 1)).inv ≫
        ((unboundedDiskCochainComplex V f).d (-((m + 1 : ℕ) : ℤ)) (-(m : ℤ))).f (m + 1) ≫
        (unboundedDiskHighCellIso V f m).hom = f := by
  simp only [unboundedDiskLowCellIso, unboundedDiskHighCellIso,
    Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [unboundedDiskCochainComplexNatIso_d_f_assoc]
  exact cochainDiskBackwardStep_common V f m

end HomologicalComplex
