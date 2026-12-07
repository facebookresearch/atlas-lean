/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.TensorSingle
public import MathlibExt.Algebra.Homology.KoszulTensorBraiding
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.RingTheory.Flat.Basic

/-!
# Flat single columns and uniform tensor quasi-isomorphisms

A flat module gives an exact actual coefficient tensor functor. Consequently its degree-zero
single complex preserves every quasi-isomorphism of arbitrary integer cochain complexes.
The existing signed Koszul tensor braiding gives the other tensor action. Native bifunctor
shift compatibility then gives the statement for a flat single module in every degree.

The coefficient complex is allowed to be unbounded. No unbounded replacement model or
resulting K-flatness property is a premise.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- The actual right coefficient tensor functor of a flat module preserves homology.
This follows from the native flat-module exactness theorem on arbitrary linear maps. -/
theorem flatCoefficient_preservesHomology (N : ModuleCat.{u} R) [Module.Flat R N] :
    ((curriedTensor (ModuleCat.{u} R)).flip.obj N).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  exact Module.Flat.rTensor_exact N
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS)

/-- The existing actual signed tensor braiding identifies the two uniform tensor-QI forms.
No braided structure on the category of cochain complexes is postulated. -/
theorem quasiIso_tensorRight_iff_tensorLeft
    {X Y : Complex R} (f : X ⟶ Y) (K : Complex R) :
    QuasiIso (f ▷ K) ↔ QuasiIso (K ◁ f) := by
  let e := Arrow.isoMk
    (HomologicalComplex.koszulTensorBraidingIso X K)
    (HomologicalComplex.koszulTensorBraidingIso Y K) (by
      have h := HomologicalComplex.koszulTensorBraidingIso_hom_naturality f (𝟙 K)
      change (f ⊗ₘ 𝟙 K) ≫ (HomologicalComplex.koszulTensorBraidingIso Y K).hom =
        (HomologicalComplex.koszulTensorBraidingIso X K).hom ≫ (𝟙 K ⊗ₘ f) at h
      simpa only [tensorHom_id, id_tensorHom] using h)
  exact (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)).arrow_mk_iso_iff e

private theorem flatSingle_tensorRight_quasiIso
    (N : ModuleCat.{u} R) [Module.Flat R N] {X Y : Complex R}
    (f : X ⟶ Y) [QuasiIso f] :
    QuasiIso (f ▷ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N) := by
  let F := (curriedTensor (ModuleCat.{u} R)).flip.obj N
  letI : F.PreservesHomology := flatCoefficient_preservesHomology N
  have hid : coefficientCochainMap (𝟙 N) Y = 𝟙 _ := by
    ext j
    change Y.X j ◁ 𝟙 N = 𝟙 _
    exact whiskerLeft_id _ _
  have h := tensorSingleIso_hom_naturality f (𝟙 N)
  rw [Functor.map_id, tensorHom_id, hid, Category.comp_id] at h
  haveI : QuasiIso
      ((f ▷ (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N) ≫
        (tensorSingleIso Y N).hom) := by
    rw [h]
    infer_instance
  exact HomologicalComplex.quasiIso_of_comp_right _ _

/-- A flat module in degree zero is K-flat for arbitrary unbounded coefficient complexes. -/
theorem flatSingleZero_isKFlat (N : ModuleCat.{u} R) [Module.Flat R N] :
    IsKFlat ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N) where
  tensorRight f hf := by
    letI : QuasiIso f := hf
    exact flatSingle_tensorRight_quasiIso N f
  tensorLeft f hf := by
    letI : QuasiIso f := hf
    exact (quasiIso_tensorRight_iff_tensorLeft f _).mp (flatSingle_tensorRight_quasiIso N f)

private theorem shifted_tensorLeft_quasiIso (K : Complex R) [IsKFlat K]
    {X Y : Complex R} (f : X ⟶ Y) [QuasiIso f] (n : ℤ) :
    QuasiIso ((K⟦n⟧) ◁ f) := by
  let F := (curriedTensor (ModuleCat.{u} R)).map₂CochainComplex
  let α := F.flip.map f
  have h := NatTrans.shift_app_comm α n K
  haveI : QuasiIso (α.app K) := inferInstanceAs (QuasiIso (K ◁ f))
  haveI : QuasiIso (α.app (K⟦n⟧) ≫ ((F.flip.obj Y).commShiftIso n).hom.app K) := by
    rw [← h]
    infer_instance
  exact HomologicalComplex.quasiIso_of_comp_right _ _

/-- K-flatness is stable under every native integer cochain shift. Native tensor-shift
naturality supplies the comparison, including its actual total-complex signs. -/
theorem shifted_isKFlat (K : Complex R) [IsKFlat K] (n : ℤ) : IsKFlat (K⟦n⟧) where
  tensorLeft f hf := by
    letI : QuasiIso f := hf
    exact shifted_tensorLeft_quasiIso K f n
  tensorRight f hf := by
    letI : QuasiIso f := hf
    exact (quasiIso_tensorRight_iff_tensorLeft f _).mpr (shifted_tensorLeft_quasiIso K f n)

/-- A flat module placed in any integer degree is uniformly K-flat, with arbitrary
unbounded moving complexes in both tensor actions. -/
theorem flatSingle_isKFlat (N : ModuleCat.{u} R) [Module.Flat R N] (a : ℤ) :
    IsKFlat ((CochainComplex.singleFunctor (ModuleCat.{u} R) a).obj N) := by
  letI := flatSingleZero_isKFlat N
  letI := shifted_isKFlat ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj N) (-a)
  exact isKFlat_of_iso
    (((CochainComplex.singleFunctors (ModuleCat.{u} R)).shiftIso (-a) a 0
      (neg_add_cancel a)).app N)

end ModuleCat.DerivedTensor
