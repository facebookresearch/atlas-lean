/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.FlatSingleKFlat
public import MathlibExt.Algebra.Homology.TotalComplexExact
public import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.Additive

/-!
# Tensoring degreewise-split sequences with unbounded complexes

An actual splitting of each module degree is preserved by every additive module tensor
functor. Hence tensoring a degreewise-split sequence of cochain complexes with an arbitrary
unbounded cochain complex gives a degreewise short exact bicomplex sequence. Module AB4 and
the existing exact-totalization theorem turn this into a short exact total-complex sequence.

The existing middle-term quasi-isomorphism theorem then proves uniform K-flatness of the
middle term from that of the two outer terms. No flatness condition is placed on the moving
coefficient complex and no finite-total-fiber condition is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- Fix the second actual complex in the native tensor bicomplex construction. -/
abbrev tensorBicomplexRight (L : Complex R) : Complex R ⥤
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).flip.obj L

/-- Actual degree splittings remain short exact after forming the tensor bicomplex with an
arbitrary unbounded coefficient complex. Both module degrees are evaluated explicitly. -/
theorem tensorBicomplexRight_shortExact_of_degreewiseSplit
    (S : ShortComplex (Complex R))
    (hS : ∀ i : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{u} R)
      (ComplexShape.up ℤ) i)).Splitting) (L : Complex R) :
    (S.map (tensorBicomplexRight L)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  exact ((hS i).map (tensorRight (L.X j))).shortExact

/-- Tensoring a degreewise-split actual cochain sequence with any unbounded coefficient
complex is short exact. Module AB4 supplies exact coproducts over every infinite total fiber. -/
theorem tensorRight_shortExact_of_degreewiseSplit
    (S : ShortComplex (Complex R))
    (hS : ∀ i : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{u} R)
      (ComplexShape.up ℤ) i)).Splitting) (L : Complex R) :
    (S.map ((curriedTensor (Complex R)).flip.obj L)).ShortExact := by
  have hB := tensorBicomplexRight_shortExact_of_degreewiseSplit S hS L
  change ((S.map (tensorBicomplexRight L)).map
    (HomologicalComplex₂.totalFunctor (ModuleCat.{u} R)
      (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ))).ShortExact
  exact HomologicalComplex₂.totalFunctor_map_shortExact_of_exact_fibers _ hB

private theorem degreewiseSplit_middle_tensorLeft_quasiIso
    (S : ShortComplex (Complex R))
    (hS : ∀ i : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{u} R)
      (ComplexShape.up ℤ) i)).Splitting)
    [IsKFlat S.X₁] [IsKFlat S.X₃] {L L' : Complex R}
    (f : L ⟶ L') [QuasiIso f] : QuasiIso (S.X₂ ◁ f) := by
  let α := (curriedTensor (Complex R)).flip.map f
  let φ := S.mapNatTrans α
  have h₁ : QuasiIso φ.τ₁ := inferInstanceAs (QuasiIso (S.X₁ ◁ f))
  have h₃ : QuasiIso φ.τ₃ := inferInstanceAs (QuasiIso (S.X₃ ◁ f))
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂ φ
    (tensorRight_shortExact_of_degreewiseSplit S hS L)
    (tensorRight_shortExact_of_degreewiseSplit S hS L') h₁ h₃

/-- Uniform K-flatness is closed under an actual degreewise-split cochain extension.
The moving complexes may be arbitrary and unbounded in both tensor actions. -/
theorem degreewiseSplit_middle_isKFlat
    (S : ShortComplex (Complex R))
    (hS : ∀ i : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{u} R)
      (ComplexShape.up ℤ) i)).Splitting)
    [IsKFlat S.X₁] [IsKFlat S.X₃] : IsKFlat S.X₂ where
  tensorLeft f hf := by
    letI : QuasiIso f := hf
    exact degreewiseSplit_middle_tensorLeft_quasiIso S hS f
  tensorRight f hf := by
    letI : QuasiIso f := hf
    exact (quasiIso_tensorRight_iff_tensorLeft f S.X₂).mpr
      (degreewiseSplit_middle_tensorLeft_quasiIso S hS f)

end ModuleCat.DerivedTensor
