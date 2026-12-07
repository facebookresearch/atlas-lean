/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesAlgebraTriangleFunctor
import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesAlgebraHomologyFunctor
import MathlibExt.Algebra.Homology.Hochschild.CyclicConnesCoefficientNativeTriangle
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic

/-!
# Nonflat simultaneous cyclic-Connes functor clients

Both the algebra and the ground module are F₂[T] over ℤ. The algebra map
sends T to T³+T and the coefficient map sends T to T²+T. A coordinate of their
actual mixed coefficient map changes from 0 to 1 only when both maps act.
The same coordinate reads 1 on both actual Connes-operator routes. These
chain-level values accompany both directions of the homotopy-category and
native triangle-functor naturality squares.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace ModuleCat.Algebra.Hochschild.CyclicConnesSimultaneousTriangleTests

private abbrev F := ZMod 2
private abbrev A := Polynomial F
private abbrev Mobj := ModuleCat.of ℤ A
private abbrev Aobj := AlgCat.of ℤ A
private abbrev L := CyclicConnes.regularMixed ℤ A
private abbrev LM := ((MixedComplex.coefficientFunctor ℤ).obj Mobj).obj L
private def g : A →ₐ[ℤ] A :=
  (Polynomial.aeval ((Polynomial.X : A) ^ 3 + Polynomial.X)).restrictScalars ℤ
private def c : A →ₐ[ℤ] A :=
  (Polynomial.aeval ((Polynomial.X : A) ^ 2 + Polynomial.X)).restrictScalars ℤ
private def gobj : Aobj ⟶ Aobj := AlgCat.ofHom g
private def f : Mobj ⟶ Mobj := ModuleCat.ofHom c.toLinearMap
private def input : AlgCat ℤ × ModuleCat ℤ := (Aobj, Mobj)
private def changeMap : input ⟶ input := (gobj, f)

private def word0 (x : A) : NonUnital.chainLevel ℤ A A 0 :=
  x ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun i : Fin 0 => Fin.elim0 i)
private def word1 (x y : A) : NonUnital.chainLevel ℤ A A 1 :=
  x ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => y)

private def coeff (n : ℕ) : A →ₗ[ℤ] F :=
  (Polynomial.lcoeff F n).restrictScalars ℤ
private def wordRead : NonUnital.chainLevel ℤ A A 1 →ₗ[ℤ] F :=
  (LinearMap.mul' ℤ F).comp (TensorProduct.map (coeff 0)
    (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra ℤ (Fin 1) F).compLinearMap (fun _ => coeff 3))))
private def coefficientRead :
    A ⊗[ℤ] NonUnital.chainLevel ℤ A A 1 →ₗ[ℤ] F :=
  (LinearMap.mul' ℤ F).comp (TensorProduct.map (coeff 2) wordRead)

private theorem coefficientRead_word (m a b : A) :
    coefficientRead (m ⊗ₜ[ℤ] word1 a b) =
      m.coeff 2 * (a.coeff 0 * b.coeff 3) := by
  simp [coefficientRead, wordRead, word1, coeff]

private def actualMixedChange : LM ⟶ LM :=
  (Functor.uncurry.obj (MixedComplex.coefficientFunctor ℤ)).map
    (f, CyclicConnes.regularAlgebraMap ℤ g)

private theorem algebra_word0 (x : A) :
    ((CyclicConnes.regularAlgebraMap ℤ g).underlying.f 0).hom (word0 x) =
      word0 (g x) := by
  simp [CyclicConnes.regularAlgebraMap, CyclicConnes.levelMap, word0,
    TensorPower.consLevelMap, TensorProduct.map_tmul, PiTensorProduct.map_tprod]

private theorem algebra_word1 (x y : A) :
    ((CyclicConnes.regularAlgebraMap ℤ g).underlying.f 1).hom (word1 x y) =
      word1 (g x) (g y) := by
  simp [CyclicConnes.regularAlgebraMap, CyclicConnes.levelMap, word1,
    TensorPower.consLevelMap, TensorProduct.map_tmul, PiTensorProduct.map_tprod]

private theorem actualMixedChange_word0 (m x : A) :
    (actualMixedChange.underlying.f 0).hom (m ⊗ₜ[ℤ] word0 x) =
      c m ⊗ₜ[ℤ] word0 (g x) := by
  rw [actualMixedChange, MixedComplex.coefficientFunctor_uncurry_map_f_tmul,
    algebra_word0]
  rfl

private theorem actualMixedChange_word1 (m x y : A) :
    (actualMixedChange.underlying.f 1).hom (m ⊗ₜ[ℤ] word1 x y) =
      c m ⊗ₜ[ℤ] word1 (g x) (g y) := by
  rw [actualMixedChange, MixedComplex.coefficientFunctor_uncurry_map_f_tmul,
    algebra_word1]
  rfl

private theorem actual_B_word0 (x : A) :
    (L.B 0).hom (word0 x) = word1 1 x + word1 x 1 := by
  simpa only [L, word0, word1, CyclicConnes.regularMixed,
    MixedComplex.ofBoundaryHomotopy_B, NonUnital.connesBoundaryHomotopy_hom] using
      NonUnital.connesBoundary_zero_tprod ℤ A x

example : ¬ Module.Flat ℤ A := by
  intro h
  letI : Module.Flat ℤ A := h
  have hr : IsRegular (2 : ℤ) := by constructor <;> intro x y h <;> omega
  have hi : Function.Injective (fun x : A => (2 : ℤ) • x) :=
    Module.Flat.isSMulRegular_of_isRegular hr
  have h2 : (2 : A) = 0 := by change Polynomial.C (2 : F) = 0; norm_num
  exact one_ne_zero (hi (by norm_num [zsmul_eq_mul, h2]))

example : gobj ≠ 𝟙 Aobj := by
  intro h
  have hv := congrArg (fun q : Aobj ⟶ Aobj => (q.hom Polynomial.X).coeff 3) h
  norm_num [gobj, g] at hv

example : f ≠ 𝟙 Mobj := by
  intro h
  have hv := congrArg (fun q : Mobj ⟶ Mobj => (q.hom Polynomial.X).coeff 2) h
  norm_num [f, c] at hv

example : coefficientRead
    ((Polynomial.X : A) ⊗ₜ[ℤ] word1 1 Polynomial.X) = 0 := by
  rw [coefficientRead_word]
  norm_num

example : coefficientRead
    (c Polynomial.X ⊗ₜ[ℤ] word1 1 Polynomial.X) = 0 := by
  rw [coefficientRead_word]
  norm_num [c]

example : coefficientRead
    ((Polynomial.X : A) ⊗ₜ[ℤ] word1 1 (g Polynomial.X)) = 0 := by
  rw [coefficientRead_word]
  norm_num

example : coefficientRead
    ((actualMixedChange.underlying.f 1).hom
      ((Polynomial.X : A) ⊗ₜ[ℤ] word1 1 Polynomial.X)) = 1 := by
  rw [actualMixedChange_word1, g.map_one, coefficientRead_word]
  norm_num [c, g]

example : actualMixedChange.underlying.f 1 ≠ 0 := by
  intro h
  have hv := congrArg (fun q => coefficientRead
    (q.hom ((Polynomial.X : A) ⊗ₜ[ℤ] word1 1 Polynomial.X))) h
  have hr : coefficientRead ((actualMixedChange.underlying.f 1).hom
      ((Polynomial.X : A) ⊗ₜ[ℤ] word1 1 Polynomial.X)) = 1 := by
    rw [actualMixedChange_word1, g.map_one, coefficientRead_word]
    norm_num [c, g]
  rw [hr] at hv
  norm_num at hv

private theorem changed_B_read :
    coefficientRead ((LM.B 0).hom
      ((actualMixedChange.underlying.f 0).hom
        ((Polynomial.X : A) ⊗ₜ[ℤ] word0 Polynomial.X))) = 1 := by
  rw [actualMixedChange_word0, MixedComplex.coefficientFunctor_B_tmul,
    actual_B_word0, TensorProduct.tmul_add, map_add,
    coefficientRead_word, coefficientRead_word]
  norm_num [c, g]

example : coefficientRead ((LM.B 0).hom
    ((actualMixedChange.underlying.f 0).hom
      ((Polynomial.X : A) ⊗ₜ[ℤ] word0 Polynomial.X))) = 1 :=
  changed_B_read

example : coefficientRead ((actualMixedChange.underlying.f 1).hom
    ((LM.B 0).hom ((Polynomial.X : A) ⊗ₜ[ℤ] word0 Polynomial.X))) = 1 := by
  have hn := ConcreteCategory.congr_hom (actualMixedChange.comm_B 0)
    ((Polynomial.X : A) ⊗ₜ[ℤ] word0 Polynomial.X)
  exact (congrArg coefficientRead hn).symm.trans changed_B_read

example :
    (CyclicConnes.Researcher.alternatingAlgebraCoefficientFunctor ℤ).map gobj ≫
        (CyclicConnes.Researcher.algebraCoefficientComparison ℤ).hom.app Aobj =
      (CyclicConnes.Researcher.algebraCoefficientComparison ℤ).hom.app Aobj ≫
        (CyclicConnes.Researcher.regularAlgebraCoefficientFunctor ℤ).map gobj :=
  (CyclicConnes.Researcher.algebraCoefficientComparison ℤ).hom.naturality gobj

example :
    (CyclicConnes.Researcher.regularAlgebraCoefficientFunctor ℤ).map gobj ≫
        (CyclicConnes.Researcher.algebraCoefficientComparison ℤ).inv.app Aobj =
      (CyclicConnes.Researcher.algebraCoefficientComparison ℤ).inv.app Aobj ≫
        (CyclicConnes.Researcher.alternatingAlgebraCoefficientFunctor ℤ).map gobj :=
  (CyclicConnes.Researcher.algebraCoefficientComparison ℤ).inv.naturality gobj

example :
    (((CyclicConnes.Researcher.algebraCoefficientComparison ℤ).inv.app Aobj).app Mobj) =
      (ResolvedCoefficientTensor.homotopyTransformation ℤ
        (CyclicConnes.liftedComparisonHomotopyEquiv ℤ A).inv).app Mobj :=
  CyclicConnes.Researcher.algebraCoefficientComparison_inv_app ℤ Aobj Mobj

private abbrev TA := CyclicConnes.SBIComparison.simultaneousAlternatingTriangleFunctor ℤ
private abbrev TR := CyclicConnes.SBIComparison.simultaneousRegularTriangleFunctor ℤ
private abbrev e := CyclicConnes.SBIComparison.simultaneousTriangleComparison ℤ

example : TA.map changeMap ≫ e.hom.app input = e.hom.app input ≫ TR.map changeMap :=
  e.hom.naturality changeMap

example : TR.map changeMap ≫ e.inv.app input = e.inv.app input ≫ TA.map changeMap :=
  e.inv.naturality changeMap

example : IsIso (e.hom.app input) := by infer_instance

example : IsIso (e.inv.app input) := by infer_instance

private abbrev WH := Triangle.homologyBoundaryWindowFunctor
  (HomotopyCategory.homologyFunctor (ModuleCat ℤ) (.up ℤ) 0) (-2) (-1) (by norm_num)
private abbrev ew := CyclicConnes.SBIComparison.simultaneousBoundaryWindowComparison
  ℤ (-2) (-1) (by norm_num)

example :
    (TA ⋙ WH).map changeMap ≫ ew.hom.app input =
      ew.hom.app input ≫ (TR ⋙ WH).map changeMap :=
  ew.hom.naturality changeMap

example :
    (TR ⋙ WH).map changeMap ≫ ew.inv.app input =
      ew.inv.app input ≫ (TA ⋙ WH).map changeMap :=
  ew.inv.naturality changeMap

example : IsIso (ComposableArrows.app' (ew.hom.app input) 3) := by infer_instance

example : IsIso (ComposableArrows.app' (ew.inv.app input) 0) := by infer_instance

example :
    (HomotopyCategory.homologyFunctor (ModuleCat ℤ) (.up ℤ) 0).homologySequenceδ
        ((CyclicConnes.SBIComparison.alternatingCoefficientTriangleFunctor ℤ A).obj Mobj)
        (-2) (-1) (by norm_num) =
      (HomotopyCategory.homologyFunctorFactors (ModuleCat ℤ) (.up ℤ) (-2)).hom.app _ ≫
        HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.descShortComplex
            (CyclicConnes.SBIComparison.alternatingCoefficientCochainSequence ℤ A Mobj)) (-2) ≫
        (CyclicConnes.SBIComparison.alternatingCoefficientCochain_shortExact ℤ A Mobj).
          δ (-2) (-1) (by norm_num) ≫
        (HomotopyCategory.homologyFunctorFactors (ModuleCat ℤ) (.up ℤ) (-1)).inv.app _ :=
  CyclicConnes.SBIComparison.coefficientNativeTriangleBoundary ℤ A Mobj 2 1 rfl

private abbrev HA := Functor.uncurry.obj
  (CyclicConnes.Researcher.alternatingAlgebraHomologyFunctor ℤ 1)
private abbrev HR := Functor.uncurry.obj
  (CyclicConnes.Researcher.regularAlgebraHomologyFunctor ℤ 1)
private abbrev eh := CyclicConnes.Researcher.simultaneousHomologyComparison ℤ 1

example : HA.map changeMap ≫ eh.hom.app input = eh.hom.app input ≫ HR.map changeMap :=
  eh.hom.naturality changeMap

example : HR.map changeMap ≫ eh.inv.app input = eh.inv.app input ≫ HA.map changeMap :=
  eh.inv.naturality changeMap

example : ((CyclicConnes.Researcher.algebraCoefficientHomologyComparison ℤ 1).app Aobj).app Mobj =
    CyclicConnes.resolvedComparisonIso ℤ A Mobj 1 :=
  CyclicConnes.Researcher.algebraCoefficientHomologyComparison_app ℤ Aobj Mobj 1

end ModuleCat.Algebra.Hochschild.CyclicConnesSimultaneousTriangleTests
