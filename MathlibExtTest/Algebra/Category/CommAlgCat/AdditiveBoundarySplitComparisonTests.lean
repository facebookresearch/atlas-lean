/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Category.CommAlgCat.PolynomialSplitComparison
import MathlibExt.Algebra.Category.CommAlgCat.PolynomialCotangentAugmentation
import MathlibExt.Algebra.Category.CommAlgCat.CanonicalPolynomialSplitting
import Mathlib.Tactic.NormNum

/-!
# Nonconstant polynomial boundaries and an augmentation-preserving comparison

Over k = ZMod 6, take the free algebra A = k[x] and its actual polynomial-comonad resolution.
The native free-algebra counit section yields a right extra degeneracy. Forgetting to modules
and applying Moore inclusion proves the additive resolution condition used by boundary lifts.

With a variable set in universe 1, the endpoints X ↦ [x²] and X ↦ [x]² have the same
augmentation x². Free evaluation of every degree-zero variable at 2 distinguishes them as
2 and 4. The constructed prism has these actual faces, so its module boundary has nonzero
detector 2 while augmenting to zero. The global splitting comparison is tested only through
its augmentation law, on the independently formed input [2*x²]; no identity value is assumed
for its chosen degree-zero component.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open scoped Simplicial

namespace MathlibExtTest.Algebra.Category.CommAlgCat.AdditiveBoundarySplitComparisonTests

private abbrev k := ZMod 6
private abbrev A : CommAlgCat.{0} k := (CommAlgCat.free.{0, 0} k).obj (Fin 1)
private abbrev x : A := MvPolynomial.X (0 : Fin 1)
private abbrev P := CommAlgCat.polynomialResolution.{0, 0} k A
private abbrev Q : Over ((SimplicialObject.const (CommAlgCat.{0} k)).obj A) := Over.mk P.hom
private abbrev counitSection := CommAlgCat.polynomialCounitSection.{0, 0} k (Fin 1)
private abbrev forgetModule : CommAlgCat.{0} k ⥤ ModuleCat.{0} k :=
  forget₂ (CommAlgCat.{0} k) (AlgCat.{0} k) ⋙ forget₂ (AlgCat.{0} k) (ModuleCat.{0} k)
private abbrev M := CommAlgCat.additiveAugmentedResolution.{0, 0} k A Q

private def algebraExtra : SimplicialObject.Augmented.RightExtraDegeneracy P :=
  Comonad.resolutionRightExtraOfCounitSection (CommAlgCat.polynomialComonad.{0, 0} k) A
    counitSection (CommAlgCat.polynomialCounitSection_counit.{0, 0} k (Fin 1))

private def moduleExtra : SimplicialObject.Augmented.RightExtraDegeneracy M :=
  algebraExtra.map forgetModule

private theorem additive_condition : CommAlgCat.additiveResolutionCondition.{0, 0} k A Q := by
  let _ : QuasiIso (AlternatingFaceMapComplex.ε.app M) := moduleExtra.quasiIso_augmentation
  let _ : QuasiIso (inclusionOfMooreComplexMap M.left) :=
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
      (Y := M.left)).quasiIso_hom
  change QuasiIso (inclusionOfMooreComplexMap M.left ≫ AlternatingFaceMapComplex.ε.app M)
  infer_instance

private abbrev point₀ (a : A) : Q.left.obj (op ⦋0⦌) :=
  CommAlgCat.polynomialResolutionGenerator.{0, 0} k A 0 a
private abbrev ε₀ := Q.hom.app (op ⦋0⦌)
private abbrev ε₁ := Q.hom.app (op ⦋1⦌)

private lemma point_augmentation (a : A) : ε₀.hom (point₀ a) = a :=
  CommAlgCat.polynomialResolution_augmentation_zero_generator.{0, 0} k A a

private lemma section_variable : counitSection.hom x = point₀ x := by
  change MvPolynomial.rename (R := k) (fun i : Fin 1 => MvPolynomial.X i)
    (MvPolynomial.X (0 : Fin 1)) = MvPolynomial.X (MvPolynomial.X (0 : Fin 1))
  exact MvPolynomial.rename_X _ _

private abbrev Variables := ULift.{1} (Fin 1)
private abbrev v : Variables := ULift.up (0 : Fin 1)
private def α : MvPolynomial Variables k →ₐ[k] A := MvPolynomial.aeval (fun _ => x ^ 2)
private def f : MvPolynomial Variables k →ₐ[k] Q.left.obj (op ⦋0⦌) :=
  MvPolynomial.aeval (fun _ => point₀ (x ^ 2))
private def g : MvPolynomial Variables k →ₐ[k] Q.left.obj (op ⦋0⦌) :=
  MvPolynomial.aeval (fun _ => (point₀ x) ^ 2)

private theorem f_augmentation : ε₀.hom.comp f = α := by
  apply MvPolynomial.algHom_ext
  intro i
  change ε₀.hom (MvPolynomial.aeval (fun _ : Variables => point₀ (x ^ 2))
    (MvPolynomial.X i)) = MvPolynomial.aeval (fun _ : Variables => x ^ 2) (MvPolynomial.X i)
  simp only [MvPolynomial.aeval_X, point_augmentation]

private theorem g_augmentation : ε₀.hom.comp g = α := by
  apply MvPolynomial.algHom_ext
  intro i
  change ε₀.hom (MvPolynomial.aeval (fun _ : Variables => (point₀ x) ^ 2)
    (MvPolynomial.X i)) = MvPolynomial.aeval (fun _ : Variables => x ^ 2) (MvPolynomial.X i)
  simp only [MvPolynomial.aeval_X, map_pow, point_augmentation]

private def freeEval : Q.left.obj (op ⦋0⦌) →ₐ[k] k :=
  (MvPolynomial.aeval (fun _ : A => (2 : k))).comp
    (CommAlgCat.polynomialResolutionObjIso.{0, 0} k A 0).hom.hom

private lemma free_point (a : A) : freeEval (point₀ a) = 2 := by
  change (MvPolynomial.aeval (fun _ : A => (2 : k)))
    ((CommAlgCat.polynomialResolutionObjIso.{0, 0} k A 0).hom.hom (point₀ a)) = _
  rw [CommAlgCat.polynomialResolutionObjIso_hom_generator]
  exact MvPolynomial.aeval_X (fun _ : A => (2 : k)) a

private lemma f_value : freeEval (f (MvPolynomial.X v)) = 2 := by
  change freeEval (MvPolynomial.aeval (fun _ : Variables => point₀ (x ^ 2))
    (MvPolynomial.X v)) = _
  rw [MvPolynomial.aeval_X]
  exact free_point (x ^ 2)

private lemma g_value : freeEval (g (MvPolynomial.X v)) = 4 := by
  change freeEval (MvPolynomial.aeval (fun _ : Variables => (point₀ x) ^ 2)
    (MvPolynomial.X v)) = _
  rw [MvPolynomial.aeval_X, map_pow, free_point]
  norm_num

private abbrev prism :=
  CommAlgCat.PolynomialBoundaryComparison.firstPrism.{0, 0, 1}
    k A Q Variables additive_condition α f g f_augmentation g_augmentation
private abbrev y : Q.left.obj (op ⦋1⦌) := prism (MvPolynomial.X v)

private lemma zero_face : (Q.left.δ (0 : Fin 2)).hom y = g (MvPolynomial.X v) :=
  AlgHom.congr_fun
    (CommAlgCat.PolynomialBoundaryComparison.firstPrism_zero_face.{0, 0, 1}
      k A Q Variables additive_condition α f g f_augmentation g_augmentation)
    (MvPolynomial.X v)

private lemma one_face : (Q.left.δ (1 : Fin 2)).hom y = f (MvPolynomial.X v) :=
  AlgHom.congr_fun
    (CommAlgCat.PolynomialBoundaryComparison.firstPrism_one_face.{0, 0, 1}
      k A Q Variables additive_condition α f g f_augmentation g_augmentation)
    (MvPolynomial.X v)

private lemma prism_augmentation : ε₁.hom y = x ^ 2 := by
  have h := CommAlgCat.PolynomialBoundaryComparison.boundaryLift_augmentation.{0, 0, 1}
    k A Q Variables additive_condition 0 α
    (fun j => Fin.cases g (fun _ => f) j) trivial
    (fun j => Fin.cases g_augmentation (fun _ => f_augmentation) j)
  have hv := AlgHom.congr_fun h (MvPolynomial.X v)
  change ε₁.hom y = α (MvPolynomial.X v) at hv
  exact hv.trans (MvPolynomial.aeval_X (fun _ : Variables => x ^ 2) v)

example : counitSection.hom (x ^ 2) = g (MvPolynomial.X v) ∧
    ε₀.hom (counitSection.hom (x ^ 2)) = x ^ 2 := by
  have h : counitSection.hom (x ^ 2) = g (MvPolynomial.X v) := by
    change counitSection.hom (x ^ 2) = MvPolynomial.aeval
      (fun _ : Variables => (point₀ x) ^ 2) (MvPolynomial.X v)
    rw [map_pow, section_variable, MvPolynomial.aeval_X]
  refine ⟨h, ?_⟩
  rw [h]
  have ha := AlgHom.congr_fun g_augmentation (MvPolynomial.X v)
  change ε₀.hom (g (MvPolynomial.X v)) = α (MvPolynomial.X v) at ha
  exact ha.trans (MvPolynomial.aeval_X (fun _ : Variables => x ^ 2) v)

example : freeEval ((Q.left.δ (0 : Fin 2)).hom y) = 4 ∧
    freeEval ((Q.left.δ (1 : Fin 2)).hom y) = 2 :=
  ⟨(congrArg freeEval zero_face).trans g_value, (congrArg freeEval one_face).trans f_value⟩

example : f ≠ g := by
  intro h
  have hv := congrArg (fun a : MvPolynomial Variables k →ₐ[k] Q.left.obj (op ⦋0⦌) =>
    freeEval (a (MvPolynomial.X v))) h
  rw [f_value, g_value] at hv
  norm_num at hv

example : ε₁.hom y = x ^ 2 := prism_augmentation

private abbrev B := (alternatingFaceMapComplex (ModuleCat.{0} k)).obj M.left
private abbrev boundary : B.X 0 := (B.d 1 0).hom (show B.X 1 from y)

private lemma boundary_equation :
    boundary = (Q.left.δ (0 : Fin 2)).hom y - (Q.left.δ (1 : Fin 2)).hom y := by
  have hd : B.d 1 0 = M.left.δ (0 : Fin 2) - M.left.δ (1 : Fin 2) := by
    rw [AlternatingFaceMapComplex.obj_d_eq, Fin.sum_univ_two]
    norm_num
  exact congrArg (fun h => h.hom (show B.X 1 from y)) hd

private lemma boundary_value : freeEval boundary = 2 := by
  rw [boundary_equation, map_sub, zero_face, one_face, g_value, f_value]
  norm_num

example : freeEval boundary = 2 := boundary_value

example : boundary ≠ 0 := by
  intro h
  have hv := congrArg freeEval h
  rw [boundary_value, map_zero] at hv
  norm_num at hv

example : ε₀.hom boundary = 0 := by
  rw [boundary_equation, map_sub, zero_face, one_face]
  have hg := AlgHom.congr_fun g_augmentation (MvPolynomial.X v)
  have hf := AlgHom.congr_fun f_augmentation (MvPolynomial.X v)
  change ε₀.hom (g (MvPolynomial.X v)) = α (MvPolynomial.X v) at hg
  change ε₀.hom (f (MvPolynomial.X v)) = α (MvPolynomial.X v) at hf
  rw [hg, hf, sub_self]

private abbrev splitting := CommAlgCat.canonicalPolynomialSplitting.{0, 0} k A
private abbrev comparison : Q ⟶ Q :=
  CommAlgCat.PolynomialSplitComparison.comparison splitting additive_condition
private def evalOne : A →ₐ[k] k := MvPolynomial.aeval (fun _ : Fin 1 => (1 : k))
private abbrev comparisonInput : Q.left.obj (op ⦋0⦌) := point₀ (2 * x ^ 2)

private lemma comparison_augmentation (a : Q.left.obj (op ⦋0⦌)) :
    ε₀.hom (((comparison.left.app (op ⦋0⦌))).hom a) = ε₀.hom a := by
  have h := congrArg (fun f => f.app (op ⦋0⦌)) comparison.w
  exact congrArg (fun f => f.hom a) h

private lemma comparison_value :
    evalOne (ε₀.hom ((comparison.left.app (op ⦋0⦌)).hom comparisonInput)) = 2 := by
  rw [comparison_augmentation, point_augmentation]
  have hx : evalOne x = 1 := MvPolynomial.aeval_X (fun _ : Fin 1 => (1 : k)) (0 : Fin 1)
  rw [map_mul, map_pow, hx]
  norm_num

example : evalOne (ε₀.hom ((comparison.left.app (op ⦋0⦌)).hom comparisonInput)) = 2 :=
  comparison_value

example : (comparison.left.app (op ⦋0⦌)).hom comparisonInput ≠ 0 := by
  intro h
  have hv := congrArg (fun a : Q.left.obj (op ⦋0⦌) => evalOne (ε₀.hom a)) h
  rw [comparison_value, map_zero, map_zero] at hv
  norm_num at hv

end MathlibExtTest.Algebra.Category.CommAlgCat.AdditiveBoundarySplitComparisonTests

end
