/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.AdjacentBarAlgebraMaps
public import MathlibExt.Algebra.Homology.Hochschild.AdjacentBarCoefficientComparison
public import MathlibExt.Algebra.Homology.Hochschild.KoszulAntisymmetrization
public import Mathlib.Algebra.Module.Opposite
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum

/-!
# Ordered outer actions and signed polynomial Koszul words

For regular `M₂(ℤ)` coefficients, the first bar endpoint acts on the right.
Coefficient `E₁₂`, first endpoint `E₂₁` and last endpoint one give `E₁₁`;
the reversed product is `E₂₂`, distinguished by an entry detector.

Two independent polynomial generators in the exterior Koszul comparison
give opposite signed ordered words. Independent polynomial evaluations
detect their coefficients one and minus one. A nonidentity algebra map
also changes every factor of an ordered bar word.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.AdjacentBar
open scoped TensorProduct

namespace OrderedBarMatrixComparison

private abbrev A := Matrix (Fin 2) (Fin 2) ℤ

private def e (i j : Fin 2) : A := Matrix.of (fun r c => if r = i ∧ c = j then 1 else 0)

private abbrev E12 := e 0 1
private abbrev E21 := e 1 0
private abbrev E11 := e 0 0
private abbrev E22 := e 1 1

private def emptyWord : Fin 0 → A := Fin.elim0

private def entryRead : A →ₗ[ℤ] ℤ :=
  (LinearMap.proj 0 : (Fin 2 → ℤ) →ₗ[ℤ] ℤ).comp
    (LinearMap.proj 0 : A →ₗ[ℤ] (Fin 2 → ℤ))

private def emptyRead : TensorPower ℤ 0 A →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℤ (Fin 0) ℤ).compLinearMap (fun _ => entryRead))

private def detector : A ⊗[ℤ] TensorPower ℤ 0 A →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp (TensorProduct.map entryRead emptyRead)

private lemma detector_word (m : A) :
    detector (m ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ emptyWord) = m 0 0 := by
  simp [detector, emptyRead, entryRead, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    TensorProduct.map_tmul, TensorProduct.lid_tmul]

private def barWord : (coefficientTensorFunctor ℤ A A).obj (envelopingBarDegree ℤ A 0) := by
  letI := EnvelopingCoefficient.rightEnvelopingModule ℤ A A
  letI : Module ℤ (envelopingBarDegree ℤ A 0).carrier :=
    Module.compHom _ (algebraMap ℤ (EnvelopingAlgebra ℤ A))
  exact TensorProduct.Balanced.mk ℤ (EnvelopingAlgebra ℤ A) A
    (envelopingBarDegree ℤ A 0).carrier E12
    (E21 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ (fun _ : Fin 1 => (1 : A)))

private lemma comparison_word : coefficientTensorLevelEquiv ℤ A A 0 barWord =
    E11 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ emptyWord := by
  have h := coefficientTensorLevelEquiv_mk_tprod ℤ A A 0 E12 E21
    (fun _ : Fin 1 => (1 : A))
  have houter : (MulOpposite.op E21 • ((1 : A) • E12) : A) = E11 := by
    change E12 * E21 = E11
    decide
  have htail : Fin.init (fun _ : Fin 1 => (1 : A)) = emptyWord := Subsingleton.elim _ _
  simpa only [barWord, houter, htail] using h

/-- The actual comparison detects the right outer action, rather than its reversal. -/
example : coefficientTensorLevelEquiv ℤ A A 0 barWord =
      E11 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ emptyWord ∧
    coefficientTensorLevelEquiv ℤ A A 0 barWord ≠
      E22 ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ emptyWord := by
  refine ⟨comparison_word, ?_⟩
  intro h
  have hd := congrArg detector h
  rw [comparison_word, detector_word, detector_word] at hd
  change (1 : ℤ) = 0 at hd
  exact one_ne_zero hd

end OrderedBarMatrixComparison

namespace SignedPolynomialKoszulComparison

private abbrev A := MvPolynomial (Fin 2) ℤ
private abbrev E := EnvelopingAlgebra ℤ A
private abbrev X : A := MvPolynomial.X (0 : Fin 2)
private abbrev Y : A := MvPolynomial.X (1 : Fin 2)

private def evalZero : A →ₗ[ℤ] ℤ :=
  (MvPolynomial.aeval (fun _ : Fin 2 => (0 : ℤ))).toLinearMap

private def evalX : A →ₗ[ℤ] ℤ :=
  (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (1 : ℤ) else 0)).toLinearMap

private def evalY : A →ₗ[ℤ] ℤ :=
  (MvPolynomial.aeval (fun i : Fin 2 => if i = 1 then (1 : ℤ) else 0)).toLinearMap

private def evalFamily (l r : A →ₗ[ℤ] ℤ) (i : Fin 3) : A →ₗ[ℤ] ℤ :=
  if i = 0 then l else if i = 1 then r else evalZero

private def tailRead (l r : A →ₗ[ℤ] ℤ) : TensorPower ℤ 3 A →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℤ (Fin 3) ℤ).compLinearMap (evalFamily l r))

private def reader (l r : A →ₗ[ℤ] ℤ) : A ⊗[ℤ] TensorPower ℤ 3 A →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap.comp (TensorProduct.map evalZero (tailRead l r))

private lemma reader_word (l r : A →ₗ[ℤ] ℤ) (a : Fin 2 → A) :
    reader l r (unitOuterWord ℤ A 2 a) = l (a 0) * r (a 1) := by
  simp [reader, tailRead, evalFamily, evalZero, unitOuterWord,
    PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_three]

private def generators : Fin 2 → A := fun i => if i = 0 then X else Y

private def wedge : ⋀[E]^2 (E ⊗[ℤ] A) :=
  exteriorPower.ιMulti E 2 (fun i => (1 : E) ⊗ₜ[ℤ] generators i)

private def compared : envelopingBarDegree ℤ A 2 :=
  koszulAntisymmetrizationLevel ℤ A A (LinearMap.id : A →ₗ[ℤ] A) 2 wedge

private lemma compared_alt : compared = antisymmetricBarWord ℤ A 2 generators := by
  exact koszulAntisymmetrizationLevel_ιMulti ℤ A A
    (LinearMap.id : A →ₗ[ℤ] A) 2 generators

private def transposition : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private lemma permutations_two :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, transposition} := by decide

private lemma transposition_sign : (Equiv.Perm.sign transposition : ℤ) = -1 :=
  congrArg (fun z : ℤˣ => (z : ℤ))
    (Equiv.Perm.sign_swap (x := (0 : Fin 2)) (y := 1) (by decide))

private lemma reader_alt (l r : A →ₗ[ℤ] ℤ) :
    reader l r (antisymmetricBarWord ℤ A 2 generators) =
      l X * r Y - l Y * r X := by
  rw [antisymmetricBarWord, map_sum, permutations_two]
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ transposition := by decide
  simp [hne, map_zsmul, transposition_sign, reader_word, generators,
    transposition, Function.comp_def, sub_eq_add_neg]

/-- Independent ordered-word readers detect both integral antisymmetrization signs. -/
example : reader evalX evalY compared = 1 ∧ reader evalY evalX compared = -1 := by
  rw [compared_alt, reader_alt, reader_alt]
  simp [evalX, evalY, X, Y]

private def substitution : A →ₐ[ℤ] A :=
  MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then X + 1 else Y + 2)

private lemma substitution_X : substitution X = X + 1 := by
  simp [substitution, X]

private lemma substitution_Y : substitution Y = Y + 2 := by
  simp [substitution, Y]

private def orderedTail : Fin 2 → A := fun i => if i = 0 then Y ^ 2 else X + 1

private def changedTail : Fin 2 → A :=
  fun i => if i = 0 then (Y + 2) ^ 2 else (X + 1) + 1

private lemma substitution_tail :
    (fun i => substitution (orderedTail i)) = changedTail := by
  funext i
  fin_cases i
  · simp [orderedTail, changedTail, map_pow, substitution_Y]
  · simp [orderedTail, changedTail, map_add, substitution_X]

/-- A nonidentity algebra homomorphism acts on every factor without reordering the bar word. -/
example : barAlgebraLevelMap ℤ substitution 1
      (X ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ orderedTail) =
        (X + 1) ⊗ₜ[ℤ] PiTensorProduct.tprod ℤ changedTail ∧ substitution X ≠ X := by
  constructor
  · rw [barAlgebraLevelMap_tprod, substitution_X, substitution_tail]
  · rw [substitution_X]
    intro h
    have hz : (1 : A) = 0 := by
      exact add_left_cancel (show X + 1 = X + 0 by simpa only [add_zero] using h)
    exact one_ne_zero hz

end SignedPolynomialKoszulComparison
