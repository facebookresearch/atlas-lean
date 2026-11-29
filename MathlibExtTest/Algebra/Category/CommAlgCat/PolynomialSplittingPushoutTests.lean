/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.CotangentPushout.PolynomialSplitting
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
public import Mathlib.Data.ZMod.Basic

/-!
# Polynomial generators, degeneracy-compatible evaluation, and tensor pushout

Over `ZMod 6`, the generator indexed by the square of a degree-zero variable has face
coordinates `4` and `2`. These coordinates earn its nondegeneracy in the entire underlying
simplicial set. Assigning every nondegenerate variable the value `2` then gives a genuine
example where the polynomial splitting's degree maps commute with a degeneracy and fail
naturality for the zeroth face.

The tensor-pushout cases use `ℤ → ZMod 6` and variable types in `Type 1`. They compute the
free-algebra comparison on independently formed tensors and the mapped canonical summand
inclusion and polynomial coordinates.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CommAlgCat
open CommAlgCat.CanonicalPolynomialGeneratorPoints
open scoped Simplicial TensorProduct

namespace PolynomialSplittingPushoutTests

private abbrev k := ZMod 6
private abbrev A : CommAlgCat.{0} k := CommAlgCat.of k k
private abbrev P := resolution.{0, 0} k A
private abbrev X := underlying.{0, 0} k A

private abbrev basePoint : P.obj (op ⦋0⦌) := point k A 0 (1 : k)
private def squareIndex : Index k A 1 := basePoint ^ 2
private def squarePoint : P.obj (op ⦋1⦌) := point k A 1 squareIndex

private def evalTwo : P.obj (op ⦋0⦌) ⟶ A :=
  (polynomialResolutionObjIso.{0, 0} k A 0).hom ≫
    CommAlgCat.ofHom (MvPolynomial.aeval (fun _ : Index k A 0 => (2 : k)))

private theorem evalTwo_point (a : Index k A 0) :
    evalTwo.hom (point k A 0 a) = 2 := by
  change (MvPolynomial.aeval (fun _ : Index k A 0 => (2 : k)))
    ((polynomialResolutionObjIso.{0, 0} k A 0).hom.hom
      (polynomialResolutionGenerator k A 0 a)) = 2
  rw [polynomialResolutionObjIso_hom_generator, MvPolynomial.aeval_X]

private theorem evalTwo_squareIndex : evalTwo.hom squareIndex = 4 := by
  change evalTwo.hom ((point k A 0 (1 : k)) ^ 2) = 4
  rw [map_pow, evalTwo_point]
  decide

private theorem face_zero : (P.δ (0 : Fin 2)).hom squarePoint = squareIndex :=
  polynomialResolution_face_zero_generator k A 0 squareIndex

private theorem face_one : (P.δ (1 : Fin 2)).hom squarePoint = basePoint := by
  have h := polynomialResolution_face_succ_generator k A (0 : Fin 1) squareIndex
  change (P.δ (1 : Fin 2)).hom squarePoint =
    point k A 0 (((polynomialComonad.{0, 0} k).ε.app A).hom squareIndex) at h
  have hi : ((polynomialComonad.{0, 0} k).ε.app A).hom squareIndex = 1 := by
    let f : P.obj (op ⦋0⦌) →ₐ[k] k := ((polynomialComonad.{0, 0} k).ε.app A).hom
    have hb : f basePoint = 1 := polynomialComonad_counit_X k A (1 : k)
    have hp : f squareIndex = (f basePoint) ^ 2 := map_pow f basePoint 2
    exact hp.trans ((congrArg (fun a : k => a ^ 2) hb).trans (one_pow 2))
  exact h.trans (congrArg (point k A 0) hi)

private theorem squarePoint_nondegenerate : squarePoint ∈ X.nonDegenerate 1 := by
  change squarePoint ∉ X.degenerate 1
  intro hg
  rw [SSet.degenerate_eq_iUnion_range_σ] at hg
  rcases Set.mem_iUnion.1 hg with ⟨i, y, hy⟩
  have hi : i = (0 : Fin 1) := by
    apply Fin.ext
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  subst i
  change (P.σ (0 : Fin 1)).hom y = squarePoint at hy
  have hgen : IsGenerator k A 1 ((P.σ (0 : Fin 1)).hom y) := by
    rw [hy]
    exact point_isGenerator k A 1 squareIndex
  obtain ⟨a, ha⟩ := degeneracy_preimage_generator k A (0 : Fin 1) y hgen
  rw [ha] at hy
  have hs : (P.σ (0 : Fin 1)).hom (point k A 0 a) =
      point k A 1 (point k A 0 a) :=
    polynomialResolution_degeneracy_zero_generator k A 0 a
  have hp : point k A 0 a = squareIndex :=
    point_injective k A 1 (hs.symm.trans hy)
  have he := congrArg (fun z : P.obj (op ⦋0⦌) => evalTwo.hom z) hp
  rw [evalTwo_point, evalTwo_squareIndex] at he
  exact (by decide : (2 : k) ≠ 4) he

private def v0 : Variables k A 0 := ⟨1, by
  rw [SSet.nonDegenerate_zero]
  exact Set.mem_univ _⟩
private def v1 : Variables k A 1 := ⟨squareIndex, squarePoint_nondegenerate⟩
private abbrev s := canonicalPolynomialSplitting.{0, 0} k A
private abbrev Q : SimplicialObject (CommAlgCat.{0} k) :=
  (SimplicialObject.const (CommAlgCat.{0} k)).obj A
private def images : ∀ n, s.variables n → Q.obj (op ⦋n⦌) := fun _ _ => 2
private abbrev degreeMap (n : ℕ) : P.obj (op ⦋n⦌) ⟶ A :=
  s.degreeMap images (op ⦋n⦌)

private theorem degreeMap_point (n : ℕ) (v : Variables k A n) :
    (degreeMap n).hom (point k A n v.val) = 2 := by
  have h := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom
    (s.distinguished_degreeMap images n)) (MvPolynomial.X v)
  change (degreeMap n).hom ((s.splitting.ι n).hom (MvPolynomial.X v)) =
    (s.generatorMap images n).hom (MvPolynomial.X v) at h
  rw [canonicalPolynomialSplitting_ι_X] at h
  have he : (s.generatorMap images n).hom (MvPolynomial.X v) = 2 := by
    change (MvPolynomial.aeval (fun _ : Variables k A n => (2 : k)))
      (MvPolynomial.X v) = 2
    exact MvPolynomial.aeval_X _ _
  exact h.trans he

private theorem degreeMap_basePoint : (degreeMap 0).hom basePoint = 2 :=
  degreeMap_point 0 v0

private theorem degreeMap_squareIndex : (degreeMap 0).hom squareIndex = 4 := by
  change (degreeMap 0).hom (basePoint ^ 2) = 4
  rw [map_pow, degreeMap_basePoint]
  decide

private theorem degreeMap_squarePoint : (degreeMap 1).hom squarePoint = 2 :=
  degreeMap_point 1 v1

private def degeneratePoint : P.obj (op ⦋1⦌) := (P.σ (0 : Fin 1)).hom basePoint

private theorem degreeMap_degeneratePoint : (degreeMap 1).hom degeneratePoint = 2 := by
  have h := AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom
    (s.degreeMap_epi_naturality images (SimplexCategory.σ (0 : Fin 1)).op)) basePoint
  change (degreeMap 1).hom degeneratePoint = (degreeMap 0).hom basePoint at h
  exact h.trans degreeMap_basePoint

-- The two actual faces have distinct, nonzero polynomial-evaluation coordinates.
example : evalTwo.hom ((P.δ (0 : Fin 2)).hom squarePoint) = (4 : k) := by
  rw [face_zero, evalTwo_squareIndex]

example : evalTwo.hom ((P.δ (1 : Fin 2)).hom squarePoint) = (2 : k) := by
  rw [face_one]
  exact evalTwo_point (1 : k)

example : squarePoint ∈ X.nonDegenerate 1 := squarePoint_nondegenerate

-- The canonical nondegenerate summand is used at its actual polynomial variable.
example : (s.splitting.ι 1).hom (MvPolynomial.X v1) = squarePoint :=
  canonicalPolynomialSplitting_ι_X k A 1 v1

example : (degreeMap 1).hom squarePoint = (2 : k) := degreeMap_squarePoint

-- Before the zeroth face the value is 2; after the face the square evaluates to 4.
example :
    (P.map (SimplexCategory.δ (0 : Fin 2)).op ≫ degreeMap 0).hom squarePoint = (4 : k) ∧
      (degreeMap 1 ≫ Q.map (SimplexCategory.δ (0 : Fin 2)).op).hom squarePoint = (2 : k) := by
  constructor
  · change (degreeMap 0).hom ((P.δ (0 : Fin 2)).hom squarePoint) = 4
    rw [face_zero, degreeMap_squareIndex]
  · change (degreeMap 1).hom squarePoint = 2
    exact degreeMap_squarePoint

example : P.map (SimplexCategory.δ (0 : Fin 2)).op ≫ degreeMap 0 ≠
    degreeMap 1 ≫ Q.map (SimplexCategory.δ (0 : Fin 2)).op := by
  intro h
  have he := congrArg (fun f : P.obj (op ⦋1⦌) ⟶ A => f.hom squarePoint) h
  change (degreeMap 0).hom ((P.δ (0 : Fin 2)).hom squarePoint) =
    (degreeMap 1).hom squarePoint at he
  rw [face_zero, degreeMap_squareIndex, degreeMap_squarePoint] at he
  exact (by decide : (4 : k) ≠ 2) he

-- The genuinely degenerate point satisfies the epimorphism-naturality law at value 2.
example : degeneratePoint ∈ X.degenerate 1 := X.σ_mem_degenerate (0 : Fin 1) basePoint

example : (degreeMap 1).hom degeneratePoint = (2 : k) := degreeMap_degeneratePoint

-- Scalar pushout retains an independently supplied variable index in Type 1.
private abbrev V := ULift.{1} (Fin 1)
private def i : V := ULift.up 0
private abbrev freeComparison := CotangentPushout.freeAlgebraIso.{0, 1, 0} ℤ k V
private abbrev evaluate : MvPolynomial V k →ₐ[k] k :=
  MvPolynomial.aeval (fun _ => (2 : k))

example : freeComparison.hom.hom ((1 : k) ⊗ₜ[ℤ] (MvPolynomial.X i)) =
    (MvPolynomial.X i : MvPolynomial V k) :=
  CotangentPushout.freeAlgebraIso_generator ℤ k V i

example : evaluate (freeComparison.hom.hom ((1 : k) ⊗ₜ[ℤ] (MvPolynomial.X i))) =
    (2 : k) ∧ (2 : k) ≠ 0 := by
  constructor
  · rw [CotangentPushout.freeAlgebraIso_generator]
    exact MvPolynomial.aeval_X _ _
  · decide

example : evaluate (freeComparison.hom.hom ((2 : k) ⊗ₜ[ℤ] (MvPolynomial.X i))) =
    (4 : k) := by
  change evaluate (MvPolynomial.algebraTensorAlgEquiv ℤ k
    ((2 : k) ⊗ₜ[ℤ] (MvPolynomial.X i))) = 4
  rw [MvPolynomial.algebraTensorAlgEquiv_tmul, MvPolynomial.map_X, map_smul]
  rw [MvPolynomial.aeval_X]
  change (2 : k) * 2 = 4
  decide

example : freeComparison.inv.hom (MvPolynomial.X i) =
    (1 : k) ⊗ₜ[ℤ] (MvPolynomial.X i : MvPolynomial V ℤ) := by
  change (MvPolynomial.algebraTensorAlgEquiv ℤ k).symm (MvPolynomial.X i) = _
  exact MvPolynomial.algebraTensorAlgEquiv_symm_X ℤ k i

-- Tensoring a canonical splitting also retains its Type 1 summand variables and inclusion.
private abbrev Aℤ : CommAlgCat.{1} ℤ := CommAlgCat.of ℤ (MvPolynomial V ℤ)
private abbrev sℤ := canonicalPolynomialSplitting.{0, 1} ℤ Aℤ
private abbrev pushed := CotangentPushout.polynomialSplitting.{0, 1, 0} ℤ k sℤ
private def w : sℤ.variables 0 := ⟨MvPolynomial.X i, by
  rw [SSet.nonDegenerate_zero]
  exact Set.mem_univ _⟩

example : (pushed.splitting.ι 0).hom ((1 : k) ⊗ₜ[ℤ] (MvPolynomial.X w)) =
    (1 : k) ⊗ₜ[ℤ] (point ℤ Aℤ 0 w.val) := by
  let y : sℤ.splitting.N 0 := MvPolynomial.X w
  let f : sℤ.splitting.N 0 ⟶ (resolution ℤ Aℤ).obj (op ⦋0⦌) := sℤ.splitting.ι 0
  have hm := CotangentPushout.algebraFunctor_map_tmul.{0, 1, 0} ℤ k f (1 : k) y
  have hv : f.hom y = point ℤ Aℤ 0 w.val := canonicalPolynomialSplitting_ι_X ℤ Aℤ 0 w
  have hp := hm.trans (congrArg
    (fun z : (resolution ℤ Aℤ).obj (op ⦋0⦌) => (1 : k) ⊗ₜ[ℤ] z) hv)
  have hi := CotangentPushout.polynomialSplitting_inclusion.{0, 1, 0} ℤ k sℤ 0
  have hx := congrArg (fun g : pushed.splitting.N 0 ⟶
      (CotangentPushout.algebraFunctor.{0, 1, 0} ℤ k).obj
        ((resolution ℤ Aℤ).obj (op ⦋0⦌)) => g.hom ((1 : k) ⊗ₜ[ℤ] y)) hi
  exact hx.trans hp

example : (pushed.polynomialIso 0).hom.hom ((1 : k) ⊗ₜ[ℤ] (MvPolynomial.X w)) =
    (MvPolynomial.X w : MvPolynomial (pushed.variables 0) k) := by
  let y : sℤ.splitting.N 0 := MvPolynomial.X w
  let f := (sℤ.polynomialIso 0).hom
  let H := CotangentPushout.algebraFunctor.{0, 1, 0} ℤ k
  let e := CotangentPushout.freeAlgebraIso.{0, 1, 0} ℤ k (sℤ.variables 0)
  have hy : f.hom y = MvPolynomial.X w := rfl
  have hm := CotangentPushout.algebraFunctor_map_tmul.{0, 1, 0} ℤ k f (1 : k) y
  have ht := hm.trans (congrArg
    (fun z : (CommAlgCat.free.{0, 1} ℤ).obj (sℤ.variables 0) => (1 : k) ⊗ₜ[ℤ] z) hy)
  have hc : (pushed.polynomialIso 0).hom.hom ((1 : k) ⊗ₜ[ℤ] y) =
      e.hom.hom ((H.map f).hom ((1 : k) ⊗ₜ[ℤ] y)) := rfl
  exact hc.trans ((congrArg e.hom.hom ht).trans
    (CotangentPushout.freeAlgebraIso_generator.{0, 1, 0} ℤ k (sℤ.variables 0) w))

end PolynomialSplittingPushoutTests
