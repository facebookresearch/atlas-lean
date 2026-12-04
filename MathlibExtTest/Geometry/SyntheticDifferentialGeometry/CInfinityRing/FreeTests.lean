/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.CInfinityRing.Free
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Consumers of C∞-rings and their free objects

These tests include arbitrary carrier universes, nullary operations, a degenerate ring,
a two-component nondegenerate ring, and exponential as well as polynomial operations.
The free bijections are tested in both directions on nonconstant maps and distinct
coordinate values. No coercion from arbitrary real-algebra maps to smooth-operation
homomorphisms is installed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ContDiff Manifold
open SyntheticDifferentialGeometry SyntheticDifferentialGeometry.CInfinityRing
open SyntheticDifferentialGeometry.Smooth

namespace MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.FreeTests

universe u v

private def exponential : SmoothOperation 1 :=
  ⟨fun x ↦ Real.exp (x 0),
    (Real.contDiff_exp.comp (SmoothOperation.proj 1 0).contMDiff.contDiff).contMDiff⟩

private def square : SmoothOperation 1 :=
  SmoothOperation.proj 1 0 * SmoothOperation.proj 1 0

private def shift : SmoothOperation 1 :=
  SmoothOperation.proj 1 0 + SmoothOperation.constant 1 1

private def mixed : SmoothOperation 2 :=
  SmoothOperation.proj 2 0 * SmoothOperation.proj 2 1

private def curve : CartesianSpace.mk 1 ⟶ CartesianSpace.mk 2 :=
  SmoothOperation.tuple ![SmoothOperation.proj 1 0, square]

private def realPair : Fin 2 → real := (![3, 5] : Fin 2 → ℝ)

private def twoPointRing : CInfinityRing where
  Carrier := ℝ × ℝ
  eval f a := (f (WithLp.toLp 2 (fun i ↦ (a i).1)),
    f (WithLp.toLp 2 (fun i ↦ (a i).2)))
  eval_proj _ _ := rfl
  eval_subst _ _ _ := rfl

private def firstPoint : Hom twoPointRing real where
  toFun := Prod.fst
  map_eval _ _ := rfl

private def zeroRing : CInfinityRing where
  Carrier := PUnit
  eval _ _ := PUnit.unit
  eval_proj _ _ := Subsingleton.elim _ _
  eval_subst _ _ _ := rfl

-- No nontriviality or topology is required of the carrier.
example : (0 : zeroRing) = 1 := rfl

example (R : CInfinityRing.{u}) : CommRing R := inferInstance
example (R : CInfinityRing.{u}) : Algebra ℝ R := inferInstance

example (R : CInfinityRing.{u}) (r : ℝ) (a : Fin 0 → R) :
    R.eval (SmoothOperation.constant 0 r) a = R.scalar r := R.eval_constant r a

example (R : CInfinityRing.{u}) (f : SmoothOperation 0) (a : Fin 0 → R) :
    R.eval f a = R.scalar (f 0) := R.eval_nullary f a

example (R : CInfinityRing.{u}) (r : ℝ) (a : Fin 3 → R) :
    R.eval (SmoothOperation.constant 3 r) a = algebraMap ℝ R r := by
  rw [R.eval_constant, R.algebraMap_eq_scalar]

example (R : CInfinityRing.{u}) (a b c : R) :
    R.eval (SmoothOperation.proj 3 2) ![a, b, c] = c := R.eval_proj _ _

example (R : CInfinityRing.{u}) (a b : R) :
    R.eval (SmoothOperation.proj 2 0 + SmoothOperation.proj 2 1) ![a, b] = a + b := by
  simp only [R.eval_add, R.eval_proj, Matrix.cons_val]

example (R : CInfinityRing.{u}) (a b : R) : R.eval mixed ![a, b] = a * b := by
  change R.eval (SmoothOperation.proj 2 0 * SmoothOperation.proj 2 1) ![a, b] = a * b
  simpa only [R.eval_proj, Matrix.cons_val] using
    R.eval_mul (SmoothOperation.proj 2 0) (SmoothOperation.proj 2 1) ![a, b]

example (R : CInfinityRing.{u}) (a : R) :
    R.eval (-SmoothOperation.proj 1 0) ![a] = -a := by
  simpa only [R.eval_proj, Matrix.cons_val] using R.eval_neg (SmoothOperation.proj 1 0) ![a]

example (R : CInfinityRing.{u}) (a : Fin 0 → R) :
    R.eval (0 : SmoothOperation 0) a = 0 ∧ R.eval (1 : SmoothOperation 0) a = 1 :=
  ⟨R.eval_zero a, R.eval_one a⟩

example (R : CInfinityRing.{u}) (r : ℝ) (f : SmoothOperation 2) (a : Fin 2 → R) :
    R.eval (r • f) a = r • R.eval f a := R.eval_smul r f a

example (R : CInfinityRing.{u}) (a b c : R) : a * (b + c) = a * b + a * c := mul_add a b c

example (r : ℝ) : realAlgEquiv (real.scalar r) = r := rfl
example (r : ℝ) : realAlgEquiv.symm (realAlgEquiv r) = r := rfl

-- Type-level smoke test only; the semantic counterexample is in NonSmoothAlgebraMap.
example (R S : CInfinityRing.{u}) (_h : R →ₐ[ℝ] S) : True := by
  fail_if_success have _ : Hom R S := _h
  trivial

example {R : CInfinityRing.{u}} {S : CInfinityRing.{v}}
    (h k : Hom R S) (hhk : h.toAlgHom = k.toAlgHom) : h = k :=
  Hom.toAlgHom_injective hhk

example (R : CInfinityRing.{u}) (r : ℝ) :
    (fromReal R).toAlgHom r = R.scalar r := rfl

example (R : CInfinityRing.{u}) (h : Hom real R) : h = fromReal R := fromReal_unique R h

example : fromReal twoPointRing (4 : ℝ) = ((4, 4) : ℝ × ℝ) := rfl

example : firstPoint (fromReal twoPointRing (4 : ℝ)) = (4 : ℝ) := rfl

example (R : CInfinityRing.{u}) (a : Fin 2 → R) (i : Fin 2) :
    freeLift R a (freeCoordinate 2 i) = a i := freeLift_coordinate R a i

example (R : CInfinityRing.{u}) (a : Fin 2 → R) (f : free 2) :
    (freeLift R a).toAlgHom f = R.eval f a := by
  calc
    (freeLift R a).toAlgHom f = freeLift R a f := Hom.toAlgHom_apply _ _
    _ = R.eval f a := freeLift_apply R a f

example : freeLift real realPair mixed = (15 : ℝ) := by
  change (3 : ℝ) * 5 = 15
  norm_num

example : freeLift twoPointRing ![(3, 5), (7, 11)] mixed = ((21, 55) : ℝ × ℝ) := by
  change ((3 : ℝ) * 7, (5 : ℝ) * 11) = (21, 55)
  norm_num

example : (freeHomEquiv real 2 (freeLift real realPair)) 1 = (5 : ℝ) :=
  freeHomEquiv_apply real 2 (freeLift real realPair) 1

example : (freeHomEquiv real 2).symm realPair mixed = (15 : ℝ) := by
  change (3 : ℝ) * 5 = 15
  norm_num

-- The left round trip recovers a genuinely nonlinear operation at distinct coordinates.
example : (freeHomEquiv real 2).symm
    (freeHomEquiv real 2 (freeLift real realPair)) (exponential.subst ![mixed]) = Real.exp 15 := by
  change Real.exp ((3 : ℝ) * 5) = Real.exp 15
  congr 1
  norm_num

-- The right round trip recovers the tuple, not merely its sum or first coordinate.
example : freeHomEquiv twoPointRing 2
    ((freeHomEquiv twoPointRing 2).symm ![(3, 5), (7, 11)]) = ![(3, 5), (7, 11)] :=
  (freeHomEquiv twoPointRing 2).apply_symm_apply _

example {R : CInfinityRing.{u}} {n : ℕ} (h k : Hom (free n) R)
    (hhk : ∀ i, h (freeCoordinate n i) = k (freeCoordinate n i)) : h = k := freeHom_ext hhk

example : freeHomEquiv real 2
    (firstPoint.comp (freeLift twoPointRing ![(3, 5), (7, 11)])) =
      (![3, 7] : Fin 2 → ℝ) := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun i ↦ Fin.elim0 i)) i

example (a : Fin 2 → twoPointRing) :
    freeLift real (fun i ↦ firstPoint (a i)) = firstPoint.comp (freeLift twoPointRing a) :=
  freeLift_natural firstPoint a

example (k : Hom (free 2) twoPointRing) :
    freeHomEquiv real 2 (firstPoint.comp k) =
      fun i ↦ firstPoint (freeHomEquiv twoPointRing 2 k i) :=
  freeHomEquiv_natural firstPoint k

example (R : CInfinityRing.{u}) : Unique (Hom (free 0) R) := inferInstance

example : (freeZeroIsoReal.hom (SmoothOperation.constant 0 7)) = (7 : ℝ) := rfl

example (x : EuclideanSpace ℝ (Fin 0)) : freeZeroIsoReal.inv (11 : ℝ) x = 11 := rfl

example (f : free 0) : freeZeroIsoReal.inv (freeZeroIsoReal.hom f) = f := by
  apply ContMDiffMap.ext
  intro x
  exact congrArg f (Subsingleton.elim 0 x)

example (r : ℝ) : freeZeroIsoReal.hom (freeZeroIsoReal.inv r) = r := rfl

example (R : CInfinityRing) : realIsInitial.to R = fromReal R := rfl

-- Arity-zero substitution is included in the smooth theory.
example : (SmoothOperation.constant 0 7).subst (fun i : Fin 0 ↦ Fin.elim0 i) =
    SmoothOperation.constant 3 7 := SmoothOperation.constant_subst _ _

example : (exponential.subst ![square]).subst ![shift] =
    exponential.subst (fun i ↦ (![square] i).subst ![shift]) :=
  SmoothOperation.subst_assoc _ _ _

example : (exponential.subst ![square]).subst ![shift] (WithLp.toLp 2 ![2]) = Real.exp 9 := by
  rw [SmoothOperation.subst_apply]
  change Real.exp (((2 : ℝ) + 1) * (2 + 1)) = Real.exp 9
  congr 1
  norm_num

example : (exponential.subst ![shift]).subst ![square] (WithLp.toLp 2 ![2]) = Real.exp 5 := by
  change Real.exp (((2 : ℝ) * 2) + 1) = Real.exp 5
  congr 1
  norm_num

example : SmoothOperation.ofArrow exponential.toArrow = exponential :=
  SmoothOperation.ofArrow_toArrow _

example : (SmoothOperation.ofArrow exponential.toArrow).toArrow = exponential.toArrow :=
  SmoothOperation.toArrow_ofArrow _

example : SmoothOperation.tuple (SmoothOperation.coordinate curve) = curve :=
  SmoothOperation.tuple_coordinate curve

example : SmoothOperation.coordinate (exponential.toArrow ≫ curve) 1 =
    (SmoothOperation.coordinate curve 1).subst (SmoothOperation.coordinate exponential.toArrow) :=
  SmoothOperation.coordinate_comp _ _ _

example : (freeHomEquivMap 2 1).symm curve mixed (WithLp.toLp 2 ![3]) = 27 := by
  change ((3 : ℝ) * (3 * 3)) = 27
  norm_num

example : (freeHomEquivMap 2 1 ((freeHomEquivMap 2 1).symm curve))
    (WithLp.toLp 2 ![3]) 1 = 9 := by
  change (3 : ℝ) * 3 = 9
  norm_num

example : (freeHomEquivMap 2 1).symm
    (freeHomEquivMap 2 1 ((freeHomEquivMap 2 1).symm curve))
      (exponential.subst ![mixed]) (WithLp.toLp 2 ![3]) = Real.exp 27 := by
  change Real.exp ((3 : ℝ) * (3 * 3)) = Real.exp 27
  congr 1
  norm_num

example : SmoothOperation.proj 2 1 (WithLp.toLp 2 ![3, 5]) = 5 :=
  SmoothOperation.proj_apply 2 1 _

example : SmoothOperation.tuple ![SmoothOperation.proj 1 0, square]
    (WithLp.toLp 2 ![3]) 1 = 9 := by
  rw [SmoothOperation.tuple_apply]
  change (3 : ℝ) * 3 = 9
  norm_num

example : SmoothOperation.coordinate curve 1 (WithLp.toLp 2 ![3]) = 9 := by
  rw [SmoothOperation.coordinate_apply]
  change (3 : ℝ) * 3 = 9
  norm_num

example : (free 1).eval mixed ![SmoothOperation.proj 1 0, square]
    (WithLp.toLp 2 ![3]) = 27 := by
  rw [free_eval]
  change (3 : ℝ) * (3 * 3) = 27
  norm_num

end MathlibExtTest.Geometry.SyntheticDifferentialGeometry.CInfinityRing.FreeTests
