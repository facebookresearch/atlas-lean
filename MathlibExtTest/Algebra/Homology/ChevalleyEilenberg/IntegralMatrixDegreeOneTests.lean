/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyDegreeOneDesc
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-!
# Integral matrix Lie-map clients of actual degree-one CE homology

The two-by-two integral matrix Lie algebra has a nonzero commutator.
Its actual CE degree-one class is zero, while the diagonal matrix with
trace one has a nonzero class. The native bracket-annihilating trace
descent proves that nonzero value. The actual Lie-map homology action
of trace agrees with its action on these matrix representatives.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits ChevalleyEilenberg

namespace IntegralMatrixDegreeOneTests

private abbrev L := Matrix (Fin 2) (Fin 2) ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
local instance : LieRing ℤ := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ ℤ := LieAlgebra.ofAssociativeAlgebra
private abbrev C := (canonicalChainData ℤ L).complex

private def traceLinear : L →ₗ[ℤ] ℤ := Matrix.traceLinearMap (Fin 2) ℤ ℤ

private theorem trace_bracket (a b : L) : traceLinear ⁅a, b⁆ = 0 := by
  change Matrix.trace (a * b - b * a) = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

private def traceLie : L →ₗ⁅ℤ⁆ ℤ where
  toLinearMap := traceLinear
  map_lie' a b := by
    rw [trace_bracket, LieRing.of_associative_ring_bracket, mul_comm, sub_self]

private def traceClass : C.homology 1 ⟶ ModuleCat.of ℤ ℤ :=
  HomologyOne.desc ℤ L (ModuleCat.of ℤ ℤ) traceLinear trace_bracket

private def e11 : L := Matrix.single 0 0 1
private def e12 : L := Matrix.single 0 1 1
private def e21 : L := Matrix.single 1 0 1

private theorem trace_e11 : traceLinear e11 = 1 := by
  norm_num [traceLinear, Matrix.trace, e11, Matrix.single, Fin.sum_univ_two]

private theorem traceClass_e11 : traceClass (HomologyOne.classOf ℤ L e11) = 1 := by
  rw [HomologyOne.desc_classOf, trace_e11]

private theorem matrix_bracket_ne_zero : ⁅e12, e21⁆ ≠ 0 := by
  intro h
  have h00 := congrArg (fun a : L => a 0 0) h
  norm_num [LieRing.of_associative_ring_bracket, e12, e21, Matrix.mul_apply,
    Matrix.single, Fin.sum_univ_two] at h00

example : ⁅e12, e21⁆ ≠ 0 := matrix_bracket_ne_zero

example : HomologyOne.classOf ℤ L ⁅e12, e21⁆ = 0 := HomologyOne.classOf_lie ℤ L e12 e21

example : traceClass (HomologyOne.classOf ℤ L e11) = 1 := traceClass_e11

example : HomologyOne.classOf ℤ L e11 ≠ 0 := by
  intro h
  have ht := congrArg traceClass h
  rw [traceClass_e11, map_zero] at ht
  norm_num at ht

example : HomologicalComplex.homologyMap (nativeComplexMap ℤ L traceLie) 1
    (HomologyOne.classOf ℤ L e11) = HomologyOne.classOf ℤ ℤ 1 := by
  rw [HomologyOne.classOf_naturality]
  change HomologyOne.classOf ℤ ℤ (traceLinear e11) = _
  rw [trace_e11]

example : traceClass (HomologyOne.classOf ℤ L ⁅e12, e21⁆) = 0 := by
  rw [HomologyOne.classOf_lie, map_zero]

end IntegralMatrixDegreeOneTests
