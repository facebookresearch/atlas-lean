/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicTopology.CosimplicialObject.BasedPairwiseNeighbourCochain
import Mathlib.Algebra.DualNumber
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests of the signed coordinate differential and its simplex substitutions. -/

noncomputable section

open CategoryTheory

namespace PairwiseNeighbour

private abbrev lineComplex := rawCochains ℤ (Fin 1)
private abbrev displacement : CoordinateRing ℤ 1 (Fin 1) := coord ℤ 0 0
private abbrev triangleCoord (block : Fin 2) : CoordinateRing ℤ 2 (Fin 1) := coord ℤ block 0

private lemma face₀ : cofaceSubstitution ℤ (Fin 1) (n := 1) 0 displacement =
    triangleCoord 1 - triangleCoord 0 := by
  rw [cofaceSubstitution_coord]
  rfl

private lemma face₁ : cofaceSubstitution ℤ (Fin 1) (n := 1) 1 displacement = triangleCoord 1 := by
  rw [cofaceSubstitution_coord]
  exact sub_zero _

private lemma face₂ : cofaceSubstitution ℤ (Fin 1) (n := 1) 2 displacement = triangleCoord 0 := by
  rw [cofaceSubstitution_coord]
  exact sub_zero _

-- Polynomial representatives use the same rebasing, here before scaling by a constant.
example : cofaceSubstitution ℤ (Fin 1) (n := 1) 0
    (Ideal.Quotient.mkₐ ℤ (relationIdeal ℤ 1 (Fin 1))
      (MvPolynomial.C 2 * MvPolynomial.X (0, 0))) =
    (2 : CoordinateRing ℤ 2 (Fin 1)) * (triangleCoord 1 - triangleCoord 0) := by
  rw [cofaceSubstitution_mk, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  norm_num
  rfl

-- The first face rebases, the middle face has a minus sign, and all three terms cancel.
example : lineComplex.d 1 2 displacement = 0 := by
  rw [raw_d_apply, Fin.sum_univ_three, face₀, face₁, face₂]
  norm_num
  abel

private lemma dOne : lineComplex.d 1 2 (1 : CoordinateRing ℤ 1 (Fin 1)) =
    (1 : CoordinateRing ℤ 2 (Fin 1)) := by
  rw [raw_d_apply, Fin.sum_univ_three]
  norm_num
  rfl

-- In positive degree the raw differential is not the zero map: 1 − 1 + 1 is 1.
example : lineComplex.d 1 2 (1 : CoordinateRing ℤ 1 (Fin 1)) ≠ 0 := by
  rw [dOne]
  have hp : IsBasedPairwise (fun _ : Fin 3 ↦ fun _ : Fin 1 ↦ (0 : ℤ)) :=
    ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ by simp⟩
  intro h
  let evaluation := lift (R := ℤ) hp
  have hz := congrArg (fun x : CoordinateRing ℤ 2 (Fin 1) ↦ evaluation x) h
  exact one_ne_zero ((map_one evaluation).symm.trans (hz.trans (map_zero evaluation)))

-- The positive-degree composite also vanishes on the same cochain with nonzero first differential.
example : lineComplex.d 2 3 (lineComplex.d 1 2 (1 : CoordinateRing ℤ 1 (Fin 1))) = 0 :=
  congrArg (fun f : lineComplex.X 1 ⟶ lineComplex.X 3 ↦ f (1 : CoordinateRing ℤ 1 (Fin 1)))
    (HomologicalComplex.d_comp_d lineComplex 1 2 3)

-- The actual degree-one codegeneracy kills a nonzero displacement, unlike the constant cochain.
example : codegeneracySubstitution ℤ (Fin 1) (n := 0) 0 displacement = 0 := by
  rw [codegeneracySubstitution_coord]
  exact sub_self _

example : codegeneracySubstitution ℤ (Fin 1) (n := 0) 0 (1 : CoordinateRing ℤ 1 (Fin 1)) = 1 :=
  map_one _

private def testEdge : Fin 2 → Fin 1 → DualNumber ℤ := fun vert _ ↦ ![0, DualNumber.eps] vert

private lemma testEdge_based : IsBasedPairwise testEdge := by
  refine isBasedPairwise_iff.mpr ⟨by simp [testEdge], ?_, ?_⟩
  · intro b i j
    fin_cases b
    simp [testEdge]
  · intro b c h
    have he : b = c := Subsingleton.elim _ _
    subst c
    exact (lt_irrefl _ h).elim

example : displacement ≠ 0 := by
  intro h
  have hε := DFunLike.congr_arg (lift (R := ℤ) testEdge_based) h
  rw [lift_coord, map_zero] at hε
  have hz := congrArg TrivSqZeroExt.snd hε
  norm_num [testEdge] at hz

private def testTriangle (v : Fin 3) (j : Fin 1) : DualNumber ℤ :=
  testEdge (![0, 1, 0] v) j

private lemma testTriangle_based : IsBasedPairwise testTriangle :=
  ⟨fun _ ↦ rfl, fun _ _ _ _ ↦ testEdge_based.difference_mul _ _ _ _⟩

private abbrev affineEdgeCochain : CoordinateRing ℤ 1 (Fin 1) := 1 + displacement

private lemma affineFaceValue (i : Fin 3) :
    lift (R := ℤ) (testTriangle_based.rebase i.succAbove) affineEdgeCochain =
      ![1 - DualNumber.eps, 1, 1 + DualNumber.eps] i := by
  rw [map_add, map_one, lift_coord]
  fin_cases i
  · change (1 : DualNumber ℤ) + (0 - DualNumber.eps) = 1 - DualNumber.eps
    simp [sub_eq_add_neg]
  · change (1 : DualNumber ℤ) + (0 - 0) = 1
    simp
  · change (1 : DualNumber ℤ) + (DualNumber.eps - 0) = 1 + DualNumber.eps
    simp

private abbrev signedTriangleEval : DualNumber ℤ :=
  ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
    lift (R := ℤ) (testTriangle_based.rebase i.succAbove) affineEdgeCochain

-- On (0, ε, 0) the zero-dropping face gives 1 − ε, not 1.
example : lift (R := ℤ) testTriangle_based (lineComplex.d 1 2 affineEdgeCochain) = 1 ∧
    signedTriangleEval = 1 := by
  have hsum : signedTriangleEval = 1 := by
    simp only [signedTriangleEval, Fin.sum_univ_three, affineFaceValue]
    norm_num
  exact ⟨(lift_raw_d ℤ (Fin 1) testTriangle_based affineEdgeCochain).trans hsum, hsum⟩

private def labelToSecond (_ : Fin 1) : Fin 2 := 1

-- Relabeling is the degree map of the cochain morphism, not a separate substitution used only here.
example : (relabelRawCochains ℤ labelToSecond).f 1 displacement =
    (coord ℤ 0 1 : CoordinateRing ℤ 1 (Fin 2)) := by
  rw [relabelRawCochains_f_apply, relabel_coord]
  rfl

example : (rawCochains ℤ (Fin 2)).d 1 2 ((relabelRawCochains ℤ labelToSecond).f 1 displacement) =
    (relabelRawCochains ℤ labelToSecond).f 2 (lineComplex.d 1 2 displacement) :=
  congrArg (fun f : lineComplex.X 1 ⟶ (rawCochains ℤ (Fin 2)).X 2 ↦ f displacement)
    ((relabelRawCochains ℤ labelToSecond).comm 1 2)

end PairwiseNeighbour
