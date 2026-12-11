/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.TheoryOfComputation.LowIndividualDegreeTest
import Mathlib.Algebra.Field.ZMod

/-!
# The simultaneous low individual degree test on two bits

Tests instantiate the test with the two-element field, two coordinates, and
individual degree at most one, and check each verifier branch on concrete
questions. A two-polynomial tuple reaches diagonal degree two and checks both
coordinates against point answers on the diagonal.
-/

namespace MathlibExtTest.TheoryOfComputation.LowIndividualDegreeTest

open LowIndividualDegreeTestWanted

private def χtest : ZMod 2 → Fin 2 := fun s => if s = 0 then 0 else 1

private def u0 : Fin 2 → ZMod 2 := fun _ => 0

private def u1 : Fin 2 → ZMod 2 := fun _ => 1

private def v0 : Fin 2 → ZMod 2 := fun _ => 1

private noncomputable def gtest : Fin 1 → MvPolynomial (Fin 2) (ZMod 2) :=
  fun _ => MvPolynomial.X (0 : Fin 2)

private def p_axis : Fin 2 → ZMod 2 :=
  linePoint u0 (axisDirection (χtest 0)) 1

private def p_diag : Fin 2 → ZMod 2 :=
  linePoint u0 (diagonalDirection (χtest 1) v0) 1

private def p_off : Fin 2 → ZMod 2 := fun j => if j = 1 then 1 else 0

private def v_zero : Fin 2 → ZMod 2 := fun _ => 0

private theorem hq_test : 2 = 2 ^ 1 := by decide

private theorem ht_test : Odd 1 := by decide

private theorem hcard_test : Fintype.card (ZMod 2) = 2 := ZMod.card 2

private theorem hχ_test :
    ∀ i : Fin 2, (Finset.univ.filter fun s => χtest s = i).card = 2 / 2 := by
  decide

private theorem hdegree_test :
    ∀ (j : Fin 1) (i : Fin 2), (gtest j).degreeOf i ≤ 1 := by
  intro j i
  have hall1 : ∀ j : Fin 1, j = 0 := by decide
  rw [hall1 j]
  simp only [gtest]
  rw [MvPolynomial.degreeOf_X]
  split_ifs with hi
  · exact le_refl 1
  · exact Nat.zero_le 1

private noncomputable def gtuple : Fin 2 → MvPolynomial (Fin 2) (ZMod 2) :=
  fun j => if j = 0 then MvPolynomial.X 0 * MvPolynomial.X 1 else MvPolynomial.X 1

private theorem hdegree_tuple :
    ∀ (j i : Fin 2), (gtuple j).degreeOf i ≤ 1 := by
  intro j i
  have hfin : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases hfin j with rfl | rfl
  · change (MvPolynomial.X 0 * MvPolynomial.X 1 :
      MvPolynomial (Fin 2) (ZMod 2)).degreeOf i ≤ 1
    refine le_trans (MvPolynomial.degreeOf_mul_le i _ _) ?_
    rcases hfin i with rfl | rfl <;> simp [MvPolynomial.degreeOf_X]
  · change (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)).degreeOf i ≤ 1
    rcases hfin i with rfl | rfl <;> simp [MvPolynomial.degreeOf_X]

example : ∃ (Q : Seed (ZMod 2) 2 → Question (ZMod 2) 2 × Question (ZMod 2) 2)
    (V : (x y : Question (ZMod 2) 2) → Answer 1 2 x → Answer 1 2 y → Prop)
    (S : (x : Question (ZMod 2) 2) → Answer 1 2 x),
    uniformProbability (Seed (ZMod 2) 2)
      (fun s => V (Q s).1 (Q s).2 (S (Q s).1) (S (Q s).2)) = 1 ∧
    (S (.diagonal u0 0 v0) 0).val = Polynomial.X ^ 2 ∧
    (S (.diagonal u0 0 v0) 0).val.natDegree = 2 * 1 ∧
    (S (.diagonal u0 0 v0) 1).val = Polynomial.X ∧
    (∀ r : ZMod 2,
      S (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r)) 0 = r ^ 2 ∧
      S (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r)) 1 = r) ∧
    (∀ r : ZMod 2,
      accepts χtest 1 2 (.diagonal u0 0 v0)
        (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r))
        (S (.diagonal u0 0 v0))
        (S (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r)))) ∧
    (∀ r : ZMod 2,
      accepts χtest 1 2 (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r))
        (.diagonal u0 0 v0)
        (S (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r)))
        (S (.diagonal u0 0 v0))) := by
  obtain ⟨Q, V, _, _, _, _, hcomplete⟩ :=
    LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted
      (ZMod 2) 2 1 2 1 2 hq_test ht_test hcard_test (by decide) (le_refl 1)
      (by decide) (dvd_refl 2) χtest hχ_test
  obtain ⟨S, hSpoint, _, hSdiag, hwin⟩ := hcomplete gtuple hdegree_tuple
  have hfirst : (S (.diagonal u0 0 v0) 0).val = Polynomial.X ^ 2 := by
    rw [hSdiag]
    simp [lineRestriction, gtuple, u0, v0, χtest, diagonalDirection, pow_two]
  have hsecond : (S (.diagonal u0 0 v0) 1).val = Polynomial.X := by
    rw [hSdiag]
    simp [lineRestriction, gtuple, u0, v0, χtest, diagonalDirection]
  have hpoints : ∀ r : ZMod 2,
      S (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r)) 0 = r ^ 2 ∧
      S (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r)) 1 = r := by
    intro r
    rw [hSpoint]
    simp [gtuple, linePoint, u0, v0, χtest, diagonalDirection, pow_two]
  have hagree : ∀ r : ZMod 2,
      accepts χtest 1 2 (.diagonal u0 0 v0)
        (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r))
        (S (.diagonal u0 0 v0))
        (S (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r))) := by
    intro r _ j
    change (S (.diagonal u0 0 v0) j).val.eval
        (lineParameter (fun i => linePoint u0 (diagonalDirection (χtest 0) v0) r i - u0 i)
          (diagonalDirection (χtest 0) v0)) =
      S (.point (linePoint u0 (diagonalDirection (χtest 0) v0) r)) j
    have hfin : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
    rcases hfin j with rfl | rfl
    · rw [hfirst, (hpoints r).1]
      simp [lineParameter, linePoint, u0, v0, χtest, diagonalDirection]
    · rw [hsecond, (hpoints r).2]
      simp [lineParameter, linePoint, u0, v0, χtest, diagonalDirection]
  refine ⟨Q, V, S, hwin, hfirst, ?_, hsecond, hpoints, hagree, ?_⟩
  · rw [hfirst, Polynomial.natDegree_X_pow]
  · exact hagree

example : ∃ (Q : Seed (ZMod 2) 2 → Question (ZMod 2) 2 × Question (ZMod 2) 2),
    (∀ a b : Fin 3, uniformProbability (Seed (ZMod 2) 2)
      (fun s => ((Q s).1.kind, (Q s).2.kind) = (a, b)) = (9 : ℝ)⁻¹) := by
  obtain ⟨Q, _, _, hkind, _, _, _⟩ :=
    LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted
      (ZMod 2) 2 1 2 1 1 hq_test ht_test hcard_test (by decide) (le_refl 1)
      (le_refl 1) (dvd_refl 2) χtest hχ_test
  exact ⟨Q, hkind⟩

example : uniformProbability (Seed (ZMod 2) 2)
    (fun s => s.2.1 = u0 ∧ χtest s.2.2.1 = 0 ∧ s.2.2.2 = v0) = (32 : ℝ)⁻¹ := by
  obtain ⟨_, _, _, _, hmass, _, _⟩ :=
    LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted
      (ZMod 2) 2 1 2 1 1 hq_test ht_test hcard_test (by decide) (le_refl 1)
      (le_refl 1) (dvd_refl 2) χtest hχ_test
  have h := hmass u0 0 v0
  norm_num at h
  exact h

example : ∃ S : (x : Question (ZMod 2) 2) → Answer 1 1 x,
    S (.point u1) 0 = 1 := by
  obtain ⟨_, _, _, _, _, _, hcomplete⟩ :=
    LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted
      (ZMod 2) 2 1 2 1 1 hq_test ht_test hcard_test (by decide) (le_refl 1)
      (le_refl 1) (dvd_refl 2) χtest hχ_test
  obtain ⟨S, hSpoint, _, _, _⟩ := hcomplete gtest hdegree_test
  refine ⟨S, ?_⟩
  have h := congrFun (hSpoint u1) 0
  simpa [gtest, u1] using h

example : ∃ S : (x : Question (ZMod 2) 2) → Answer 1 1 x,
    (S (.axis u1 0) 0).val = Polynomial.C 1 + Polynomial.X := by
  obtain ⟨_, _, _, _, _, _, hcomplete⟩ :=
    LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted
      (ZMod 2) 2 1 2 1 1 hq_test ht_test hcard_test (by decide) (le_refl 1)
      (le_refl 1) (dvd_refl 2) χtest hχ_test
  obtain ⟨S, _, hSaxis, _, _⟩ := hcomplete gtest hdegree_test
  refine ⟨S, ?_⟩
  have h := hSaxis u1 0 0
  have hχ0 : χtest 0 = 0 := by simp [χtest]
  have hres : lineRestriction (gtest 0) u1 (axisDirection (χtest 0)) =
      Polynomial.C (u1 0) + Polynomial.C ((axisDirection (χtest 0)) 0) * Polynomial.X := by
    simp [lineRestriction, gtest]
  have hdir : (axisDirection (χtest 0)) 0 = (1 : ZMod 2) := by
    simp [χtest, axisDirection]
  rw [h, hres, hdir]
  have hu1 : u1 0 = (1 : ZMod 2) := rfl
  rw [hu1]
  simp

example : ∃ S : (x : Question (ZMod 2) 2) → Answer 1 1 x,
    (S (.diagonal u1 1 v0) 0).val = Polynomial.C 1 := by
  obtain ⟨_, _, _, _, _, _, hcomplete⟩ :=
    LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted
      (ZMod 2) 2 1 2 1 1 hq_test ht_test hcard_test (by decide) (le_refl 1)
      (le_refl 1) (dvd_refl 2) χtest hχ_test
  obtain ⟨S, _, _, hSdiag, _⟩ := hcomplete gtest hdegree_test
  refine ⟨S, ?_⟩
  have h := hSdiag u1 1 v0 0
  have hres : lineRestriction (gtest 0) u1 (diagonalDirection (χtest 1) v0) =
      Polynomial.C (u1 0) +
        Polynomial.C ((diagonalDirection (χtest 1) v0) 0) * Polynomial.X := by
    simp [lineRestriction, gtest]
  have hdir : (diagonalDirection (χtest 1) v0) 0 = (0 : ZMod 2) := by
    simp [χtest, diagonalDirection, show (1 : ZMod 2) ≠ 0 by decide,
      show (0 : Fin 2) < 1 by decide]
  rw [h, hres, hdir]
  have hu1 : u1 0 = (1 : ZMod 2) := rfl
  rw [hu1]
  simp

example (A : Answer 1 1 (.point u0)) :
    accepts χtest 1 1 (.point u0) (.point u0) A A := rfl

example : ¬ accepts χtest 1 1 (.point u0) (.point u0)
    (fun _ => (0 : ZMod 2)) (fun _ => 1) := by
  intro h
  have h' : (fun _ : Fin 1 => (0 : ZMod 2)) = (fun _ => 1) := h
  have h2 := congrFun h' 0
  exact absurd h2 (by decide)

example (A : Answer 1 1 (.axis u0 0))
    (B : Answer 1 1 (.diagonal u1 1 v0)) :
    accepts χtest 1 1 (.axis u0 0) (.diagonal u1 1 v0) A B := trivial

example (A : Answer 1 1 (.diagonal u1 1 v0))
    (B : Answer 1 1 (.axis u0 0)) :
    accepts χtest 1 1 (.diagonal u1 1 v0) (.axis u0 0) A B := trivial

example (A : Answer 1 1 (.axis u0 0)) :
    accepts χtest 1 1 (.axis u0 0) (.axis u0 0) A A := rfl

example (A : Answer 1 1 (.diagonal u0 1 v0)) :
    accepts χtest 1 1 (.diagonal u0 1 v0) (.diagonal u0 1 v0) A A := rfl

example : accepts χtest 1 1 (.point p_axis) (.axis u0 0)
    (fun _ => (0 : ZMod 2))
    (fun _ => ⟨Polynomial.C 0, by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1⟩) := by
  intro _ j
  simp

example : accepts χtest 1 1 (.point p_diag) (.diagonal u0 1 v0)
    (fun _ => (0 : ZMod 2))
    (fun _ => ⟨Polynomial.C 0, by rw [Polynomial.natDegree_C]; exact Nat.zero_le _⟩) := by
  intro _ j
  simp

example : ∃ (Q : Seed (ZMod 2) 2 → Question (ZMod 2) 2 × Question (ZMod 2) 2)
    (V : (x y : Question (ZMod 2) 2) → Answer 1 1 x → Answer 1 1 y → Prop)
    (S : (x : Question (ZMod 2) 2) → Answer 1 1 x),
    uniformProbability (Seed (ZMod 2) 2)
      (fun s => V (Q s).1 (Q s).2 (S (Q s).1) (S (Q s).2)) = 1 := by
  obtain ⟨Q, V, _, _, _, _, hcomplete⟩ :=
    LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted
      (ZMod 2) 2 1 2 1 1 hq_test ht_test hcard_test (by decide) (le_refl 1)
      (le_refl 1) (dvd_refl 2) χtest hχ_test
  obtain ⟨S, _, _, _, hwin⟩ := hcomplete gtest hdegree_test
  exact ⟨Q, V, S, hwin⟩

example : ∃ V : (x y : Question (ZMod 2) 2) → Answer 1 1 x → Answer 1 1 y → Prop,
    V (.point u0) (.point u0) (fun _ => (0 : ZMod 2)) (fun _ => 0) := by
  obtain ⟨_, V, _, _, _, hV, _⟩ :=
    LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted
      (ZMod 2) 2 1 2 1 1 hq_test ht_test hcard_test (by decide) (le_refl 1)
      (le_refl 1) (dvd_refl 2) χtest hχ_test
  exact ⟨V, (hV _ _ _ _).mpr rfl⟩

example : ∃ V : (x y : Question (ZMod 2) 2) → Answer 1 1 x → Answer 1 1 y → Prop,
    ¬ V (.point u0) (.point u0) (fun _ => (0 : ZMod 2)) (fun _ => 1) := by
  obtain ⟨_, V, _, _, _, hV, _⟩ :=
    LowIndividualDegreeTestWanted.simultaneous_low_individual_degree_test_wanted
      (ZMod 2) 2 1 2 1 1 hq_test ht_test hcard_test (by decide) (le_refl 1)
      (le_refl 1) (dvd_refl 2) χtest hχ_test
  refine ⟨V, fun hv => ?_⟩
  have h' : (fun _ : Fin 1 => (0 : ZMod 2)) = (fun _ => 1) := (hV _ _ _ _).mp hv
  have h2 := congrFun h' 0
  exact absurd h2 (by decide)

example : ∃ r : ZMod 2, p_axis = linePoint u0 (axisDirection (χtest 0)) r :=
  ⟨1, rfl⟩

example : p_axis 0 = 1 := by decide

example : p_axis 1 = 0 := by decide

example : accepts χtest 1 1 (.axis u0 0) (.point p_axis)
    (fun _ => ⟨Polynomial.C 0, by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1⟩)
    (fun _ => (0 : ZMod 2)) := by
  intro _ j
  simp

example : ∃ r : ZMod 2, p_diag = linePoint u0 (diagonalDirection (χtest 1) v0) r :=
  ⟨1, rfl⟩

example : p_diag 0 = 0 := by decide

example : p_diag 1 = 1 := by decide

example : accepts χtest 1 1 (.diagonal u0 1 v0) (.point p_diag)
    (fun _ => ⟨Polynomial.C 0, by rw [Polynomial.natDegree_C]; exact Nat.zero_le _⟩)
    (fun _ => (0 : ZMod 2)) := by
  intro _ j
  simp

example : ∃ r : ZMod 2, u0 = linePoint u0 (diagonalDirection (χtest 0) v_zero) r :=
  ⟨0, by funext j; simp [linePoint]⟩

example : accepts χtest 1 1 (.diagonal u0 0 v_zero) (.point u0)
    (fun _ => ⟨Polynomial.C 0, by rw [Polynomial.natDegree_C]; exact Nat.zero_le _⟩)
    (fun _ => (0 : ZMod 2)) := by
  intro _ j
  simp

example (A : Answer 1 1 (.axis u0 0)) (B : Answer 1 1 (.point p_off)) :
    accepts χtest 1 1 (.axis u0 0) (.point p_off) A B := by
  intro hmem
  have hnot : ¬ ∃ r : ZMod 2, p_off = linePoint u0 (axisDirection (χtest 0)) r := by
    decide
  exact absurd hmem hnot

example : (axisDirection (χtest 0)) 0 = (1 : ZMod 2) := by decide

example : (axisDirection (χtest 0)) 1 = (0 : ZMod 2) := by decide

example : (diagonalDirection (χtest 1) v0) 0 = (0 : ZMod 2) := by decide

example : (diagonalDirection (χtest 1) v0) 1 = (1 : ZMod 2) := by decide

example : (lineRestriction (MvPolynomial.X (0 : Fin 2)) u1 (axisDirection 0)).eval 1 =
    u1 0 + 1 * (axisDirection (0 : Fin 2)) 0 := by
  simp [lineRestriction]

end MathlibExtTest.TheoryOfComputation.LowIndividualDegreeTest
