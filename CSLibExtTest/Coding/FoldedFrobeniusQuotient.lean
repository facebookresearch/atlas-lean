/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.FoldedFrobeniusQuotient
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

open Polynomial AdjoinRoot Cslib.CodingTheory.FoldedFrobenius

namespace CSLibExtTest.Coding.FoldedFrobeniusQuotient

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := ZMod 5

private lemma primitive_two : IsPrimitiveRoot (2 : F) (Fintype.card F - 1) := by
  rw [ZMod.card]
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide)
  intro l hl hb
  change l < 4 at hb
  interval_cases l <;> decide

/-- **The quartic folding modulus over five elements.** For multiplier two, $X^4-2$ is
irreducible over $\mathbb F_5$ and the quotient has 625 elements. The polynomials $2X$ and
$X^5$ are unequal, yet their residues coincide. At multiplier one the quartic $X^4-1$ is
reducible over the same field.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§17.5, Exercise 17.1, p. 366, displays a congruence rather than a polynomial identity. This
GF(5) test is supplied here: 2X and X⁵ coincide only modulo X⁴−2, the quotient has 625 elements,
and X⁴−1 for multiplier one is reducible. -/
public theorem quartic_example :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let H : (ZMod 5)[X] := X ^ 4 - C 2
    Irreducible H ∧ Nat.card (AdjoinRoot H) = 625 ∧
      (C 2 * X : (ZMod 5)[X]) ≠ X ^ 5 ∧ mk H (C 2 * X) = mk H (X ^ 5) ∧
      ¬Irreducible (X ^ 4 - C (1 : ZMod 5)) := by
  intro _ H
  have hp := primitive_modulus primitive_two
  have hH : modulus (2 : F) = H := by simp only [modulus, ZMod.card]; rfl
  refine ⟨hH ▸ hp.1, ?_, ?_, ?_, ?_⟩
  · simpa only [hH, ZMod.card, show (5 : ℕ) ^ (5 - 1) = 625 by decide] using hp.2.2
  · intro he
    have hh := congrArg natDegree he
    rw [natDegree_C_mul_X _ (by decide), natDegree_X_pow] at hh
    omega
  · apply mk_eq_mk.mpr
    rw [← hH]
    simpa only [ZMod.card, pow_one, X_comp] using (shift_congr (2 : F) X 1).2
  · intro h
    have hd : X - C (1 : F) ∣ X ^ 4 - C 1 := dvd_iff_isRoot.mpr (by simp [IsRoot.def])
    have he := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated
      ((irreducible_X_sub_C (1 : F)).associated_of_dvd h hd))
    rw [natDegree_X_sub_C, natDegree_X_pow_sub_C] at he
    omega

-- All five constant messages satisfy f(2X)−f(X)=0. The root-count bound with two shifts
-- permits five, and rules out adding a sixth distinct degree-below-four candidate.
example (S : Finset F[X]) (hd : ∀ f ∈ S, f.degree < (4 : ℕ))
    (h : ∀ f ∈ S, modulus (2 : F) ∣ f.comp (C 2 * X) - f) : S.card ≤ 5 := by
  let A : Fin 2 → F[X] := ![-1, 1]
  have hA : ∃ i, ¬modulus (2 : F) ∣ A i := by
    refine ⟨1, ?_⟩
    change ¬modulus (2 : F) ∣ 1
    intro he
    have hh := natDegree_le_of_dvd he one_ne_zero
    simp only [modulus, natDegree_X_pow_sub_C, ZMod.card, natDegree_one] at hh
    omega
  have hh := list_bound primitive_two A 0 hA S (by simpa only [ZMod.card] using hd) (by
    intro f hf
    simpa [A, Fin.sum_univ_two, sub_eq_add_neg, add_comm] using h f hf)
  simpa only [ZMod.card, show 2 - 1 = 1 by decide, pow_one] using hh

end CSLibExtTest.Coding.FoldedFrobeniusQuotient
