/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA38552.Statement
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Algebra.Polynomial.SpecificDegree


@[expose] public section

open OpenConjectures.NumberTheory.OeisA38552

example : Squarefree (1 : ℕ) := squarefree_one
example : ¬ Squarefree (0 : ℕ) := not_squarefree_zero
example : ¬ Squarefree (4 : ℕ) := by
  intro h
  have hu : IsUnit (2 : ℕ) := h 2 (by decide)
  norm_num at hu
example (n k : ℕ) (h : IsGreatestSquarefreeClassParameter n k) : Squarefree k := by
  have maximum : IsGreatest {m : ℕ | Squarefree m ∧ HasImaginaryQuadraticClassNumber m n} k := h
  exact maximum.1.1
example (h : maximal_even_discriminant_below_maximal_odd) (n k k' : ℕ) (hn : Even n)
    (ho : IsGreatest {m : ℕ | Odd m ∧ m ∈ negativeFundamentalClassParameters n} k)
    (he : IsGreatest {m : ℕ | Even m ∧ m ∈ negativeFundamentalClassParameters n} k') : k' < k := by
  have source_claim : ∀ n k k' : ℕ, Even n →
      IsGreatest {m : ℕ | Odd m ∧ m ∈ negativeFundamentalClassParameters n} k →
      IsGreatest {m : ℕ | Even m ∧ m ∈ negativeFundamentalClassParameters n} k' → k' < k := h
  exact source_claim n k k' hn ho he

-- Fixed mathematical contracts: domains and assertions stay fixed across controls.
-- These are checks of the written clauses, not proofs of the unproved targets.

example (h : maximal_squarefree_class_number_is_maximal_discriminant) :
    (∀ n k : ℕ, IsGreatestSquarefreeClassParameter n k →
    IsGreatest (negativeFundamentalClassParameters n) k) := by
  exact h

example (h :
    (∀ n k : ℕ, IsGreatestSquarefreeClassParameter n k →
    IsGreatest (negativeFundamentalClassParameters n) k)) :
      maximal_squarefree_class_number_is_maximal_discriminant := by
  exact h

example (h : maximal_even_discriminant_below_maximal_odd) :
    (∀ n k k' : ℕ, Even n →
    IsGreatest {m : ℕ | Odd m ∧ m ∈ negativeFundamentalClassParameters n} k →
    IsGreatest {m : ℕ | Even m ∧ m ∈ negativeFundamentalClassParameters n} k' → k' < k) := by
  exact h

example (h :
    (∀ n k k' : ℕ, Even n →
    IsGreatest {m : ℕ | Odd m ∧ m ∈ negativeFundamentalClassParameters n} k →
    IsGreatest {m : ℕ | Even m ∧ m ∈ negativeFundamentalClassParameters n} k' → k' < k)) :
      maximal_even_discriminant_below_maximal_odd := by
  exact h

-- Negative discriminant boundary; positive 3 has the wrong residue for this branch.
example : MetaMathlibExt.IsFundamentalDiscriminant (-3) := by
  left
  exact ⟨(Int.squarefree_natAbs (n := (-3))).mp Nat.prime_three.squarefree, by decide⟩
example : ¬ MetaMathlibExt.IsFundamentalDiscriminant 0 := by
  rintro (⟨h, _⟩ | ⟨m, hm, hs, _⟩)
  · exact not_squarefree_zero h
  · have hzero : m = 0 := by omega
    exact not_squarefree_zero (hzero ▸ hs)

-- Fixed provider meaning, including the sign and class-number construction.
example (n m : ℕ) : m ∈ negativeFundamentalClassParameters n ↔
    MetaMathlibExt.IsFundamentalDiscriminant (-m : ℤ) ∧
      adjoinRootClassNumberOrZero (-m : ℤ) = n := Iff.rfl
example (n k : ℕ) : IsGreatestSquarefreeClassParameter n k ↔
    IsGreatest {m : ℕ | Squarefree m ∧ HasImaginaryQuadraticClassNumber m n} k := Iff.rfl
example (k n : ℕ) (h : HasImaginaryQuadraticClassNumber k n) :
    ∃ hi : Irreducible (Polynomial.X ^ 2 + Polynomial.C (k : ℚ)),
      haveI := Fact.mk hi
      NumberField.classNumber (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (k : ℚ))) = n := by
  exact h

-- A genuine imaginary quadratic field supplies a nonempty class-number parameter set.
theorem imaginary_quadratic_three_polynomial_irreducible :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C (3 : ℚ)) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · norm_num
  · intro x hx
    have hz : x ^ 2 + 3 = 0 := by simpa [Polynomial.IsRoot] using hx
    nlinarith [sq_nonneg x]

example : ∃ n : ℕ, ( {m : ℕ | Squarefree m ∧ HasImaginaryQuadraticClassNumber m n} ).Nonempty := by
  let _ := Fact.mk imaginary_quadratic_three_polynomial_irreducible
  refine ⟨NumberField.classNumber (AdjoinRoot (Polynomial.X ^ 2 + Polynomial.C (3 : ℚ))), 3,
    Nat.prime_three.squarefree, ?_⟩
  exact ⟨imaginary_quadratic_three_polynomial_irreducible, rfl⟩
example : ∃ n : ℕ, (negativeFundamentalClassParameters n).Nonempty := by
  refine ⟨adjoinRootClassNumberOrZero (-3), 3, ?_, rfl⟩
  exact Or.inl ⟨(Int.squarefree_natAbs (n := (-3))).mp Nat.prime_three.squarefree, by decide⟩

-- Exact canonical API meaning, including a noncomputable field class number.
example (d : ℤ) (h : Irreducible (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) :
    let _ := Fact.mk h
    adjoinRootClassNumberOrZero d =
      NumberField.classNumber (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (d : ℚ))) := by
  classical
  dsimp only
  unfold adjoinRootClassNumberOrZero
  split
  · rfl
  · contradiction
