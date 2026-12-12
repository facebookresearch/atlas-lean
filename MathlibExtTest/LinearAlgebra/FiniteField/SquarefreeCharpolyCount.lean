/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.FiniteField.SquarefreeCharpolyCount
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum

open Polynomial UniqueFactorizationMonoid Matrix
open scoped Polynomial

namespace SquarefreeCharpolyTest

open scoped Classical in
private lemma factors_of_monic_irreducible {K : Type*} [Field K] {p : K[X]} (hm : p.Monic)
    (hi : Irreducible p) : primeFactors p = {p} := by
  rw [primeFactors, normalizedFactors_irreducible hi, hm.normalize_eq_self]
  simp only [Multiset.toFinset_singleton]

-- Degree zero: both the general linear group and the empty matrix fiber have order one.
example (K : Type*) [Field K] [Fintype K] :
    Nat.card {A : Matrix (Fin 0) (Fin 0) K // A.charpoly = 1} = 1 := by
  classical
  rw [natCard_charpoly_eq_of_squarefree 1 monic_one squarefree_one (by simp), card_GL_field]
  simp

-- A single irreducible quadratic over the binary field gives two matrices, not six.
private lemma binary_quadratic_count (f : (ZMod 2)[X]) (hm : f.Monic) (hi : Irreducible f)
    (hn : f.natDegree = 2) :
    Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // A.charpoly = f} = 2 := by
  classical
  rw [natCard_charpoly_eq_of_squarefree f hm hi.squarefree hn, card_GL_field,
    factors_of_monic_irreducible hm hi, Finset.prod_singleton, hn]
  norm_num [Fin.prod_univ_two, ZMod.card]

private noncomputable abbrev binaryQuadratic : (ZMod 2)[X] := X ^ 2 + (X + 1)

example : Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 2) // A.charpoly = binaryQuadratic} = 2 := by
  have hm : binaryQuadratic.Monic := monic_X_pow_add (by compute_degree!)
  have hd : binaryQuadratic.natDegree = 2 := by unfold binaryQuadratic; compute_degree!
  apply binary_quadratic_count _ hm _ hd
  apply irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide)
  simp only [IsRoot.def, binaryQuadratic, eval_add, eval_pow, eval_X, eval_one]
  decide +kernel

-- A singular squarefree polynomial over the ternary field: X and X−1 each contribute 3−1.
private noncomputable abbrev L (K : Type*) [Field K] : K[X] := X - C 1

open scoped Classical in
private lemma singular_split_count (K : Type*) [Field K] [Fintype K] :
    Nat.card {A : Matrix (Fin 2) (Fin 2) K // A.charpoly = X * L K} =
      Nat.card (GeneralLinearGroup (Fin 2) K) / ((Fintype.card K - 1) * (Fintype.card K - 1)) := by
  classical
  have hm : (L K).Monic := monic_X_sub_C _
  have hi : Irreducible (L K) := irreducible_X_sub_C _
  have hx : Irreducible (X : K[X]) := irreducible_X
  have hcop : IsRelPrime (X : K[X]) (L K) := by
    apply IsCoprime.isRelPrime
    simpa [L] using isCoprime_X_sub_C_of_isUnit_sub (a := (0 : K)) (b := 1) (by simp)
  have hs := squarefree_mul_iff.mpr ⟨hcop, hx.squarefree, hi.squarefree⟩
  have hn : (L K).natDegree = 1 := natDegree_X_sub_C _
  have hne : (X : K[X]) ≠ L K := fun h => by
    have hh := congrArg (eval 0) h; simp [L] at hh
  have hd : (X * L K).natDegree = 2 := by rw [natDegree_X_mul hi.ne_zero, hn]
  rw [natCard_charpoly_eq_of_squarefree _ (monic_X.mul hm) hs hd,
    primeFactors_mul_eq_union hx.ne_zero hi.ne_zero,
    factors_of_monic_irreducible monic_X hx, factors_of_monic_irreducible hm hi]
  simp [hne, hn]

example : Nat.card {A : Matrix (Fin 2) (Fin 2) (ZMod 3) // A.charpoly = X * L (ZMod 3)} =
    12 := by
  rw [singular_split_count, card_GL_field]
  norm_num [Fin.prod_univ_two, ZMod.card]

-- Independent kernel enumeration of all binary 2-by-2 matrices. The characteristic polynomial
-- is X² + X + 1 precisely when the trace and determinant are both one.
private abbrev BinarySquare := Matrix (Fin 2) (Fin 2) (ZMod 2)

example : (Finset.univ.filter fun A : BinarySquare =>
    A 0 0 + A 1 1 = 1 ∧ A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1).card = 2 := by decide +kernel

end SquarefreeCharpolyTest
