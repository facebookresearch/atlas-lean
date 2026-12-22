/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SylvesterInvariantFactors
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Module LinearMap Polynomial
open MathlibExt.LinearAlgebra.InvariantFactors

-- In the centralizer, each invariant factor contributes at least its own degree from pairing
-- with itself. This exercises existence of presentations without taking a basis as input.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : End K V) : finrank K V ≤ finrank K (ker (compRight K A - lcomp K V A)) := by
  classical
  obtain ⟨k, f, _, hf, _, _, ⟨e⟩⟩ := exists_monic_invariantFactors_aeval' A
  let Q i := K[X] ⧸ Ideal.span ({f i} : Set K[X])
  have (i : Fin k) : FiniteDimensional K (Q i) := (AdjoinRoot.powerBasis (hf i)).finite
  have hdim : finrank K V = ∑ i, (f i).natDegree := calc
    _ = finrank K ((i : Fin k) → Q i) := ((AEval'.of A).trans (e.restrictScalars K)).finrank_eq
    _ = _ := by
      rw [Module.finrank_pi_fintype]
      exact Finset.sum_congr rfl fun _ _ => finrank_quotient_span_eq_natDegree
  rw [hdim, End.finrank_sylvesterKer_eq_sum_natDegree_gcd A A f f hf hf e e]
  apply Finset.sum_le_sum; intro j _
  simpa only [EuclideanDomain.gcd_self] using
    (Finset.single_le_sum (f := fun i => (EuclideanDomain.gcd (f i) (f j)).natDegree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

namespace SylvesterNonsplitTest

noncomputable section

private def p : ℚ[X] := X ^ 2 + 1

private lemma degree_p : p.natDegree = 2 := by
  simpa only [p, map_one] using (natDegree_X_pow_add_C (R := ℚ) (n := 2) (r := 1))

private lemma p_not_isRoot (x : ℚ) : ¬ p.IsRoot x := by
  simp only [IsRoot, p, eval_add, eval_pow, eval_X, eval_one]
  nlinarith [sq_nonneg x]

private lemma irreducible_p : Irreducible p :=
  irreducible_of_degree_le_three_of_not_isRoot (by simp [degree_p]) p_not_isRoot

private def f : Fin 2 → ℚ[X] := ![p, p ^ 2]
private def g : Fin 1 → ℚ[X] := fun _ => p ^ 2

private abbrev Space {k : ℕ} (s : Fin k → ℚ[X]) := ∀ i, ℚ[X] ⧸ Ideal.span ({s i} : Set ℚ[X])

private def mulX {k : ℕ} (s : Fin k → ℚ[X]) : Module.End ℚ (Space s) :=
  Algebra.lsmul ℚ ℚ (Space s) (X : ℚ[X])

private def presentation {k : ℕ} (s : Fin k → ℚ[X]) :
    Module.AEval' (mulX s) ≃ₗ[ℚ[X]] Space s :=
  LinearEquiv.ofAEval (mulX s) (LinearEquiv.refl ℚ (Space s)) (fun _ => rfl)

private lemma hf (i : Fin 2) : f i ≠ 0 := by
  fin_cases i
  · exact irreducible_p.ne_zero
  · exact pow_ne_zero 2 irreducible_p.ne_zero

private lemma hg (j : Fin 1) : g j ≠ 0 := pow_ne_zero 2 irreducible_p.ne_zero

example : Module.finrank ℚ (Space f) = 6 ∧ Module.finrank ℚ (Space g) = 4 := by
  have dim {k : ℕ} (s : Fin k → ℚ[X]) (hs : ∀ i, s i ≠ 0) :
      Module.finrank ℚ (Space s) = ∑ i, (s i).natDegree := by
    have (i : Fin k) : FiniteDimensional ℚ (ℚ[X] ⧸ Ideal.span ({s i} : Set ℚ[X])) :=
      Module.Finite.of_basis (AdjoinRoot.powerBasisAux (hs i))
    simp only [Space, Module.finrank_pi_fintype, finrank_quotient_span_eq_natDegree]
  rw [dim f hf, dim g hg, Fin.sum_univ_two, Fin.sum_univ_one]
  change p.natDegree + (p ^ 2).natDegree = 6 ∧ (p ^ 2).natDegree = 4
  norm_num [natDegree_pow, degree_p]

private def sylvester {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (A : Module.End ℚ V) (B : Module.End ℚ W) : Module.End ℚ (W →ₗ[ℚ] V) :=
  LinearMap.compRight ℚ A - LinearMap.lcomp ℚ V B

-- Only common irreducible powers contribute: degrees 2 and 4, not two rational eigenvalues.
example :
    Module.finrank ℚ (LinearMap.ker (sylvester (mulX f) (mulX g))) = 6 := by
  rw [sylvester, End.finrank_sylvesterKer_eq_sum_natDegree_gcd (mulX f) (mulX g) f g hf hg
    (presentation f) (presentation g),
    Fin.sum_univ_one, Fin.sum_univ_two]
  change (EuclideanDomain.gcd p (p ^ 2)).natDegree +
    (EuclideanDomain.gcd (p ^ 2) (p ^ 2)).natDegree = 6
  rw [EuclideanDomain.gcd_eq_left.mpr (show p ∣ p ^ 2 by simp [pow_two]), EuclideanDomain.gcd_self]
  norm_num [natDegree_pow, degree_p]

-- An empty source has an empty cyclic presentation, so every term disappears.
example : let g₀ : Fin 0 → ℚ[X] := Fin.elim0
    finrank ℚ (ker (sylvester (mulX f) (mulX g₀))) = 0 := by
  intro g₀
  rw [sylvester, End.finrank_sylvesterKer_eq_sum_natDegree_gcd (mulX f) (mulX g₀) f g₀ hf
    (fun j => j.elim0) (presentation f) (presentation g₀)]
  simp

end

end SylvesterNonsplitTest

-- On ordinary rectangular matrices the kernel consists of exactly the solutions of AX = XB.
example {K I J : Type*} [Field K] [DecidableEq K] [Fintype I] [Fintype J] [DecidableEq J]
    (A : Matrix I I K) (B : Matrix J J K) {m n : ℕ} (f : Fin m → K[X]) (g : Fin n → K[X])
    (hf : ∀ i, f i ≠ 0) (hg : ∀ j, g j ≠ 0)
    (eA : AEval' A.mulVecLin ≃ₗ[K[X]] ∀ i, K[X] ⧸ Ideal.span ({f i} : Set K[X]))
    (eB : AEval' B.mulVecLin ≃ₗ[K[X]] ∀ j, K[X] ⧸ Ideal.span ({g j} : Set K[X])) :
    finrank K (ker (mulLeftLinearMap J K A - mulRightLinearMap I K B)) =
      ∑ j, ∑ i, (EuclideanDomain.gcd (f i) (g j)).natDegree := by
  let U := ker (compRight K A.mulVecLin - lcomp K (I → K) B.mulVecLin)
  have h : ker (mulLeftLinearMap J K A - mulRightLinearMap I K B) =
      U.comap Matrix.toLin'.toLinearMap := by
    ext X
    change A * X - X * B = 0 ↔ A.mulVecLin.comp X.mulVecLin - X.mulVecLin.comp B.mulVecLin = 0
    rw [sub_eq_zero, sub_eq_zero, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul]
    exact Matrix.toLin'.injective.eq_iff.symm
  rw [h]
  exact (Matrix.toLin'.ofSubmodule' U).finrank_eq.trans
    (End.finrank_sylvesterKer_eq_sum_natDegree_gcd _ _ f g hf hg eA eB)
