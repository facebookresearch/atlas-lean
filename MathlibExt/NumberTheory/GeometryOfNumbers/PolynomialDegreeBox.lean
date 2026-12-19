/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Bound the degrees of a polynomial congruence solution

## References

* P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §12.2, Theorem 12.8, p. 69.
-/

namespace Polynomial

open Finset Module

/-- **Degree bounds for simultaneous polynomial congruences.** If the row moduli are nonzero
and the coordinate degree budgets sum to at least the sum of the row-modulus degrees, there is
a nonzero solution whose degrees are strictly below budget except at one specified coordinate,
where equality is allowed. Zero coordinates have degree $-\infty$.

Source: P. L. Clark, [*Geometry of Numbers with Applications to Number Theory*](https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/geometryofnumbers.pdf), 2015, §12.2, Theorem 12.8, p. 69, for finite fields. The statement over arbitrary fields is derived here by
applying rank-nullity to the polynomial remainder spaces. -/
public theorem exists_vector_congruence_degree_box {K : Type*} [Field K] {m n : ℕ}
    (A : Fin m → Fin n → K[X]) (d : Fin m → K[X]) (hd : ∀ i, d i ≠ 0)
    (e : Fin n → ℕ) (k : Fin n) (h : ∑ i, (d i).natDegree ≤ ∑ j, e j) :
    ∃ x : Fin n → K[X], x ≠ 0 ∧ (∀ i, d i ∣ ∑ j, A i j * x j) ∧
      (x k).degree ≤ (e k : WithBot ℕ) ∧ ∀ j, j ≠ k → (x j).degree < (e j : WithBot ℕ) := by
  classical
  let w (j : Fin n) := e j + (if j = k then 1 else 0)
  let V (j : Fin n) := degreeLT K (w j)
  let W (i : Fin m) := AdjoinRoot (d i)
  let (i : Fin m) : FiniteDimensional K (W i) := .of_basis (AdjoinRoot.powerBasisAux (hd i))
  let (j : Fin n) : FiniteDimensional K (V j) :=
    Module.Finite.equiv (degreeLTEquiv K (w j)).symm
  let L : (∀ j, V j) →ₗ[K] (∀ i, W i) :=
    { toFun := fun u i ↦ AdjoinRoot.mk (d i) (∑ j, A i j * (u j).val)
      map_add' := by intro x y; ext1 i; simp [mul_add, sum_add_distrib]
      map_smul' := by
        intro c x; funext i; change (AdjoinRoot.mkₐ (d i)) _ = c • _
        simp [← Finset.smul_sum] }
  have hf (i) : finrank K (W i) = (d i).natDegree := by
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasisAux (hd i)), Fintype.card_fin]
  have hg (j) : finrank K (V j) = w j := by
    rw [(degreeLTEquiv K (w j)).finrank_eq]; simp
  have H : finrank K (∀ i, W i) < finrank K (∀ j, V j) := by
    simp only [Module.finrank_pi_fintype, hf, hg, w, sum_add_distrib]; simpa using h
  obtain ⟨u, hu, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt H (f := L))
  refine ⟨fun j ↦ (u j).val, ?_, ?_, ?_, ?_⟩
  · intro hz; apply hn; funext j; apply Subtype.ext; exact congrFun hz j
  · intro i; apply (AdjoinRoot.mk_eq_zero).mp
    exact congrFun (LinearMap.mem_ker.mp hu) i
  · have hh := mem_degreeLT.mp (u k).prop
    simp only [w] at hh
    exact Order.le_of_lt_succ hh
  · intro j hj
    simpa [w,hj] using mem_degreeLT.mp (u j).prop

end Polynomial
