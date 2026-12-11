/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
import Mathlib.LinearAlgebra.Lagrange

/-!
# Generalized Reed–Solomon codes and their Euclidean duals

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.10, (5.3) and parts (1)–(2), pp. 104–105.
-/

@[expose] public section

namespace Cslib.CodingTheory.GeneralizedReedSolomon

open Polynomial Finset LinearCode Module

variable {F : Type*} [Field F] {n k : ℕ}

private abbrev scale (v : Fin n → Fˣ) : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
  LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfUnit (v i)

/-- **Generalized Reed–Solomon code.** Fix evaluation points $\alpha_1,\ldots,\alpha_n$ in $F$. A
polynomial $p$ of degree below $k$ contributes the word whose $i$-th symbol is $v_i p(\alpha_i)$.
Each multiplier $v_i$ is a field unit.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.10, (5.3), p. 104. The exercise defines weighted
evaluation on distinct field elements. This definition also accepts repeated nodes; the
parameter theorems require distinctness. -/
noncomputable def code (α : Fin n → F) (k : ℕ) (v : Fin n → Fˣ) : LinearCode F (Fin n) :=
  (ReedSolomon.code α k).map (LinearEquiv.piCongrRight fun i ↦
    (LinearEquiv.smulOfUnit (v i) : F ≃ₗ[F] F)).toLinearMap

private lemma finrank_code {α : Fin n → F} (hα : Function.Injective α) (hk : k ≤ n)
    (v : Fin n → Fˣ) :
    finrank F (code α k v) = k :=
  ((scale v).finrank_map_eq _).trans (ReedSolomon.finrank_code hα hk)

private lemma scale_dist [DecidableEq F] (v : Fin n → Fˣ) (x y : Fin n → F) :
    hammingDist (scale v x) (scale v y) = hammingDist x y :=
  hammingDist_comp (fun i ↦ (LinearEquiv.smulOfUnit (v i) : F ≃ₗ[F] F))
    (fun i ↦ (LinearEquiv.smulOfUnit (v i) : F ≃ₗ[F] F).injective)

/-- **Dimension and distance.** With distinct nodes and $1\le k\le n$, coordinate scaling gives
an $n$-symbol linear code of dimension $k$ and minimum Hamming distance $n-k+1$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.10(1), p. 104. The exercise asks for the
[n,k,n−k+1] parameters; dimension and exact distance for distinct nodes and 1≤k≤n are proved
here. -/
theorem code_parameters [DecidableEq F] {α : Fin n → F} (hα : Function.Injective α)
    (v : Fin n → Fˣ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    finrank F (code α k v) = k ∧ (code α k v).minDist = (n - k + 1 : ℕ) := by
  refine ⟨finrank_code hα hkn v, ?_⟩
  rw [← ReedSolomon.minDist_code hα hk hkn]
  apply le_antisymm <;> rw [le_minDist_iff]
  · intro x hx y hy hne
    rw [← scale_dist v x y]
    exact minDist_le ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ((scale v).injective.ne hne)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact (minDist_le hx hy (fun h ↦ hne (congrArg (scale v) h))).trans_eq
      (congrArg (fun d : ℕ ↦ (d : ℕ∞)) (scale_dist v x y).symm)

/-- **Dual multiplier.** At node $i$, invert the product of $v_i$ with the differences
$\alpha_i-\alpha_j$ over $j\ne i$. Distinct nodes make the result a unit.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.10(2), pp. 104–105. -/
noncomputable def dualMultiplier {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ)
    (i : Fin n) : Fˣ := Units.mk0 ((v i : F) * ∏ j ∈ univ.erase i, (α i - α j))⁻¹ <|
  inv_ne_zero (mul_ne_zero (v i).ne_zero (prod_ne_zero_iff.mpr fun _ hj ↦
    sub_ne_zero.mpr (hα.ne (ne_of_mem_erase hj).symm)))

private lemma orthogonal_polynomials {α : Fin n → F} (hα : Function.Injective α)
    (v : Fin n → Fˣ) (p s : F[X]) (hp : p.degree < ↑(n - k)) (hs : s.degree < k) :
    (scale (dualMultiplier hα v) (ReedSolomon.encode α p)) ⬝ᵥ
      (scale v (ReedSolomon.encode α s)) = 0 := by
  change (∑ i, ((v i : F) * ∏ j ∈ univ.erase i, (α i - α j))⁻¹ * p.eval (α i) *
    ((v i : F) * s.eval (α i))) = 0
  by_cases hp₀ : p = 0
  · simp [hp₀]
  by_cases hs₀ : s = 0
  · simp [hs₀]
  have hd : (p * s).natDegree < n - 1 := by
    rw [natDegree_mul hp₀ hs₀]
    have := (natDegree_lt_iff_degree_lt hp₀).mpr hp
    have := (natDegree_lt_iff_degree_lt hs₀).mpr hs
    omega
  have hcoef := Lagrange.coeff_eq_sum (s := univ) hα.injOn (P := p * s)
    (by rw [card_univ, Fintype.card_fin]; apply degree_le_natDegree.trans_lt
        exact_mod_cast (show (p * s).natDegree < n by omega))
  simp only [card_univ, Fintype.card_fin] at hcoef
  calc _ = ∑ i, (p * s).eval (α i) / ∏ j ∈ univ.erase i, (α i - α j) := by
         refine sum_congr rfl fun i _ ↦ ?_
         rw [eval_mul, mul_inv_rev, div_eq_mul_inv]
         have h := (v i).ne_zero
         field_simp
       _ = 0 := hcoef.symm.trans (coeff_eq_zero_of_natDegree_lt hd)

/-- **Euclidean duality for generalized Reed–Solomon codes.** For any $k\le n$, the orthogonal
complement of the weighted evaluation code on distinct nodes is another evaluation code on those
same nodes. Its dimension is $n-k$ and its multipliers are the inverses of
$v_i\prod_{j\ne i}(\alpha_i-\alpha_j)$. This includes $k=0$ and $k=n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §5.4, Exercise 5.10(2), pp. 104–105. The exercise asks for the dual
on the same nodes with the displayed reciprocal multipliers and hints at interpolation. The
equality for k≤n, including k=0 and k=n, is proved here. -/
theorem dual_code {α : Fin n → F} (hα : Function.Injective α) (v : Fin n → Fˣ) (hk : k ≤ n) :
    (code α k v).dual = code α (n - k) (dualMultiplier hα v) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := ReedSolomon.mem_code.mp hw
    apply mem_dual.mpr
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, rfl⟩ := ReedSolomon.mem_code.mp hz
    exact orthogonal_polynomials hα v p s hp hs
  · rw [finrank_code hα (Nat.sub_le _ _)]
    have h := finrank_add_finrank_dual (code α k v)
    rw [finrank_code hα hk, Fintype.card_fin] at h
    omega

end Cslib.CodingTheory.GeneralizedReedSolomon
