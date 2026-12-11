/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Multinomial
import MathlibExt.LinearAlgebra.Matrix.TraceDispersion

/-!
# Rank estimates for entrywise perturbations of the identity

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §8.4, Exercise 8.1(2) and the finite power step of (3), pp.
168–169.
-/

public section

namespace Matrix

open Module Finset Real

variable {m : ℕ}

private lemma trace_rank_bound (B : Matrix (Fin m) (Fin m) ℝ) (hs : B.IsSymm) :
    B.trace ^ 2 ≤ (B.rank : ℝ) * (B ^ 2).trace := by
  classical
  let h := isHermitian_iff_isSymm.mpr hs
  let S := univ.filter fun i ↦ h.eigenvalues i ≠ 0
  have hsum : ∑ i ∈ S, h.eigenvalues i = ∑ i, h.eigenvalues i := sum_filter_of_ne fun _ _ hn ↦ hn
  have hsq : ∑ i ∈ S, h.eigenvalues i ^ 2 = ∑ i, h.eigenvalues i ^ 2 :=
    sum_filter_of_ne fun i _ hn hi ↦ hn (by simp [hi])
  have hc : S.card = B.rank := by rw [h.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) h.eigenvalues
  simpa [hsum, hsq, hc, h.trace_eq_sum_eigenvalues, h.trace_sq_eq_sum_sq_eigenvalues] using hcs

/-- **Rank lower bound for a perturbed real identity matrix.**
Let $B$ be a symmetric real $m\times m$ matrix with $m\ge1$, all diagonal entries equal to one,
and every off-diagonal entry of absolute value at most $\varepsilon\ge0$. Then its rank is
at least $m/(1+(m-1)\varepsilon^2)$. In particular it is at least $m/2$ when
$\varepsilon\le1/\sqrt m$. No positive-semidefiniteness hypothesis is needed.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §8.4, Exercise 8.1(2), p. 169. The first inequality retains the
full denominator in the trace estimate. -/
theorem perturbedIdentity_rank (B : Matrix (Fin m) (Fin m) ℝ) (hm : 0 < m) (hs : B.IsSymm)
    (hdiag : ∀ i, B i i = 1) {ε : ℝ} (hε : 0 ≤ ε) (hoff : ∀ i j, i ≠ j → |B i j| ≤ ε) :
    (m : ℝ) / (1 + (m - 1 : ℝ) * ε ^ 2) ≤ B.rank ∧
      (ε ≤ 1 / √(m : ℝ) → (m : ℝ) / 2 ≤ B.rank) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by positivity
  have hr (i : Fin m) : (∑ j, B i j * B j i) ≤ 1 + (m - 1 : ℝ) * ε ^ 2 := by
    rw [← sum_erase_add univ _ (mem_univ i), hdiag, one_mul]
    have he := sum_le_sum (s := univ.erase i) (g := fun _ ↦ ε ^ 2) fun j hj ↦
      (sq_le_sq₀ (abs_nonneg _) hε).mpr (hoff i j (ne_of_mem_erase hj).symm)
    simp only [sq_abs, sum_const, nsmul_eq_mul, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at he
    simpa only [hs.apply i, ← sq, add_comm] using (add_le_add_right he 1)
  have hh : (B ^ 2).trace ≤ m * (1 + (m - 1 : ℝ) * ε ^ 2) := by
    simpa [trace, diag, sq, Matrix.mul_apply, mul_add] using sum_le_sum (s := univ) (fun i _ ↦ hr i)
  have ht : B.trace = m := by simp [trace, diag, hdiag]
  have h := (trace_rank_bound B hs).trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  rw [ht] at h
  have hden : 0 < 1 + (m - 1 : ℝ) * ε ^ 2 := by positivity
  have hmain : (m : ℝ) / (1 + (m - 1 : ℝ) * ε ^ 2) ≤ B.rank := by
    apply (div_le_iff₀ hden).mpr
    apply (mul_le_mul_iff_right₀ hm₀).mp
    nlinarith only [h]
  refine ⟨hmain, fun hsqrt ↦ ?_⟩
  have hsmall := (sq_le_sq₀ hε (by positivity)).mpr hsqrt
  rw [div_pow, Real.sq_sqrt hm₀.le, one_pow] at hsmall
  have hden' : 1 + (m - 1 : ℝ) * ε ^ 2 ≤ 2 := by
    nlinarith [(le_div_iff₀ hm₀).mp hsmall, sq_nonneg ε]
  exact (div_le_div_of_nonneg_left hm₀.le hden hden').trans hmain

private lemma factor_via_rank (B : Matrix (Fin m) (Fin m) ℝ) :
    ∃ (U : Matrix (Fin m) (Fin B.rank) ℝ) (V : Matrix (Fin B.rank) (Fin m) ℝ), B = U * V := by
  classical
  let C := Submodule.span ℝ (Set.range B.col)
  let e := finBasisOfFinrankEq ℝ C B.rank_eq_finrank_span_cols.symm
  let col (j : Fin m) : C := ⟨B.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨fun i l ↦ (e l).val i, fun l j ↦ e.repr (col j) l, ?_⟩
  ext i j
  change B i j = ∑ l, (e l).val i * e.repr (col j) l
  let f := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).comp C.subtype
  have he := congrArg f (e.sum_repr (col j))
  rw [map_sum] at he
  simp_rw [map_smul] at he
  rw [sum_congr rfl (fun l _ ↦ mul_comm _ (e.repr (col j) l))]
  exact he.symm

/-- **Finite rank comparison for entrywise powers of a perturbed identity.**
Let $B$ be a symmetric real matrix of positive size $m$, with unit diagonal and off-diagonal
entries bounded in absolute value by $\varepsilon\ge0$. For any natural $t$, form $P$ by
raising each entry of $B$ to power $t$, not by matrix multiplication. Writing $r$ for the
rank of $B$, the rank of $P$ is at most the number of multisets of size $t$ on $r$ symbols,
and at least $m/(1+(m-1)(\varepsilon^t)^2)$. This is a finite estimate; no asymptotic choice
of $t$ is part of the statement.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §8.4, Exercise 8.1(2)–(3), pp. 168–169, asks for a half-rank
estimate and then an asymptotic rank bound; the hint suggests entrywise powers and
$\binom{r+t}{t}$. Here the upper bound counts multisets of size $t$ on $r$ symbols, and the
lower bound retains the finite trace denominator at $\varepsilon^t$; the asymptotic conclusion
is not asserted. -/
theorem perturbedIdentity_power_rank (B : Matrix (Fin m) (Fin m) ℝ) (hm : 0 < m) (hs : B.IsSymm)
    (hdiag : ∀ i, B i i = 1) {ε : ℝ} (hε : 0 ≤ ε) (hoff : ∀ i j, i ≠ j → |B i j| ≤ ε)
    (t : ℕ) :
    let P := B.map (· ^ t)
    (m : ℝ) / (1 + (m - 1 : ℝ) * (ε ^ t) ^ 2) ≤ P.rank ∧ P.rank ≤ B.rank.multichoose t := by
  classical
  intro P
  refine ⟨(perturbedIdentity_rank P hm (IsSymm.ext fun i j ↦ congrArg (· ^ t) (hs.apply i j))
    (fun i ↦ by simp [P, hdiag]) (pow_nonneg hε t) (fun i j hij ↦ ?_)).1, ?_⟩
  · simpa [P, abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (hoff i j hij) t
  · obtain ⟨U, V, hf⟩ := factor_via_rank B
    let T := Sym (Fin B.rank) t
    let U' : Matrix (Fin m) T ℝ := fun i z ↦ (z.val.countPerms : ℝ) * (z.val.map (U i)).prod
    let V' : Matrix T (Fin m) ℝ := fun z j ↦ (z.val.map (V.col j)).prod
    have hp : P = U' * V' := by
      ext i j
      change B i j ^ t = _
      rw [show B i j = ∑ l, U i l * V l j from congrFun (congrFun hf i) j, Finset.sum_pow,
        sym_univ, Matrix.mul_apply]
      apply sum_congr rfl
      intro z _
      change _ * (z.val.map (fun l ↦ U i l * V l j)).prod =
        (_ * (z.val.map (U i)).prod) * (z.val.map (fun l ↦ V l j)).prod
      rw [Multiset.prod_map_mul, mul_assoc]
    rw [hp]
    exact (rank_mul_le_left U' V').trans ((rank_le_card_width U').trans_eq
      (by simp [T, Sym.card_sym_eq_multichoose]))

end Matrix
