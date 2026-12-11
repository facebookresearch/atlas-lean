/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity

open Finset
open scoped BigOperators

open Classical in
/-- **Some small subquery shifts the mean if its local component is large.**
Let $f$ be a real response on $n$ coordinates, each generated independently from a
finite uniform seed by its own map (empty averages count as zero). At input $x$, write
$m_T(x)$ for the mean of $f$ with $T$ fixed to $x$ and the rest redrawn. Fix an input-dependent
nonempty set $S(x)$ of size at most $k$. Its local component is the alternating sum of
these means over subsets of $S(x)$, with sign positive at the full set. For any $t>0$,
wherever its magnitude is at least $(2^k-1)t$, a nonempty subquery changes the global
mean by at least $t$. Under the original product law, one fixed direction of change (up
or down) occurs with at least half the probability of that large-component event.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, the displayed restriction argument concluding Bourgain’s Sharp Threshold
Theorem, p. 312, and the inclusion–exclusion formula in the proof of Theorem 8.35, p. 218. The
book states this step with $\exp(-O(K^2))$ bounds for Boolean $f$; the explicit threshold
$(2^k-1)t$ and the version for real responses on arbitrary finite generators are proved here. -/
theorem subquery_mean_booster {n k : ℕ} {A R : Type*} [Fintype R]
    (gen : Fin n → R → A) (f : (Fin n → A) → ℝ) (S : (Fin n → A) → Finset (Fin n))
    (non : ∀ x, (S x).Nonempty) (small : ∀ x, (S x).card ≤ k) (t : ℝ) (ht : 0 < t) :
    let draw := fun (r : Fin n → R) i => gen i (r i)
    let m := fun (x : Fin n → A) (T : Finset (Fin n)) =>
      𝔼 r : Fin n → R, f (fun i => if i ∈ T then x i else draw r i)
    let b := fun x => (-1:ℝ)^(S x).card * ∑ T ∈ (S x).powerset, (-1:ℝ)^T.card * m x T
    let big := fun x => (2^k-1)*t ≤ |b x|
    let shifts := fun (x : Fin n → A) (s : ℝ) =>
      ∃ T ⊆ S x, T.Nonempty ∧ t ≤ s * (m x T - m x ∅)
    (∀ x, big x → shifts x 1 ∨ shifts x (-1)) ∧ ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (𝔼 r, if big (draw r) then (1:ℝ) else 0) ≤
        2*(𝔼 r, if shifts (draw r) s then (1:ℝ) else 0) := by
  classical
  intro draw m b big shifts
  have witness x (hx : big x) : shifts x 1 ∨ shifts x (-1) := by
    let P := (S x).powerset.erase ∅
    have alt : (∑ T ∈ (S x).powerset,(-1:ℝ)^T.card)=0 := by
      exact_mod_cast sum_powerset_neg_one_pow_card_of_nonempty (non x)
    have zero : (∑ T ∈ (S x).powerset,(-1:ℝ)^T.card * (m x T-m x ∅)) =
        ∑ T ∈ (S x).powerset,(-1:ℝ)^T.card*m x T := by
      simp [mul_sub,sum_sub_distrib, ← sum_mul,alt]
    have bound : |b x| ≤ ∑ T ∈ P,|m x T-m x ∅| := by
      dsimp only [b]; rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul, ← zero]
      apply (abs_sum_le_sum_abs ..).trans
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      rw [← add_sum_erase _ _ (show ∅ ∈ (S x).powerset by simp)]; simp [P]
    have pnon : P.Nonempty := ⟨S x,mem_erase.mpr ⟨(non x).ne_empty,mem_powerset.mpr Subset.rfl⟩⟩
    obtain ⟨T,hT,maxi⟩ := P.exists_max_image (fun U => |m x U-m x ∅|) pnon
    have sum := sum_le_sum (s := P) fun U h => maxi U h
    have ct : (P.card:ℝ)=(2:ℝ)^(S x).card-1 := by
      have z := card_erase_add_one (show ∅ ∈ (S x).powerset by simp); rw [card_powerset] at z
      have zz : (P.card:ℝ)+1=2^(S x).card := by exact_mod_cast z
      linarith
    simp only [sum_const,nsmul_eq_mul] at sum
    have cp : (0:ℝ)<P.card := by exact_mod_cast pnon.card_pos
    have sz : (P.card:ℝ) ≤ 2^k-1 := by
      rw [ct]; exact sub_le_sub_right (pow_le_pow_right₀ (by norm_num) (small x)) 1
    have enough : t ≤ |m x T-m x ∅| := by
      apply (le_of_mul_le_mul_left _ cp)
      exact (mul_le_mul_of_nonneg_right sz ht.le).trans (hx.trans (bound.trans sum))
    have mem := mem_erase.mp hT
    rcases le_total 0 (m x T-m x ∅) with h|h
    · exact Or.inl ⟨T,mem_powerset.mp mem.2,nonempty_iff_ne_empty.mpr mem.1,
        by simpa [abs_of_nonneg h] using enough⟩
    · exact Or.inr ⟨T,mem_powerset.mp mem.2,nonempty_iff_ne_empty.mpr mem.1,
        by simpa [abs_of_nonpos h] using enough⟩
  refine ⟨witness,?_⟩
  let mass (s : ℝ) := 𝔼 r,if shifts (draw r) s then (1:ℝ) else 0
  have union : (𝔼 r,if big (draw r) then (1:ℝ) else 0) ≤ mass 1+mass (-1) := by
    dsimp only [mass]; rw [← expect_add_distrib]
    apply expect_le_expect; intro r _; by_cases h : big (draw r)
    · rcases witness _ h with u|u <;> simp [h,u] <;> split <;> norm_num
    · simp only [ite_eq_right h]; positivity
  rcases le_total (mass 1) (mass (-1)) with h|h
  · exact ⟨-1,Or.inr rfl,by change _≤2*mass (-1); linarith⟩
  · exact ⟨1,Or.inl rfl,by change _≤2*mass 1; linarith⟩

end MathlibExt.Complexity
