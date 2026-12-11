/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon

/-!
# Large lists in full-length Reed–Solomon codes

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(1), p. 266.
-/

namespace Cslib.CodingTheory.ReedSolomon

open Polynomial Finset

/-- **Large Reed–Solomon lists from sparse high coefficients.** Let $F$ be a field of size $q$,
let $α$ enumerate its elements, and let $k ≤ q$. Suppose each polynomial in a finite family
$P$ has at least $t$ distinct zeros in $F$, and its nonzero coefficients have indices in
$\{0,\ldots,k-1\}\cup S$ for a common set $S$ of at most $b$ indices. Some radius-$\max\{q-t,0\}$
Hamming ball contains $L$ distinct words of the full-length Reed–Solomon code of message
dimension $k$ with $|P| ≤ q^b L$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §12.4, Exercise 12.9(1), pp. 265–266, which asks to prove this for a
$(k,b,t)$-nice family; the proof is given here. -/
public theorem exists_large_list_of_sparse_high_coeffs {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q k b t : ℕ} (α : Fin q ≃ F) (hk : k ≤ q) (P : Finset F[X])
    (S : Finset ℕ) (hS : S.card ≤ b) (hsupp : ∀ p ∈ P, p.support ⊆ range k ∪ S)
    (hroots : ∀ p ∈ P, t ≤ #{x : F | p.eval x = 0}) :
    ∃ y : Fin q → F, P.card ≤ q ^ b * Nat.card
      {c : Fin q → F // c ∈ code α k ∧ hammingDist c y ≤ q - t} := by
  classical
  rcases P.eq_empty_or_nonempty with rfl | hP
  · exact ⟨0, by simp⟩
  let sig (p : F[X]) : S → F := fun j ↦ p.coeff j
  let fiber (s : S → F) := P.filter fun p ↦ sig p = s
  obtain ⟨s, hs, hmax⟩ := (P.image sig).exists_max_image (fun s ↦ (fiber s).card) (hP.image sig)
  obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
  let T := fiber (sig r)
  have hq : Fintype.card F = q := by simpa using Fintype.card_congr α.symm
  have hsign : (P.image sig).card ≤ q ^ b := calc
    _ ≤ Fintype.card (S → F) := card_le_univ _
    _ = q ^ S.card := by simp [hq]
    _ ≤ _ := Nat.pow_le_pow_right (hq ▸ Fintype.card_pos) hS
  have hlarge : P.card ≤ q ^ b * T.card := calc
    _ = ∑ s ∈ P.image sig, (fiber s).card := card_eq_sum_card_image sig P
    _ ≤ ∑ _s ∈ P.image sig, T.card := sum_le_sum hmax
    _ ≤ _ := by simpa [nsmul_eq_mul] using Nat.mul_le_mul_right T.card hsign
  -- The chosen fiber is nonempty, so use its representative for the translation.
  have hdeg (p : F[X]) (hp : p ∈ T) : (p - r).degree < k := by
    obtain ⟨hpP, he⟩ := mem_filter.mp hp
    refine (degree_lt_iff_coeff_zero _ _).mpr fun j hj ↦ ?_
    rw [coeff_sub, sub_eq_zero]
    by_cases hjS : j ∈ S
    · exact congrFun he ⟨j, hjS⟩
    · have hoff (u : F[X]) (hu : u ∈ P) : u.coeff j = 0 := by
        by_contra hn
        have := hsupp u hu (mem_support_iff.mpr hn)
        simp [hjS, Nat.not_lt.mpr hj] at this
      rw [hoff p hpP, hoff r hr]
  let y := -encode α r
  have hball (p : F[X]) (hp : p ∈ T) : hammingDist (encode α (p - r)) y ≤ q - t := by
    rw [hammingDist_eq_hammingNorm_sub, encode_sub, show y = -encode α r from rfl,
      sub_neg_eq_add, sub_add_cancel, hammingNorm_encode]
    have he : #{i | p.eval (α i) = 0} = #{x : F | p.eval x = 0} := card_equiv α (by simp)
    exact Nat.sub_le_sub_left (he ▸ hroots p (mem_filter.mp hp).1) q
  let embed (p : T) : {c : Fin q → F // c ∈ code α k ∧ hammingDist c y ≤ q - t} :=
    ⟨encode α (p.val - r), encode_mem_code _ (hdeg _ p.property), hball _ p.property⟩
  refine ⟨y, hlarge.trans (Nat.mul_le_mul_left _ ?_)⟩
  have hinj : Function.Injective embed := by
    intro p p' he
    apply Subtype.ext
    exact sub_left_inj.mp (injOn_encode α.injective hk (mem_degreeLT.mpr (hdeg _ p.property))
      (mem_degreeLT.mpr (hdeg _ p'.property)) (congrArg Subtype.val he))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
    Nat.card_le_card_of_injective embed hinj

end Cslib.CodingTheory.ReedSolomon
