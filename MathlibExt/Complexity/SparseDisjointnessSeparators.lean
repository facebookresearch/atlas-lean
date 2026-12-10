/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma misses {M q : ℝ} (hM : 0 < M) (hq : 1 ≤ q) {t : ℕ} (ht : q * Real.log M < t) :
    M * (1 - 1/q)^t < 1 := by
  have pos : 0 < q := by linarith
  have nn : 0 ≤ 1 - 1/q := by rw [sub_nonneg,div_le_one pos]; exact hq
  have exp : 1 - 1/q ≤ Real.exp (-(1/q)) := by linarith [Real.add_one_le_exp (-(1/q))]
  have lt : (t : ℝ) * (-(1/q)) < -Real.log M := by
    have h : Real.log M < t / q := (lt_div_iff₀ pos).mpr (by linarith)
    simpa [div_eq_mul_inv] using neg_lt_neg h
  calc M * (1 - 1/q)^t ≤ M * (Real.exp (-(1/q)))^t := by gcongr
       _ < M * Real.exp (-Real.log M) := by rw [← Real.exp_nat_mul]; gcongr
       _ = 1 := by rw [Real.exp_neg,Real.exp_log hM,mul_inv_cancel₀ hM.ne']

/-- **A small accepting cover for sparse disjointness.** Let both players hold $k$-element
subsets of an $n$-element universe. There is a list of at most
$\lfloor 2^{2k}\ln(\binom nk^2)\rfloor+1$ separators. A pair is disjoint exactly when some
separator contains the first input and its complement contains the second. Each separator
therefore specifies a single accepting rectangle.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Claim 1.28 and proof, pp. 27–28.
We round strictly upwards so the bound also covers a one-element input family. -/
theorem sparse_disjointness_cover (n k : ℕ) (hk : k ≤ n) :
    let t := ⌊(2 : ℝ)^(2*k) * Real.log ((n.choose k : ℝ)^2)⌋₊ + 1
    ∃ F : Fin t → Finset (Fin n), ∀ X Y : Finset (Fin n), X.card = k → Y.card = k →
      (Disjoint X Y ↔ ∃ i, X ⊆ F i ∧ F i ⊆ Yᶜ) := by
  classical
  intro t
  let q := (2 : ℝ)^(2*k)
  let M := (n.choose k : ℝ)^2
  have hM : 0 < M := by dsimp [M]; have := Nat.choose_pos hk; positivity
  have hq : 1 ≤ q := one_le_pow₀ (by norm_num)
  have ht : q * Real.log M < (t : ℝ) := by
    dsimp [q,M,t]; push_cast; exact Nat.lt_floor_add_one _
  let K := (univ : Finset (Fin n)).powersetCard k
  let P := (K ×ˢ K).filter fun z => Disjoint z.1 z.2
  let bad (z : Finset (Fin n) × Finset (Fin n)) := (Icc z.1 z.2ᶜ)ᶜ
  let B (z : Finset (Fin n) × Finset (Fin n)) := Fintype.piFinset (fun _ : Fin t => bad z)
  have count (z) (hz : z ∈ P) : ((B z).card : ℝ) = ((2 : ℝ)^n * (1 - 1/q))^t := by
    obtain ⟨hh,dis⟩ := mem_filter.mp hz
    have kx : z.1.card = k := (mem_powersetCard.mp (mem_product.mp hh).1).2
    have ky : z.2.card = k := (mem_powersetCard.mp (mem_product.mp hh).2).2
    have sub : z.1 ⊆ z.2ᶜ := subset_compl_iff_disjoint_right.mpr dis
    have two : 2*k ≤ n := by
      have h := card_le_card sub; rw [card_compl,Fintype.card_fin,kx,ky] at h; omega
    have pow : (2 : ℝ)^(n-2*k) * q = 2^n := by dsimp [q]; rw [← pow_add,Nat.sub_add_cancel two]
    have card : ((Icc z.1 z.2ᶜ).card : ℝ) = (2 : ℝ)^(n-2*k) := by
      rw [card_Icc_finset sub,card_compl,Fintype.card_fin,kx,ky]
      push_cast; congr 1; omega
    have badCard : ((bad z).card : ℝ) = (2 : ℝ)^n * (1 - 1/q) := by
      rw [show (bad z).card = _ from card_compl _,Nat.cast_sub (card_le_univ _),card]
      simp only [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      have qp : q ≠ 0 := by linarith
      field_simp; linarith
    simp [B,Fintype.card_piFinset,badCard]
  have cnt : (P.card : ℝ) ≤ M := by
    have le := card_le_card (filter_subset
      (fun z : Finset (Fin n) × Finset (Fin n) => Disjoint z.1 z.2) (K ×ˢ K))
    simpa [M,P, K,card_powersetCard,sq] using
      (show (P.card : ℝ) ≤ (K ×ˢ K).card by exact_mod_cast le)
  have small : ((P.biUnion B).card : ℝ) < (Fintype.card (Fin t → Finset (Fin n)) : ℝ) := by
    have bound := card_biUnion_le (s := P) (t := B)
    have le : ((P.biUnion B).card : ℝ) ≤ ∑ z ∈ P, ((B z).card : ℝ) := by exact_mod_cast bound
    have pos : 0 < ((2 : ℝ)^n)^t := by positivity
    have nn : 0 ≤ 1 - 1/q := by rw [sub_nonneg,div_le_one (by linarith)]; exact hq
    calc _ ≤ ∑ z ∈ P, ((2 : ℝ)^n * (1 - 1/q))^t := le.trans_eq (sum_congr rfl count)
         _ ≤ M * ((2 : ℝ)^n * (1 - 1/q))^t := by
           rw [sum_const,nsmul_eq_mul]
           exact mul_le_mul_of_nonneg_right cnt (pow_nonneg (mul_nonneg (by positivity) nn) _)
         _ = (M * (1 - 1/q)^t) * ((2 : ℝ)^n)^t := by rw [mul_pow]; ring
         _ < _ := by simpa [Fintype.card_fun] using mul_lt_mul_of_pos_right (misses hM hq ht) pos
  obtain ⟨F,hF⟩ : ∃ F : Fin t → Finset (Fin n), F ∉ P.biUnion B := by
    by_contra! no
    have h : P.biUnion B = univ := eq_univ_of_forall no
    simp [h] at small
  refine ⟨F,fun X Y hX hY => ⟨?_,?_⟩⟩
  · intro dis
    have hP : (X,Y) ∈ P := by simp [P,K,hX,hY,dis]
    by_contra! none
    apply hF; refine mem_biUnion.mpr ⟨(X,Y),hP,?_⟩
    apply Fintype.mem_piFinset.mpr; intro i
    simpa [bad,mem_Icc] using none i
  · rintro ⟨i,hx,hy⟩; exact subset_compl_iff_disjoint_right.mp (hx.trans hy)

end MathlibExt.Computability.CommunicationComplexity
