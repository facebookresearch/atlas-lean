/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma all_draws {R : Type*} [Fintype R] (k : ℕ) (p : R → Bool) :
    (𝔼 rs : Fin k → R, if ∀ i, p (rs i) = true then (1 : ℝ) else 0) =
      (𝔼 r, if p r then (1 : ℝ) else 0)^k := by
  classical
  let F := univ.filter fun r => p r = true
  have e : univ.filter (fun rs : Fin k → R => ∀ i, p (rs i) = true) =
      Fintype.piFinset (fun _ : Fin k => F) := by ext rs; simp [F]
  simp only [Fintype.expect_eq_sum_div_card,sum_boole,e,Fintype.card_piFinset,prod_const,card_univ,
    Fintype.card_fin,Fintype.card_fun,Nat.cast_pow,div_pow,F]

/-- **Amplifying rectangle bias by intersection.** A finite Boolean communication matrix
has $Z$ zero entries and $O$ ones. Choose a rectangle (a row set times a column set) using
a uniform seed from a finite nonempty set. Suppose it keeps each zero with probability at
least $a\ge0$ and each one with probability at most $b$. For any $k$ and penalty $w>0$,
put $L=Za^k-wOb^k$. If $L\ge0$, some intersection of $k$ sample rectangles contains at
least $L$ zeros, and its ones occupy at most $1/(1+w)$ of its entries (in count form, also
for an empty rectangle).

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 2, Claim 2.18 and its proof, pp. 40–42.
This is the sampling implication in the proof; it does not construct the rank-based sampler. -/
theorem repeated_rectangle_amplification {X Y R : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Fintype R]
    [Nonempty R] (f : X → Y → Bool) (A : R → Finset X) (B : R → Finset Y) (k : ℕ)
    (a b w : ℝ) (ha : 0 ≤ a) (hw : 0 < w)
    (h0 : ∀ x y, f x y = false → a ≤ 𝔼 r, if x ∈ A r ∧ y ∈ B r then (1 : ℝ) else 0)
    (h1 : ∀ x y, f x y = true → (𝔼 r, if x ∈ A r ∧ y ∈ B r then (1 : ℝ) else 0) ≤ b) :
    let Z := univ.filter fun p : X × Y => f p.1 p.2 = false
    let O := univ.filter fun p : X × Y => f p.1 p.2 = true
    let L := Z.card*a^k-w*O.card*b^k
    0 ≤ L → ∃ rs : Fin k → R,
      let rect := (univ.filter fun x => ∀ i, x ∈ A (rs i)) ×ˢ
        (univ.filter fun y => ∀ i, y ∈ B (rs i))
      L ≤ (rect ∩ Z).card ∧ (1+w)*(rect ∩ O).card ≤ rect.card := by
  classical
  intro Z O L pos
  let box (rs : Fin k → R) := (univ.filter fun x => ∀ i, x ∈ A (rs i)) ×ˢ
    (univ.filter fun y => ∀ i, y ∈ B (rs i))
  have survival (p : X × Y) : (𝔼 rs, if p ∈ box rs then (1 : ℝ) else 0) =
      (𝔼 r, if p.1 ∈ A r ∧ p.2 ∈ B r then (1 : ℝ) else 0)^k := by
    simpa [box,forall_and] using all_draws k (fun r => decide (p.1 ∈ A r ∧ p.2 ∈ B r))
  have average (S : Finset (X × Y)) : (𝔼 rs, ((box rs ∩ S).card:ℝ)) =
      ∑ p ∈ S, (𝔼 r, if p.1 ∈ A r ∧ p.2 ∈ B r then (1 : ℝ) else 0)^k := by
    have count rs : ((box rs ∩ S).card:ℝ) = ∑ p ∈ S, if p ∈ box rs then 1 else 0 := by
      simp [inter_comm]
    simp_rw [count]; rw [expect_sum_comm]; simp_rw [survival]
  have zeros : Z.card*a^k ≤ 𝔼 rs, ((box rs ∩ Z).card:ℝ) := by
    rw [average]
    calc _ = ∑ _p ∈ Z, a^k := by simp
         _ ≤ _ := sum_le_sum fun p hp => pow_le_pow_left₀ ha (h0 _ _ (mem_filter.mp hp).2) _
  have ones : (𝔼 rs, ((box rs ∩ O).card:ℝ)) ≤ O.card*b^k := by
    rw [average]
    calc _ ≤ ∑ _p ∈ O, b^k := sum_le_sum fun p hp =>
               pow_le_pow_left₀ (expect_nonneg fun _ _ => by split <;> norm_num)
                 (h1 _ _ (mem_filter.mp hp).2) _
         _ = _ := by simp
  let score (rs) : ℝ := (box rs ∩ Z).card - w*(box rs ∩ O).card
  obtain ⟨rs,_,best⟩ := univ.exists_max_image score univ_nonempty
  have e := expect_le univ_nonempty best
  dsimp only [score] at e; rw [expect_sub_distrib, ← mul_expect] at e
  have lower : L ≤ score rs := by dsimp [L,score]; linarith [mul_le_mul_of_nonneg_left ones hw.le]
  have split : (box rs ∩ Z).card + (box rs ∩ O).card = (box rs).card := by
    have eq : box rs ∩ O = box rs \ (box rs ∩ Z) := by ext p; cases h : f p.1 p.2 <;> simp [O,Z,h]
    rw [eq,card_sdiff_of_subset inter_subset_left]
    have := card_le_card (inter_subset_left : box rs ∩ Z ⊆ box rs); omega
  refine ⟨rs,?_,?_⟩
  · change L ≤ ((box rs ∩ Z).card:ℝ); dsimp [score] at lower
    linarith [mul_nonneg hw.le (show (0:ℝ) ≤ (box rs ∩ O).card by positivity)]
  · change (1+w)*((box rs ∩ O).card:ℝ) ≤ (box rs).card
    dsimp [score] at lower
    have h : ((box rs ∩ Z).card:ℝ) + (box rs ∩ O).card = (box rs).card := by exact_mod_cast split
    linarith

end MathlibExt.Computability.CommunicationComplexity
