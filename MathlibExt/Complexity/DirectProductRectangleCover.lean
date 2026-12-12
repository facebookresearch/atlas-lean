/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

open Real

/-- **A one-copy cover from a direct-product cover.** Let $f$ be a Boolean function on two
finite input sets. Suppose $k>0$ simultaneous evaluations admit a cover by at most
$b^k$ rectangles indexed by a nonempty family, $b\ge1$, each with a fixed vector of $k$ answers.
A rectangle means a
product of row and column subsets. If the number of one-copy input pairs is at most $2^t$
with $t>0$, at most $bt$ one-copy rectangles cover all inputs, each with one constant answer.
No disjointness of the product cover is required.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 1, Lemma 1.30 and Claim 1.31, pp. 28–29.
Lemma 1.30 and Claim 1.31 state it for Boolean functions on pairs of $n$-bit strings whose
$k$-fold product can be computed with $\ell$ bits of communication, with $2n \cdot 2^{\ell/k}$
monochromatic rectangles; they do not state it for arbitrary finite input sets, for a cover of
the $k$-fold product that need not come from a protocol, or with an integer parameter $b$. -/
theorem direct_product_rectangle_cover {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    [Nonempty I] [DecidableEq X] [DecidableEq Y]
    {k b t : ℕ} (hk : 0 < k) (hb : 0 < b) (ht : 0 < t) (count : Fintype.card I ≤ b ^ k)
    (domain : Fintype.card (X × Y) ≤ 2 ^ t) (f : X → Y → Bool)
    (A : I → Finset (Fin k → X)) (B : I → Finset (Fin k → Y)) (v : I → Fin k → Bool)
    (cover : ∀ x y, ∃ i, x ∈ A i ∧ y ∈ B i)
    (mono : ∀ j, ∀ x ∈ A j, ∀ y ∈ B j, ∀ l, f (x l) (y l) = v j l) :
    ∃ G : Finset (I × Fin k), G.card ≤ b*t ∧
      (∀ x y, ∃ p ∈ G, x ∈ (A p.1).image (· p.2) ∧ y ∈ (B p.1).image (· p.2)) ∧
      ∀ p ∈ G, ∀ x ∈ (A p.1).image (· p.2), ∀ y ∈ (B p.1).image (· p.2), f x y = v p.1 p.2 := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let R (p : I × Fin k) := ((A p.1).image (· p.2)) ×ˢ ((B p.1).image (· p.2))
  have dense (S : Finset (X × Y)) : ∃ p : I × Fin k, S.card ≤ b * (S ∩ R p).card := by
    obtain ⟨p,_,maxi⟩ := (univ : Finset (I × Fin k)).exists_max_image
      (fun p => (S ∩ R p).card) univ_nonempty
    let box (j : I) := Fintype.piFinset (fun l : Fin k => S ∩ R (j,l))
    have sub : Fintype.piFinset (fun _ : Fin k => S) ⊆ univ.biUnion box := by
      intro x hx; obtain ⟨j,hx',hy'⟩ := cover (fun l => (x l).1) (fun l => (x l).2)
      refine mem_biUnion.mpr ⟨j,mem_univ _,Fintype.mem_piFinset.mpr ?_⟩
      intro l
      exact mem_inter.mpr ⟨Fintype.mem_piFinset.mp hx l,mem_product.mpr
        ⟨mem_image_of_mem _ hx',mem_image_of_mem _ hy'⟩⟩
    have comp : S.card^k ≤ (b*(S ∩ R p).card)^k := by
      calc _ = (Fintype.piFinset (fun _ : Fin k => S)).card := by simp
           _ ≤ ∑ j, (box j).card := (card_le_card sub).trans card_biUnion_le
           _ ≤ ∑ _j : I, (S ∩ R p).card^k := sum_le_sum fun j _ => by
             rw [Fintype.card_piFinset]
             simpa using prod_le_pow_card univ _ _ (fun l _ => maxi (j,l) (mem_univ _))
           _ ≤ _ := by simpa only [sum_const,card_univ,smul_eq_mul,mul_pow] using
             Nat.mul_le_mul_right ((S ∩ R p).card^k) count
    exact ⟨p,le_of_not_gt (fun h => comp.not_gt (Nat.pow_lt_pow_left h hk.ne'))⟩
  let rem (G : Finset (I × Fin k)) := (univ : Finset (X × Y)) \ G.biUnion R
  let q : ℝ := 1-1/b; have bp : 0 < (b:ℝ) := by exact_mod_cast hb
  have non : 0 ≤ q := by
    apply sub_nonneg.mpr ((div_le_iff₀ bp).mpr ?_)
    simpa only [one_mul] using (show (1:ℝ) ≤ b by exact_mod_cast hb)
  have iter (d : ℕ) : ∃ G : Finset (I × Fin k), G.card ≤ d ∧
      ((rem G).card:ℝ) ≤ Fintype.card (X × Y) * q^d := by
    induction d with
    | zero => exact ⟨∅,by simp,by simp [rem]⟩
    | succ d ih =>
      obtain ⟨G,sz,prev⟩ := ih; obtain ⟨p,hp⟩ := dense (rem G)
      have left : rem (insert p G) = rem G \ (rem G ∩ R p) := by ext x; simp [rem]; tauto
      have cut : ((rem G).card : ℝ) ≤ b * ((rem G ∩ R p).card : ℝ) := by exact_mod_cast hp
      have size := card_le_card (inter_subset_left : rem G ∩ R p ⊆ rem G)
      refine ⟨insert p G,(card_insert_le ..).trans (Nat.succ_le_succ sz),?_⟩
      rw [left,card_sdiff_of_subset inter_subset_left,Nat.cast_sub size,pow_succ, ← mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_right prev non)
      have h := (div_le_iff₀ bp).mpr (cut.trans_eq (mul_comm ..))
      dsimp [q]; rw [mul_sub,mul_one,mul_one_div]; linarith
  obtain ⟨G,sz,small⟩ := iter (b*t)
  have qb : q^b < 1/2 := by
    have bnd : q ≤ exp (-1/(b:ℝ)) := by
      simpa [q,neg_div,sub_eq_add_neg,add_comm] using add_one_le_exp (-1/(b:ℝ))
    apply (pow_le_pow_left₀ non bnd b).trans_lt
    rw [← exp_nat_mul,show (b:ℝ)*(-1/b) = -1 by field_simp,exp_neg];
    simpa only [one_div] using (one_div_lt_one_div_of_lt (by norm_num)
      (by linarith [Real.exp_one_gt_d9] : (2:ℝ)<exp 1))
  have qpow := pow_lt_pow_left₀ qb (pow_nonneg non b) ht.ne'
  rw [pow_mul] at small
  have cnt : ((rem G).card : ℝ) < 1 := by
    have lim := mul_le_mul_of_nonneg_right
      (by exact_mod_cast domain : (Fintype.card (X × Y):ℝ) ≤ 2 ^ t)
      (pow_nonneg (pow_nonneg non b) t)
    have strict := mul_lt_mul_of_pos_left qpow (show 0 < (2:ℝ)^t by positivity)
    have one : (2:ℝ)^t*(1/2)^t = 1 := by rw [← mul_pow]; norm_num
    rw [one] at strict
    exact small.trans_lt (lim.trans_lt strict)
  have smallN : (rem G).card < 1 := by exact_mod_cast cnt
  have none := card_eq_zero.mp (by omega : (rem G).card = 0)
  refine ⟨G,sz,?_,?_⟩
  · intro x y; have inR : (x,y) ∈ G.biUnion R := by
      by_contra h; have mem : (x,y) ∈ rem G := mem_sdiff.mpr ⟨mem_univ _,h⟩; simp [none] at mem
    obtain ⟨p,hp,h⟩ := mem_biUnion.mp inR; exact ⟨p,hp,(mem_product.mp h).1,(mem_product.mp h).2⟩
  · intro p _ x hx y hy
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hx; obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
    exact mono _ _ hx' _ hy' _

end MathlibExt.Computability.CommunicationComplexity
