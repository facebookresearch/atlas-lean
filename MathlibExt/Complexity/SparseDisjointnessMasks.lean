/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma count_box {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    (univ.filter (fun R : Finset α => S ⊆ R)).card = 2^Sᶜ.card := by
  classical
  let e : ↥(univ.filter (fun R : Finset α => S ⊆ R)) ≃ Finset (↥Sᶜ) := {
    toFun := fun R => univ.filter fun i => i.val ∈ R.val
    invFun := fun Q => ⟨S ∪ Q.image Subtype.val,mem_filter.mpr ⟨mem_univ _,subset_union_left⟩⟩
    left_inv := by
      intro R; apply Subtype.ext; ext i
      simp only [mem_union,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro (h|⟨j,h,rfl⟩)
        · exact (mem_filter.mp R.property).2 h
        · exact h
      · intro h; by_cases s : i ∈ S
        · exact Or.inl s
        · exact Or.inr ⟨⟨i,mem_compl.mpr s⟩,h,rfl⟩
    right_inv := by intro Q; ext i; simp [mem_compl.mp i.property] }
  simpa only [Fintype.card_coe,Fintype.card_finset] using Fintype.card_congr e

private lemma round_avg {α : Type*} [Fintype α] [DecidableEq α] (X Y : Finset α)
    (dis : Disjoint X Y) :
    (𝔼 R : Finset α, ((X ∩ (Y ∪ R)).card:ℝ)) = X.card / 2 := by
  classical
  have eq R : X ∩ (Y ∪ R) = X ∩ R := by
    ext i; simp only [mem_inter,mem_union]; grind [Finset.disjoint_left]
  have coin (i : α) : (𝔼 R : Finset α, if i ∈ R then (1:ℝ) else 0) = 1/2 := by
    rw [Fintype.expect_eq_sum_div_card,sum_boole,show univ.filter (fun R : Finset α => i ∈ R) =
      univ.filter (fun R => ({i} : Finset α) ⊆ R) by ext; simp,count_box]
    simp only [Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
    have len := card_compl_add_card ({i} : Finset α); rw [card_singleton] at len
    rw [← len,pow_succ]; field_simp
  have size (R : Finset α) : ((X ∩ R).card:ℝ) = ∑ i ∈ X, if i ∈ R then 1 else 0 := by simp
  simp_rw [eq,size,expect_sum_comm,coin]; simp [div_eq_mul_inv]

/-- **Finite-budget communication charge for public-mask disjointness.** On two subsets of a
finite universe, charge two units when a set is empty or no rounds remain. Otherwise charge
two plus twice the sum of the current sizes, independently sample two uniform masks, force
each mask to contain its owner's set, and continue with the intersections with the opposite
masks. The value is the resulting expected total charge.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 3, Claims 3.1–3.2 and Figure 3.4, pp. 46–47.
This is the finite-horizon cost recurrence used to bound the protocol. -/
noncomputable def charge {α : Type*} [Fintype α] [DecidableEq α] : ℕ → Finset α → Finset α → ℝ
  | 0,_,_ => 2
  | r+1,X,Y => if X = ∅ ∨ Y = ∅ then 2 else
    2+2*(X.card+Y.card:ℝ) + 𝔼 M : Finset α, 𝔼 N : Finset α, charge r (X ∩ (Y ∪ N)) (Y ∩ (X ∪ M))

/-- **Public masks for sparse disjointness.** A uniform mask is a random subset of a finite
universe, all subsets equally likely. For a given set $X$, try independent masks until one
contains $X$. Its one-based index has expectation $2^{|X|}$. Conditional on containing $X$,
a mask keeps each element outside $X$ with probability $1/2$. For disjoint inputs $X,Y$ this
halves both expected residual sizes when each player intersects their set with the other's
mask. For any finite round budget, charging $2+2(|X|+|Y|)$ per active round and two at
termination gives expected total charge at most $6(|X|+|Y|)+2$. A round is active only when
both inputs are nonempty; the bound is for the charge, not a fixed transcript length.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 3, Claims 3.1–3.2 and Figure 3.4, pp. 46–47.
The finite-budget charge uses the expected round costs in the proof of Claim 3.2. -/
theorem public_mask_cost {α : Type*} [Fintype α] [DecidableEq α] (X Y : Finset α)
    (dis : Disjoint X Y) :
    let p := ((univ.filter fun R : Finset α => X ⊆ R).card:ℝ)/Fintype.card (Finset α)
    p = 1/2^X.card ∧ (∑' j : ℕ, ((j:ℝ)+1)*(1-p)^j*p) = 2^X.card ∧
      (𝔼 R : Finset α, ((X ∩ (Y ∪ R)).card:ℝ)) = X.card/2 ∧
      ∀ d, charge d X Y ≤ 6*(X.card+Y.card:ℝ)+2 := by
  classical
  intro p
  have eq : p = 1/2^X.card := by
    dsimp only [p]; rw [count_box,Fintype.card_finset]; push_cast
    rw [← card_compl_add_card X,pow_add]; field_simp
  have pp : 0 < p := eq ▸ by positivity
  have p1 : p ≤ 1 := by
    rw [eq]; exact one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num))
      |>.trans_eq (by simp)
  have q0 : 0 ≤ 1-p := sub_nonneg.mpr p1
  have hh : ‖1-p‖ < 1 := by rw [Real.norm_eq_abs,abs_of_nonneg q0]; linarith
  have sum := ((hasSum_coe_mul_geometric_of_norm_lt_one hh).add
    (hasSum_geometric_of_lt_one q0 (by linarith))).mul_right p
  have waiting : (∑' j : ℕ, ((j:ℝ)+1)*(1-p)^j*p) = 2^X.card := by
    have rewrite (j : ℕ) : ((j:ℝ)+1)*(1-p)^j*p = ((j:ℝ)*(1-p)^j + (1-p)^j)*p := by ring
    simp_rw [rewrite]; rw [sum.tsum_eq,show 1-(1-p) = p by ring]
    calc ((1-p)/p^2 + p⁻¹)*p = 1/p := by field_simp; ring
         _ = _ := by rw [eq]; simp
  refine ⟨eq,waiting,round_avg X Y dis,?_⟩
  have bound (d : ℕ) (U V : Finset α) (dj : Disjoint U V) :
      charge d U V ≤ 6*(U.card+V.card:ℝ)+2 := by
    induction d generalizing U V with
    | zero =>
      dsimp [charge]
      linarith [(show (0:ℝ) ≤ U.card by positivity),(show (0:ℝ) ≤ V.card by positivity)]
    | succ d ih =>
      rw [charge]; split
      · linarith [(show (0:ℝ) ≤ U.card by positivity),(show (0:ℝ) ≤ V.card by positivity)]
      · rename_i h
        have up := expect_le_expect (s := univ) (fun M _ => expect_le_expect (s := univ) (fun N _ =>
          ih (U ∩ (V ∪ N)) (V ∩ (U ∪ M)) (dj.mono inter_subset_left inter_subset_left)))
        simp only [expect_add_distrib, ← mul_expect,Fintype.expect_const,
          round_avg U V dj,round_avg V U dj.symm] at up
        have u := card_pos.mpr (nonempty_iff_ne_empty.mpr (not_or.mp h).1)
        have v := card_pos.mpr (nonempty_iff_ne_empty.mpr (not_or.mp h).2)
        have u' : (1:ℝ) ≤ U.card := by exact_mod_cast u
        have v' : (1:ℝ) ≤ V.card := by exact_mod_cast v
        linarith
  exact fun d => bound d X Y dis

end MathlibExt.Computability.CommunicationComplexity
