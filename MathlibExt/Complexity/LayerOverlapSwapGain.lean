/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Exact overlap gain from exchanging two predicted labels on a count layer.**
There are finitely many ordinary labels with positive odds, and two distinguished labels
with odds $a\le b$, both positive. Condition the product-weighted subset law on a fixed
total count $k$ of positive mass. A fixed list of ordinary labels is predicted together
with one distinguished label. For any target $h+1$ hits, predicting the second rather
than the first changes the tail by $(b-a)/Z$ times the ordinary weight of sets of size
$k-1$ with exactly $h$ ordinary hits (zero if $k=0$). The improvement is strict exactly
when $b>a$ and at least one such ordinary set can accompany one distinguished label.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.24, p. 237, asks about unequal independent bit biases. The
overlap-tail exchange identity after conditioning on the total count is proved here. -/
theorem layer_overlap_swap_gain {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (a b : ℝ) (pa : 0 < a) (ab : a ≤ b) (k h : ℕ) (S : Finset I) :
    let mass := fun (T : Finset I) (x y : Bool) => if T.card+x.toNat+y.toNat=k then
      (∏ i∈T,w i)*(if x then a else 1)*(if y then b else 1) else 0
    let Z := ∑ T,∑ x,∑ y,mass T x y
    let hit := fun j : Bool => (∑ T,∑ x,∑ y,if h+1≤(T∩S).card+(if j then y else x).toNat
      then mass T x y else 0)/Z
    let F := univ.filter (fun T : Finset I => T.card+1=k ∧ (T∩S).card=h)
    0<Z → hit true-hit false=(b-a)*(∑ T∈F,∏ i∈T,w i)/Z ∧ hit false≤hit true ∧
      (hit false<hit true ↔ a<b ∧ F.Nonempty) ∧ hit true≤1 := by
  classical
  intro mass Z hit F pz
  have wt (T : Finset I) : 0<(∏ i∈T,w i) := prod_pos (fun i _ => hw i)
  have nn T x y : 0≤mass T x y := by
    have ht := wt T; have pb := pa.trans_le ab; dsimp only [mass]; split_ifs <;> positivity
  let score (j : Bool) (T : Finset I) := ∑ x : Bool,∑ y : Bool,
    if h+1≤(T∩S).card+(if j then y else x).toNat then mass T x y else 0
  have cell T : score true T-score false T=
      if T.card+1=k ∧ (T∩S).card=h then (b-a)*(∏ i∈T,w i) else 0 := by
    dsimp only [score]; simp only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,
      Bool.toNat_true,Bool.toNat_false,Nat.add_zero]
    by_cases e : h=(T∩S).card
    · subst h; simp [mass]; split_ifs <;> ring
    · rcases lt_or_gt_of_ne e with l|l
      · have e₁ : h+1≤(T∩S).card := l
        simp [e₁,e₁.trans (Nat.le_succ _),(Ne.symm e)]
      · have e₁ : ¬h+1≤(T∩S).card := by omega
        have e₂ : ¬h+1≤(T∩S).card+1 := by omega
        simp [e₁,e₂,(Ne.symm e)]
  have eq : hit true-hit false=(b-a)*(∑ T∈F,∏ i∈T,w i)/Z := by
    change (∑ T,score true T)/Z-(∑ T,score false T)/Z=_
    rw [←sub_div,←sum_sub_distrib]; simp_rw [cell]; dsimp only [F]; rw [mul_sum,sum_filter]
  have weight : (0<∑ T∈F,∏ i∈T,w i) ↔ F.Nonempty := by
    constructor
    · contrapose!; intro no; simp [no]
    · exact fun ne => sum_pos (fun T _ => wt T) ne
  have n := sum_nonneg (s := F) (fun T _ => (wt T).le)
  refine ⟨eq,sub_nonneg.mp (eq ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr ab) n) pz.le),?_,?_⟩
  · rw [←sub_pos,eq,div_pos_iff_of_pos_right pz,mul_pos_iff,sub_pos,weight]
    simp only [not_lt.mpr (sub_nonneg.mpr ab),false_and,or_false]
  · apply (div_le_one pz).mpr; apply sum_le_sum; intro T _; apply sum_le_sum; intro x _
    apply sum_le_sum; intro y _; split_ifs <;> first | rfl | exact nn ..

end MathlibExt.Probability
