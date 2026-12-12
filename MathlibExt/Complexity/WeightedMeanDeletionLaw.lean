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

/-- **The unique randomized deletion that preserves all weighted means.**
On at least two finite labels with positive weights $w_i$ and total weight $W$,
delete one label and recompute the weighted mean on the others. One distribution of
the deleted label leaves the expected result equal to the original mean for every
real score vector: delete $i$ with probability $(W-w_i)/((n-1)W)$. In particular
uniform deletion has this simultaneous unbiasedness property exactly when all the
original weights coincide. No score values are observed to choose the deletion.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about a random subset layer and a
permutation-prefix sampling rule. The simultaneous weighted-mean-preserving deletion law is
proved here. -/
theorem weighted_mean_deletion_law {I : Type*} [Fintype I] (w : I → ℝ) (pw : ∀ i, 0 < w i)
    (size : 2 ≤ Fintype.card I) :
    let n := (Fintype.card I:ℝ)
    let W := ∑ i,w i
    let mean := fun f : I → ℝ => (∑ i,w i*f i)/W
    let rest := fun (f : I → ℝ) i => ((∑ j,w j*f j)-w i*f i)/(W-w i)
    let law := fun i => (W-w i)/((n-1)*W)
    let ok := fun d : I → ℝ => ∀ f,(∑ i,d i*rest f i)=mean f
    (∀ i,0<law i) ∧ (∑ i,law i)=1 ∧ (∀ d,ok d ↔ d=law) ∧
      (ok (fun _ => 1/n) ↔ ∀ i j,w i=w j) := by
  classical
  intro n W mean rest law ok
  have n2 : 2≤n := by dsimp only [n]; exact_mod_cast size
  have nn : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have pos : 0<W := sum_pos (fun i _ => pw _) univ_nonempty
  have width : 0<(n-1)*W := mul_pos (by linarith only [n2]) pos
  have rem i : 0<W-w i := by
    have count := card_erase_add_one (mem_univ i); rw [card_univ] at count
    have non : (univ.erase i).Nonempty := card_pos.mp (by omega)
    have h := sum_pos (s := univ.erase i) (fun j _ => pw j) non
    linarith only [h,sum_erase_add univ w (mem_univ i)]
  have eq : (∑ i,law i)=1 := by
    dsimp only [law]; rw [←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (n*W-W)/((n-1)*W)=1; apply (div_eq_iff width.ne').mpr; ring
  have works : ok law := by
    intro f; let A := ∑ i,w i*f i
    have cell i : law i*rest f i=(A-w i*f i)/((n-1)*W) := by
      dsimp only [law,rest,A]; field_simp [(rem i).ne',width.ne']
    simp_rw [cell,←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul]
    change (n*A-A)/((n-1)*W)=A/W; field_simp [(show n-1≠0 by linarith only [n2]),pos.ne']
  have characterize d : ok d ↔ d=law := by
    refine ⟨fun h => ?_,fun e => e ▸ works⟩
    let a := fun i => d i/(W-w i)
    have delta j : (∑ i,a i)-a j=1/W := by
      let f := fun i => if i=j then (1:ℝ) else 0
      have z := h f; have sf : (∑ i,w i*f i)=w j := by simp [f,mul_ite]
      have each i : d i*rest f i=w j*(a i-(if i=j then a i else 0)) := by
        dsimp only [rest]; rw [sf]; dsimp only [f,a]; split_ifs with e
        · subst i; ring
        · ring
      dsimp only [mean] at z
      rw [sf,sum_congr rfl (fun i _ => each i),←mul_sum,sum_sub_distrib] at z
      simp only [sum_ite_eq',mem_univ,ite_true] at z
      apply mul_left_cancel₀ (pw j).ne'; convert z using 1; ring
    have const i j : a i=a j := by linarith only [delta i,delta j]
    funext j; have z := delta j
    have su : (∑ i,a i)=n*a j := by
      rw [sum_congr rfl (fun i _ => const i j),sum_const,nsmul_eq_mul,card_univ]
    rw [su] at z; dsimp only [a] at z; apply (eq_div_iff width.ne').mpr
    field_simp [(rem j).ne',pos.ne'] at z; linarith only [z]
  refine ⟨fun i => div_pos (rem i) width,eq,characterize,?_⟩
  rw [characterize]; constructor
  · intro e i j; have v := (congrFun e i).symm.trans (congrFun e j); dsimp only [law] at v
    have u := (div_left_inj₀ width.ne').mp v; linarith only [u]
  · intro e; funext i; have z : W=n*w i := by
      dsimp only [W]; rw [sum_congr rfl (fun j _ => e j i),sum_const,nsmul_eq_mul,card_univ]
    dsimp only [law]; rw [z]
    field_simp [(pw i).ne',(show n≠0 by linarith only [n2]),(show n-1≠0 by linarith only [n2])]

end MathlibExt.Probability
