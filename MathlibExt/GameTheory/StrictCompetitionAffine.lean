/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.LemkeHowson
public import MathlibExt.Analysis.Convex.StdSimplexWeights
import Mathlib.Tactic

public section

namespace MathlibExt.GameTheory.StrictCompetition

open Convexity Finset LemkeHowsonWanted
variable {M N : Type*} [Fintype M] [Fintype N]

private noncomputable def two {K : Type*} [Fintype K] (a b : K) (t : Set.Icc (0 : ℝ) 1) :
    StdSimplex ℝ K := by
  classical
  exact StdSimplex.ofWeights
    (fun k => (if k = a then 1-t.val else 0) + (if k = b then t.val else 0))
    (fun k => add_nonneg (ite_nonneg (sub_nonneg.mpr t.2.2) le_rfl) (ite_nonneg t.2.1 le_rfl))
    (by simp [sum_add_distrib])

private theorem mean_two {K : Type*} [Fintype K] (a b : K) (t : Set.Icc (0 : ℝ) 1) (f : K → ℝ) :
    ∑ k, (two a b t).weights k * f k = (1-t.val)*f a + t.val*f b := by
  classical
  simp only [two,StdSimplex.ofWeights_weights,add_mul,ite_mul,zero_mul,sum_add_distrib]
  simp

private def box (A : M → N → ℝ) (lo hi : M × N) (t : ℝ) :=
  (1-t)*((1-t)*A lo.1 lo.2 + t*A lo.1 hi.2) + t*((1-t)*A hi.1 lo.2 + t*A hi.1 hi.2)

private theorem box_eq (A : M → N → ℝ) (lo hi : M × N) (t : Set.Icc (0 : ℝ) 1) :
    bilinPayoff A (two lo.1 hi.1 t) (two lo.2 hi.2 t) = box A lo hi t := by
  rw [bilinPayoff_eq_left,mean_two]
  have ev i : ∑ j, A i j * (two lo.2 hi.2 t).weights j =
      (1-t.val)*A i lo.2 + t.val*A i hi.2 := by
    simpa only [mul_comm] using mean_two lo.2 hi.2 t (A i)
  rw [ev,ev]; rfl

private theorem point (A : M → N → ℝ) (i : M) (j : N) :
    bilinPayoff A (StdSimplex.single i) (StdSimplex.single j) = A i j := by
  classical
  simp [bilinPayoff, StdSimplex.weights_single, Finsupp.single_apply, ite_mul, mul_ite]

variable [Nonempty M] [Nonempty N]

/-- **Strict competition on independent mixtures is affine zero-sum structure.** Two players
have finite nonempty action sets and real payoff tables $A$ and $-B$. Suppose every two pairs
of independent action lotteries give the same weak comparison for the expected entries of $A$
as for those of $B$ (so the players' actual payoff rankings are opposite, including ties).
Then there exist constants $c>0$ and $d$ such that $B_{ij}=cA_{ij}+d$ at every pure outcome.
The condition is tested on products of lotteries, not on all correlated distributions.

Source: I. Adler, C. Daskalakis and C. H. Papadimitriou, [*A Note on Strictly Competitive Games*](https://ieor.berkeley.edu/~ilan/ilans_pubs/zsgames_compt_2009.pdf),
WINE 2009, LNCS 5929, Theorem 1, pp. 471–474. -/
theorem affine_of_mixed_order (A B : M → N → ℝ)
    (order : ∀ (x x' : StdSimplex ℝ M) (y y' : StdSimplex ℝ N),
      bilinPayoff A x y ≤ bilinPayoff A x' y' ↔ bilinPayoff B x y ≤ bilinPayoff B x' y') :
    ∃ c d : ℝ, 0 < c ∧ ∀ i j, B i j = c*A i j + d := by
  classical
  let a (u : M × N) := A u.1 u.2
  let b (u : M × N) := B u.1 u.2
  have cmp (u v : M × N) : a u ≤ a v ↔ b u ≤ b v := by
    simpa [a,b,point] using order (.single u.1) (.single v.1) (.single u.2) (.single v.2)
  have tie (u v : M × N) (h : a u = a v) : b u = b v :=
    le_antisymm ((cmp u v).mp h.le) ((cmp v u).mp h.ge)
  obtain ⟨l,_,hl⟩ := exists_min_image (univ : Finset (M × N)) a univ_nonempty
  obtain ⟨h,_,hh⟩ := exists_max_image (univ : Finset (M × N)) a univ_nonempty
  simp only [mem_univ,true_implies] at hl hh
  by_cases const : a l = a h
  · refine ⟨1,b l-a l,zero_lt_one,fun i j => ?_⟩
    have e : a (i,j) = a l := le_antisymm ((hh _).trans const.ge) (hl _)
    change b (i,j) = 1 * a (i,j) + (b l - a l); rw [tie _ _ e,e]; ring
  have rangeA : a l < a h := lt_of_le_of_ne (hl _) const
  have rangeB : b l < b h := lt_of_not_ge fun e => rangeA.not_ge ((cmp h l).mpr e)
  let c := (b h-b l)/(a h-a l)
  let d := b l-c*a l
  let D (u : M × N) := b u-(c*a u+d)
  have dl : D l = 0 := by dsimp [D,d]; ring
  have dh : D h = 0 := by
    have hc : c*(a h-a l) = b h-b l := div_mul_cancel₀ _ (sub_ne_zero.mpr rangeA.ne')
    dsimp only [D,d]; linarith
  refine ⟨c,d,div_pos (sub_pos.mpr rangeB) (sub_pos.mpr rangeA),?_⟩
  obtain ⟨w,_,hw⟩ := exists_max_image (univ : Finset (M × N)) (fun u => |D u|) univ_nonempty
  simp only [mem_univ,true_implies] at hw
  suffices z : |D w| = 0 by
    intro i j; have hD := abs_nonpos_iff.mp ((hw (i,j)).trans z.le); exact sub_eq_zero.mp hD
  by_contra ne
  have pos : 0 < |D w| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm ne)
  have ends (u : M × N) (e : a w = a u) : D w = D u := by dsimp [D]; rw [tie _ _ e,e]
  have low : a l < a w := lt_of_le_of_ne (hl _) (by
    intro e; exact ne (by rw [ends l e.symm,dl,abs_zero]))
  have high : a w < a h := lt_of_le_of_ne (hh _) (by
    intro e; exact ne (by rw [ends h e,dh,abs_zero]))
  have start : box A l h 0 = a l := by simp [box,a]
  have stop : box A l h 1 = a h := by simp [box,a]
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (a := (0 : ℝ)) (b := 1) zero_le_one
    (f := box A l h) (by unfold box; fun_prop)
    (show a w ∈ Set.Icc _ _ by rw [start,stop]; exact ⟨low.le,high.le⟩)
  let τ : Set.Icc (0 : ℝ) 1 := ⟨t,ht⟩
  have eB : box B l h t = b w := by
    have lr := order (two l.1 h.1 τ) (.single w.1) (two l.2 h.2 τ) (.single w.2)
    have rl := order (.single w.1) (two l.1 h.1 τ) (.single w.2) (two l.2 h.2 τ)
    simp only [point,box_eq] at lr rl
    exact le_antisymm (lr.mp eq.le) (rl.mp eq.ge)
  have ident : D w = ((1-t)*t)*D (l.1,h.2) + (t*(1-t))*D (h.1,l.2) := by
    change box A l h t = A w.1 w.2 at eq
    change box B l h t = B w.1 w.2 at eB
    dsimp only [D,a,b] at dl dh ⊢; rw [← eB, ← eq]; unfold box
    linear_combination (1-t)^2*dl + t^2*dh
  have zt : 0 ≤ (1-t)*t := mul_nonneg (sub_nonneg.mpr ht.2) ht.1
  have tz : 0 ≤ t*(1-t) := by rwa [mul_comm]
  have bd := calc
    |D w| = |((1-t)*t)*D (l.1,h.2) + (t*(1-t))*D (h.1,l.2)| := congrArg abs ident
    _ ≤ _ := abs_add_le ..
    _ ≤ ((1-t)*t)*|D w| + (t*(1-t))*|D w| := by
      rw [abs_mul ((1-t)*t), abs_mul (t*(1-t)), abs_of_nonneg zt, abs_of_nonneg tz]
      exact add_le_add (mul_le_mul_of_nonneg_left (hw _) zt) (mul_le_mul_of_nonneg_left (hw _) tz)
  have less : (1-t)*t + t*(1-t) < 1 := by nlinarith [sq_nonneg (2*t-1)]
  nlinarith [mul_lt_mul_of_pos_right less pos]

end MathlibExt.GameTheory.StrictCompetition
