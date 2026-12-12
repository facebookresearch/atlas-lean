/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

namespace InformationTheory
open Finset

private theorem ordered_abs_three (a b c x : ℝ) :
    let lo := min (min a b) c
    let hi := max (max a b) c
    let m := max (min a b) (min (max a b) c)
    |x-a|+|x-b|+|x-c| = hi-lo+|x-m|+2*(max (lo-x) 0+max (x-hi) 0) := by
  intro lo hi m; dsimp only [lo,hi,m]; grind [abs_of_nonneg,abs_of_nonpos]

/-- **Median cumulative probabilities minimize transport loss for three candidate laws.**
On a finite ordered grid the transport cost along the line is the sum, over consecutive
cuts, of the cut length times the absolute difference of cumulative masses. For three
equally weighted candidate distributions the coordinatewise median cumulative profile is
itself nondecreasing and lies in the unit interval. It uniquely minimizes the sum of the
three profile distances for positive cut lengths. The minimum is the weighted total of
the three-profile ranges. The regret is the distance to the median plus twice the distance
outside the coordinatewise ranges. This statement works directly with the cut profiles.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §28.3, pp. 561–562 (Bayes risk).
Proved here: the ordered-profile median and regret formula.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ordered_cdf_bayes_median {I : Type*} [Fintype I] [Preorder I]
    (a b c w : I → ℝ) (hw : ∀ i, 0 < w i) :
    let law := fun f : I → ℝ => Monotone f ∧ ∀ i, f i ∈ Set.Icc 0 1
    let lo := fun i => min (min (a i) (b i)) (c i)
    let hi := fun i => max (max (a i) (b i)) (c i)
    let m := fun i => max (min (a i) (b i)) (min (max (a i) (b i)) (c i))
    let R := fun f : I → ℝ => ∑ i, w i*(|f i-a i|+|f i-b i|+|f i-c i|)
    let B := ∑ i, w i*(hi i-lo i)
    law a → law b → law c → law m ∧ R m=B ∧ ∀ f : I → ℝ,
      R f = B+(∑ i,w i*|f i-m i|)+2*(∑ i,w i*(max (lo i-f i) 0+max (f i-hi i) 0)) ∧
      B ≤ R f ∧ (R f=B ↔ f=m) := by
  intro law lo hi m R B aa bb cc
  have monot : law m := by
    constructor
    · intro i j h; dsimp only [m]; exact max_le_max (min_le_min (aa.1 h) (bb.1 h))
        (min_le_min (max_le_max (aa.1 h) (bb.1 h)) (cc.1 h))
    · intro i; dsimp only [m]; exact ⟨le_max_of_le_left (le_min (aa.2 i).1 (bb.2 i).1),
        max_le ((min_le_left _ _).trans (aa.2 i).2) ((min_le_right _ _).trans (cc.2 i).2)⟩
  have formula f : R f = B+(∑ i,w i*|f i-m i|)+2*(∑ i,w i*(max (lo i-f i) 0+max (f i-hi i) 0)) := by
    dsimp only [R,B]; rw [←sum_add_distrib,mul_sum,←sum_add_distrib]; apply sum_congr rfl
    intro i _; rw [ordered_abs_three]; dsimp only [lo,hi,m]; ring
  have inRange i : lo i ≤ m i ∧ m i ≤ hi i := by dsimp only [lo,hi,m]; grind
  have exactM : R m=B := by rw [formula]; simp [max_eq_right (sub_nonpos.mpr (inRange _).1),
                                                      max_eq_right (sub_nonpos.mpr (inRange _).2)]
  refine ⟨monot,exactM,?_⟩; intro f
  have absnn i : 0 ≤ w i*|f i-m i| := mul_nonneg (hw i).le (abs_nonneg _)
  have nn := sum_nonneg (s:=univ) fun i _ => absnn i
  have extra := sum_nonneg (s:=univ) fun i _ => mul_nonneg (hw i).le
    (add_nonneg (le_max_right (lo i-f i) 0) (le_max_right (f i-hi i) 0))
  refine ⟨formula f,by linarith only [formula f,nn,extra],⟨?_,fun eq => eq ▸ exactM⟩⟩
  intro h; have z : ∑ i,w i*|f i-m i| = 0 := by linarith only [formula f,nn,extra,h]
  funext i; have cell := (sum_eq_zero_iff_of_nonneg (fun i _ => absnn i)).mp z i (mem_univ _)
  exact sub_eq_zero.mp (abs_eq_zero.mp ((mul_eq_zero.mp cell).resolve_left (hw i).ne'))

end InformationTheory
