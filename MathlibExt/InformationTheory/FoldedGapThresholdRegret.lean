/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory

private noncomputable def gapLoss (x d : ℝ) :=
  (1-(1/2+x))^2 + if x≤d then (1+x-d)^2/2 else 1-(1+d-x)^2/2

private theorem gap_diff {x d : ℝ} (hd : 0 ≤ d) : gapLoss x d-gapLoss (d / 3) d =
    if x ≤ d then 3 / 2 * (x-d / 3) ^ 2 else 4 / 5 * x ^ 2-5 / 6 * (d-3 * x / 5) ^ 2 := by
  unfold gapLoss; rw [ite_eq_left (by linarith : d/3≤d)]; split_ifs <;> ring

/-- **An interior shift is least favorable for testing a folded uniform gap.**
Let $L(x,d)=(1/2-x)^2+(1+x-d)^2/2$ for $x\le d$ and $L(x,d)=(1/2-x)^2+1-(1+d-x)^2/2$
otherwise, and $R(x,d)=L(x,d)-L(d/3,d)$. For $0\le x\le1/6$ and $0\le d\le1/2$: $R(x,d)\ge0$,
with equality exactly at $x=d/3$, and $R(x,d)\le W(x)=\max(4x^2/5,\,3(1/6-x)^2/2)$. Both terms
are attained, $R(x,3x/5)=4x^2/5$ and $R(x,1/2)=3(1/6-x)^2/2$. The point
$a=1/(6(1+\sqrt{8/15}))\in(0,1/6)$ is the unique minimizer of $W$ on $[0,1/6]$, and there the
two attaining values tie.

Reading, not proved here: $L(x,d)$ is read as the sum of the two error probabilities of the test
that thresholds the absolute difference of two independent unit-uniform observations at $1/2+x$,
with one observation translated by $1/2+d$ under the alternative; $R$ is then the excess over
the best offset $d/3$ for known $d$, and $a$ the minimax offset.

Source: Polyanskiy and Wu, *Information Theory: From Coding to Learning*, author edition of
16 August 2024, §7.3, p. 122, for minimizing the sum of binary testing errors, and §2.4,
p. 29, for independent additive noise. Proved here: the folded-gap regret and least favorable
shifts for the bounded displacement family.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem folded_gap_threshold_regret :
    let L := fun x d : ℝ => (1-(1/2+x))^2 +
      if x≤d then (1+x-d)^2/2 else 1-(1+d-x)^2/2
    let R := fun x d => L x d-L (d/3) d
    let W := fun x : ℝ => max (4/5*x^2) (3/2*(1/6-x)^2)
    let a := 1/(6*(1+Real.sqrt (8/15)))
    a∈Set.Ioo (0:ℝ) (1/6) ∧
      (∀ x ∈ Set.Icc (0:ℝ) (1/6), ∀ d ∈ Set.Icc (0:ℝ) (1/2),
        0≤R x d ∧ (R x d=0 ↔ x=d/3) ∧ R x d≤W x) ∧
      (∀ x ∈ Set.Icc (0:ℝ) (1/6), R x (3*x/5)=4/5*x^2 ∧ R x (1/2)=3/2*(1/6-x)^2) ∧
      W a=4/5*a^2 ∧ R a (3*a/5)=R a (1/2) ∧
      ∀ x ∈ Set.Icc (0:ℝ) (1/6), W a≤W x ∧ (W x=W a ↔ x=a) := by
  let R := fun x d => gapLoss x d-gapLoss (d/3) d
  let W := fun x : ℝ => max (4/5*x^2) (3/2*(1/6-x)^2)
  let c := Real.sqrt (8/15); let a := 1/(6*(1+c))
  have cp : 0<c := Real.sqrt_pos.mpr (by norm_num)
  have cc : c^2=8/15 := Real.sq_sqrt (by norm_num)
  have ap : 0<a := by dsimp [a]; positivity
  have sum : a*(1+c)=1/6 := by dsimp [a]; field_simp
  have au : a<1/6 := by nlinarith only [sum,mul_pos ap cp]
  have cross : 3/2*(1/6-a)^2=4/5*a^2 := by
    rw [show 1/6-a=a*c by linarith only [sum]]; rw [mul_pow,cc]; ring
  have wa : W a=4/5*a^2 := by dsimp [W]; rw [cross,max_self]
  have ends (x : ℝ) (hx : x∈Set.Icc (0:ℝ) (1/6)) :
      R x (3*x/5)=4/5*x^2 ∧ R x (1/2)=3/2*(1/6-x)^2 := by
    dsimp [R]; rw [gap_diff (by linarith [hx.1] : 0≤3*x/5),gap_diff (by norm_num : (0:ℝ)≤1/2),
      ite_eq_left (by linarith [hx.2] : x≤1/2)]; split_ifs with h
    · have eq : x=0 := by linarith [hx.1]
      rw [eq]; constructor <;> ring
    · constructor <;> ring
  change a∈Set.Ioo (0:ℝ) (1/6) ∧ _
  refine ⟨⟨ap,au⟩,?_,ends,wa,(ends a ⟨ap.le,au.le⟩).1.trans
    (cross.symm.trans (ends a ⟨ap.le,au.le⟩).2.symm),?_⟩
  · intro x hx d hd; change 0≤R x d ∧ (R x d=0 ↔ x=d/3) ∧ R x d≤W x
    dsimp [R]; rw [gap_diff hd.1]; split_ifs with h
    · have g : 0≤3/2*(x-d/3)^2 := by positivity
      refine ⟨g,by simp [sub_eq_zero],?_⟩
      by_cases z : x≤d/3
      · apply le_trans _ (le_max_right _ _)
        have e := mul_self_le_mul_self (sub_nonneg.mpr z) (show d/3-x≤1/6-x by linarith [hd.2])
        nlinarith only [e]
      · apply le_trans _ (le_max_left _ _)
        have e := mul_self_le_mul_self (by linarith : 0≤x-d/3) (show x-d/3≤2*x/3 by linarith)
        nlinarith only [e,sq_nonneg x]
    · have xp : 0<x := by linarith [hd.1]
      have z : 0<4/5*x^2-5/6*(d-3*x/5)^2 := by
        nlinarith only [mul_nonneg hd.1 (show 0≤x-d by linarith),sq_pos_of_pos xp,sq_nonneg d]
      exact ⟨z.le,iff_of_false z.ne' (by linarith [hd.1]),
        le_trans (by nlinarith [sq_nonneg (d-3*x/5)])
        (le_max_left _ _)⟩
  · intro x hx; change W a≤W x ∧ (W x=W a ↔ x=a)
    by_cases e : x=a
    · rw [e]; simp
    have lt : W a<W x := by
      rw [wa]; rcases lt_or_gt_of_ne e with l|l
      · apply lt_of_lt_of_le _ (le_max_right _ _); rw [← cross]
        nlinarith only [mul_self_lt_mul_self (by linarith : 0≤1/6-a) (show 1/6-a<1/6-x by linarith)]
      · apply lt_of_lt_of_le _ (le_max_left _ _); nlinarith only [mul_self_lt_mul_self ap.le l]
    exact ⟨lt.le,iff_of_false lt.ne' e⟩

end InformationTheory
