/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

namespace InformationTheory
open Real

private lemma strict_log_slack {x u : ℝ} (hx : 0 ≤ x) (hu : 0 < u) :
    0 ≤ u-x-x*log u-negMulLog x ∧ (u-x-x*log u-negMulLog x=0 ↔ x=u) := by
  rcases hx.eq_or_lt with z|xp
  · subst x; simp [hu.le,hu.ne,hu.ne']
  have e : u-x-x*log u-negMulLog x = x*((u/x-1)-log (u/x)) := by
    dsimp [negMulLog]; rw [log_div hu.ne' xp.ne']; field_simp; ring
  rw [e]; refine ⟨mul_nonneg xp.le (sub_nonneg.mpr (log_le_sub_one_of_pos (div_pos hu xp))),⟨?_,?_⟩⟩
  · intro h; by_contra ne
    have d : u/x ≠ 1 := fun e => ne ((div_eq_one_iff_eq xp.ne').mp e).symm
    exact (mul_pos xp (sub_pos.mpr (log_lt_sub_one_of_pos (div_pos hu xp) d))).ne' h
  · rintro rfl; simp [xp.ne']

/-- **The same golden ratio controls exact-cost binary words and entropy per unit cost.**
A zero costs one and a one costs two. Builds of cost $n+2$ come from prefixing zero to
cost $n+1$ words or one to cost $n$ words. The size of this exact-cost code lies between
$\varphi^n/\varphi$ and $\varphi^n$ at cost $n$. Independently, for iid letters with
one-probability $p$, entropy per unit cost is at most $\log\varphi$ nats. Equality holds
at exactly $p=1/\varphi^2$. Thus the counting bound has only constant multiplicative slack,
and its exponential base agrees with the optimum of the normalized entropy problem.

Sources:
- C. E. Shannon, *A Mathematical Theory of Communication*, Bell System Technical Journal 27
  (1948), Part I: §1, for counting symbol sequences of a given total duration by their last
  symbol and for their growth like $X_0^t$, where $X_0$ is the largest real root of
  $\sum_s X^{-t_s}=1$ (here durations $1$ and $2$ give $X_0=\varphi$); and Theorem 8 with
  Appendix 4, for the symbol probabilities $W^{-t_s}$ that maximize the entropy per unit time
  and for the maximum $\log W$.
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of
  August 16, 2024, §10.3, (10.12), p. 209, optimizes mean binary prefix length with ordinary
  unit-cost digits. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem fibonacci_cost_capacity :
    let words : ℕ → List (List Bool) := fun n =>
      (Nat.rec (motive := fun _ => List (List Bool) × List (List Bool))
        ([[]],[[false]]) (fun _ u =>
          (u.2, u.2.map (List.cons false) ++ u.1.map (List.cons true))) n).1
    let φ := Real.goldenRatio
    (∀ n, φ^n / φ ≤ (words n).length ∧ ((words n).length:ℝ) ≤ φ^n) ∧
      ∀ p ∈ Set.Icc (0:ℝ) 1, binEntropy p/(1+p) ≤ log φ ∧
        (binEntropy p/(1+p)=log φ ↔ p=1/φ^2) := by
  intro words φ
  have pos : 0 < φ := goldenRatio_pos
  have sqr : φ^2=φ+1 := goldenRatio_sq
  have big : 1 < φ := one_lt_goldenRatio
  have len (n : ℕ) : (words (n+2)).length = (words (n+1)).length + (words n).length := by
    change ((_ ++ _ : List (List Bool))).length = _
    rw [List.length_append,List.length_map,List.length_map]
  have pow (n : ℕ) : φ^(n+2)=φ^(n+1)+φ^n := by rw [pow_add,sqr,pow_succ]; ring
  constructor
  · intro n
    induction n using Nat.twoStepInduction with
    | zero =>
      rw [show (words 0).length = 1 by rfl,Nat.cast_one,pow_zero]
      exact ⟨(div_le_one pos).mpr big.le,le_rfl⟩
    | one =>
      rw [show (words 1).length = 1 by rfl,Nat.cast_one,pow_one,div_self pos.ne']
      exact ⟨le_rfl,big.le⟩
    | more n h₀ h₁ =>
      rw [len,pow,Nat.cast_add,add_div]; exact ⟨add_le_add h₁.1 h₀.1,add_le_add h₁.2 h₀.2⟩
  · intro p hp
    let a := 1/φ^2; let b := 1/φ
    have ap : 0 < a := one_div_pos.mpr (sq_pos_of_pos pos)
    have bp : 0 < b := one_div_pos.mpr pos
    have ab : a+b=1 := by dsimp only [a,b]; field_simp [pos.ne']; linarith only [sqr]
    have la : log a = -2*log φ := by simp [a,log_pow]
    have lb : log b = -log φ := by simp [b]
    have h₁ := strict_log_slack (x:=p) hp.1 ap
    have h₂ := strict_log_slack (x:=1-p) (sub_nonneg.mpr hp.2) bp
    rw [la] at h₁; rw [lb] at h₂
    have den : 0 < 1+p := by linarith [hp.1]
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    refine ⟨(div_le_iff₀ den).mpr (by linarith only [h₁.1,h₂.1,ab]),⟨?_,?_⟩⟩
    · intro eq; have e := (div_eq_iff den.ne').mp eq
      exact h₁.2.mp (by linarith only [h₁.1,h₂.1,ab,e])
    · intro e; change p=a at e; have f : 1-p=b := by linarith only [e,ab]
      apply (div_eq_iff den.ne').mpr; linarith only [h₁.2.mpr e,h₂.2.mpr f,ab]

end InformationTheory
