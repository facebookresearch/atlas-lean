/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **Information gained by adding one level to a saturated Poisson counter.**
A counter for a Poisson count of rate $t>0$ displays exact counts below $k$ and reports one
overflow symbol from $k$ onward. Write $p_k$ for a count mass and $S_k$ for the overflow
chance. The derivative of $S_{k+1}$ is $p_k$. The Fisher information $J_k$ strictly rises
at every refinement, including from a counter with no exact levels. Its increment is
$p_k S_{k+1}/S_k$ times the squared difference of the two scores $k/t-1$ and $p_k/S_{k+1}$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (Poisson observation probabilities).
Proved here: the overflow derivative and the strict one-level Fisher information gain.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poisson_counter_refinement_gain (t : ℝ) (ht : 0 < t) :
    let w := fun (r : ℝ) (n : ℕ) => exp (-r)*r^n/n.factorial
    let S := fun r k => 1-∑ i ∈ range k,w r i
    let h := fun k : ℕ => if k=0 then 0 else w t (k-1)
    let J := fun k => (∑ i ∈ range k,w t i*((i:ℝ)/t-1)^2)+(h k)^2/S t k
    (∀ k,HasDerivAt (fun r => S r k) (h k) t ∧ 0<S t k) ∧ J 0=0 ∧
      StrictMono J ∧ ∀ k,J (k+1)-J k=w t k*S t (k+1)/S t k*((k:ℝ)/t-1-w t k/S t (k+1))^2 := by
  intro w S h J
  have wp n : 0<w t n := by dsimp only [w]; positivity
  have shift n : w t (n+1)*(n+1:ℝ)=t*w t n := by
    dsimp only [w]; rw [Nat.factorial_succ,pow_succ]; push_cast; field_simp
  have score n : h n-w t n=w t n*((n:ℝ)/t-1) := by
    cases n with
    | zero => simp [h]
    | succ n => simp only [h,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,Nat.cast_succ]
                field_simp; linear_combination -(shift n)
  have deriv n : HasDerivAt (fun r => w r n) (h n-w t n) t := by
    let e := ((hasDerivAt_id t).neg.exp.mul ((hasDerivAt_id t).pow n)).div_const (n.factorial:ℝ)
    convert e using 1
    · rfl
    rw [score]; dsimp [w]; cases n with
    | zero => simp
    | succ n => simp [pow_succ]; field_simp; ring
  have op k : S t k=w t k+S t (k+1) := by simp [S,sum_range_succ]; ring
  have ds k : HasDerivAt (fun r => S r k) (h k) t := by
    induction k with
    | zero => simpa [S,h] using (hasDerivAt_const t (1:ℝ))
    | succ k ih =>
      convert ih.sub (deriv k) using 1
      · funext r; simp [S,sum_range_succ]; ring
      · simp [h]
  have total : HasSum (w t) 1 := by
    have law := (NormedSpace.expSeries_div_hasSum_exp t).mul_left (exp (-t))
    convert law using 1
    · funext i; dsimp only [w]; ring
    · rw [←Real.exp_eq_exp_ℝ,←exp_add]; simp
  have summ k : Summable (fun i : ℕ => w t (i+k)) := (summable_nat_add_iff k).mpr total.summable
  have tails k : S t k=∑' j : ℕ,w t (j+k) := by
    have e := total.summable.sum_add_tsum_nat_add k; rw [total.tsum_eq] at e; dsimp [S]; linarith
  have spos k : 0<S t k := by
    rw [tails]; exact (summ k).tsum_pos (fun i => (wp _).le) 0 (wp _)
  have high (k : ℕ) : (k:ℝ)/t-1<w t k/S t (k+1) := by
    have pt (i : ℕ) : ((k:ℝ)+1)*w t (i+(k+1))≤t*w t (i+k) := by
      rw [←shift (i+k),←Nat.add_assoc]; push_cast
      nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (wp (i+k+1)).le]
    have z := ((summ (k+1)).mul_left ((k:ℝ)+1)).tsum_le_tsum pt ((summ k).mul_left t)
    rw [(summ (k+1)).tsum_mul_left,(summ k).tsum_mul_left] at z
    rw [←tails,←tails,op k] at z
    rw [lt_div_iff₀ (spos _)]; field_simp; nlinarith only [z,spos (k+1)]
  have gain (k : ℕ) : J (k+1)-J k=w t k*S t (k+1)/S t k*((k:ℝ)/t-1-w t k/S t (k+1))^2 := by
    have sc := score k; have hc : h k=w t k*((k:ℝ)/t-1)+w t k := by linarith only [sc]
    dsimp only [J]; rw [sum_range_succ,op k,hc]
    simp only [h,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
    have nz := add_pos (wp k) (spos (k+1)); field_simp [(spos _).ne',nz.ne']; ring
  refine ⟨fun k => ⟨ds k,spos k⟩,by simp [J,h],strictMono_nat_of_lt_succ ?_,gain⟩
  intro k; rw [←sub_pos,gain]; exact mul_pos (div_pos (mul_pos (wp k) (spos _)) (spos _))
    (sq_pos_of_ne_zero (sub_ne_zero.mpr (high k).ne))

end InformationTheory
