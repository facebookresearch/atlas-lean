/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InformationTheory
open Finset

/-- **A restart coin factory raises odds to a power, with exact input cost.**
Start independent blocks from a coin of unknown bias $0<p<1$. A block accepts its first
face after $k+1$ identical tosses; seeing both faces triggers an immediate restart. An
accepted head has probability $p^{k+1}/(p^{k+1}+(1-p)^{k+1})$ in the eventual output.
The expected number of consumed tosses equals the mean single-round cost divided by the
per-round acceptance probability. For natural $k,n$, write $a=p^{k+1}+(1-p)^{k+1}$ and
$c=1+\sum_{i=1}^k(p^i+(1-p)^i)$, the mean single-round cost, which counts the first toss and then
each surviving homogeneous prefix. The cap of $n$ rounds multiplies both infinite sums by
$1-(1-a)^n$. For $k\ge 2$, early restart costs strictly less on average than reading full blocks:
$c/a<(k+1)/a$. Lean evaluates the geometric sums of this model; it does not construct a random
process.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §9.5, p. 172, discusses Bernoulli factories and finite-state simulation.
The homogeneous-block power-odds construction, finite truncation and early-restart cost
formulas are derived here, not the general finite-state realizability theorem.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem power_odds_coin_factory (p : ℝ) (hp : 0 < p) (hq : p < 1) (k : ℕ) :
    let H := p^(k+1)
    let T := (1-p)^(k+1)
    let r := 1-(H+T)
    let cost := 1 + ∑ i ∈ range k, (p^(i+1)+(1-p)^(i+1))
    let headMass := fun n : ℕ => ∑ j ∈ range n, r^j*H
    let tosses := fun n : ℕ => ∑ j ∈ range n, r^j*cost
    (∀ n, headMass n = (1-r^n)*(H/(H+T)) ∧ tosses n = (1-r^n)*(cost/(H+T))) ∧
      (∑' j : ℕ, r^j*H) = H/(H+T) ∧ (∑' j : ℕ, r^j*cost) = cost/(H+T) ∧
      (H/(H+T))/(1-H/(H+T)) = (p/(1-p))^(k+1) ∧
      (k ≥ 2 → cost/(H+T) < ((k:ℝ)+1)/(H+T)) := by
  intro H T r cost headMass tosses
  have pp : 0 < H := pow_pos hp _
  have qp : 0 < T := pow_pos (sub_pos.mpr hq) _
  have den := add_pos pp qp
  have hb : H ≤ p := by
    dsimp only [H]; rw [pow_succ]; nlinarith only
      [mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le hq.le (n:=k)) hp.le]
  have qle : 1-p ≤ 1 := by linarith
  have htb : T ≤ 1-p := by
    dsimp only [T]; rw [pow_succ]; exact mul_le_of_le_one_left
      (sub_nonneg.mpr hq.le) (pow_le_one₀ (sub_nonneg.mpr hq.le) qle)
  have rr : r ∈ Set.Ico (0:ℝ) 1 := ⟨by dsimp only [r]; linarith,by dsimp only [r]; linarith⟩
  have finite (v : ℝ) (n : ℕ) : (∑ j ∈ range n, r^j*v) = (1-r^n)*(v/(H+T)) := by
    rw [←sum_mul]; have e := geom_sum_mul r n
    change _ * ((1-(H+T))-1) = r^n-1 at e
    field_simp [den.ne']; linear_combination -v*e
  have inf (v : ℝ) : (∑' j : ℕ, r^j*v) = v/(H+T) := by
    rw [tsum_mul_right,tsum_geometric_of_lt_one rr.1 rr.2]; dsimp only [r]; ring_nf
  refine ⟨fun n => ⟨finite H n,finite cost n⟩,inf H,inf cost,?_,?_⟩
  · rw [div_pow]; change _ = H/T; field_simp [den.ne',qp.ne']; ring
  · intro hk; apply div_lt_div_of_pos_right _ den
    have each i : p^(i+1)+(1-p)^(i+1) ≤ 1 := by
      rw [pow_succ,pow_succ]
      have a := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le hq.le (n:=i)) hp.le
      have b := mul_le_mul_of_nonneg_right
        (pow_le_one₀ (sub_nonneg.mpr hq.le) qle (n:=i)) (sub_nonneg.mpr hq.le)
      linarith only [a,b]
    have strict : p^(1+1)+(1-p)^(1+1) < 1 := by
      change p^2+(1-p)^2 < 1; nlinarith only [mul_pos hp (sub_pos.mpr hq)]
    have small := sum_lt_sum (s:=range k) (g:=fun _ => (1:ℝ)) (fun i _ => each i)
      ⟨1,mem_range.mpr (by omega),strict⟩
    dsimp only [cost]; simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at small; linarith

end InformationTheory
