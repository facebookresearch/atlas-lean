/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Late changes in the preferred retry at a double-hit deadline

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan reduces failure by making fresh attempts. This
allocation decision seeks one success on each of two arms and compares only the last available
attempt.
-/

@[expose] public section
namespace MathlibExt.Probability.ResonantDoubleHitRetryBudget
open Set Filter

/-- **Advantage of spending the spare retry on the weaker task.**
Single attempts on the two independent tasks fail with chances $p$ and $p^2$.
At depth $j$ they have already been allocated $2j+d$ and $j+d$ trials. The
score is the probability of obtaining a success on both tasks with an extra
weak trial, less that probability with an extra strong trial. Attempts for
either task are independent. Counts are budgets, not observed successes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan amplifies success by independently repeating a
trial. We compare marginal changes of a joint success probability under two competing uses of one
retry. -/
noncomputable def gain (p : ℝ) (d j : ℕ) :=
  let i := 2*j+d; let k := 2*j+2*d
  p^i*(1-p)*(1-p^k)-p^k*(1-p^2)*(1-p^i)

private theorem factor (p : ℝ) (d j : ℕ) : gain p d j=
    (1-p)*p^(2*j+d)*(1-p^d*(1+p)+p^(2*j+2*d+1)) := by
  dsimp only [gain]; rw [pow_succ,show 2*j+2*d=2*j+d+d by omega,pow_add p (2*j+d) d]; ring

/-- **A resonant marginal retry changes direction arbitrarily late above its critical rate.**
For every positive integer offset $d$ there is a unique interior failure
probability $c$ solving $c^d(1+c)=1$. At or below it the spare weak retry is
strictly better at every finite depth. Strictly above it the strong retry is
better at every sufficiently large depth. For any prescribed finite depth and
positive tolerance there is a rate within that tolerance above $c$ where the
weak retry still wins at all depths through the prescribed one. The statement
compares the two specified budgets, not all allocations of that total effort.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, independent repetitions, pp. 22–23. Vadhan analyzes the effect of repeated fresh trials.
The finite versus eventual ranking under a square relationship of the two failure rates is
obtained here. -/
theorem boundary (d : ℕ) (offset : 0 < d) :
    ∃ c∈Ioo (0:ℝ) 1,c^d*(1+c)=1 ∧
      (∀ p∈Ioo (0:ℝ) 1,p^d*(1+p)=1 → p=c) ∧
      (∀ p∈Ioo (0:ℝ) 1,p≤c → ∀ j,0<gain p d j) ∧
      (∀ p∈Ioo (0:ℝ) 1,c<p → ∃ J,∀ j≥J,gain p d j<0) ∧
      ∀ N : ℕ,∀ ε>0,∃ p∈Ioo c (min 1 (c+ε)),∀ j≤N,0<gain p d j := by
  let f := fun p : ℝ ↦ p^d*(1+p)
  have cf : Continuous f := by dsimp [f]; fun_prop
  obtain ⟨c,hc,ec⟩ := intermediate_value_Icc (f:=f) (by norm_num : (0:ℝ)≤1) cf.continuousOn
    (show (1:ℝ)∈Icc (f 0) (f 1) by norm_num [f,zero_pow offset.ne'])
  have pc : 0<c := lt_of_le_of_ne hc.1 (fun z ↦ by
    rw [←z] at ec; norm_num [f,zero_pow offset.ne'] at ec)
  have lc : c<1 := lt_of_le_of_ne hc.2 (fun z ↦ by rw [z] at ec; norm_num [f] at ec)
  have mono (x y : ℝ) (px : 0<x) (lt : x<y) : f x<f y := by
    dsimp only [f]; have a := pow_lt_pow_left₀ lt px.le offset.ne'
    apply (mul_lt_mul_of_pos_right a (show 0<1+x by linarith)).trans_le
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos (px.trans lt) _).le
  have first (p : ℝ) (hp : p∈Ioo (0:ℝ) 1) (small : p≤c) (j : ℕ) : 0<gain p d j := by
    have fcap : f p≤1 := by
      rcases small.eq_or_lt with e|e
      · rw [e,ec]
      · exact (mono _ _ hp.1 e).le.trans_eq ec
    rw [factor]; apply mul_pos (mul_pos (sub_pos.mpr hp.2) (pow_pos hp.1 _))
    change 0<1-f p+p^_; linarith only [fcap,pow_pos hp.1 (2*j+2*d+1)]
  refine ⟨c,⟨pc,lc⟩,ec,?_,first,?_,?_⟩
  · intro p hp eq; change f p=1 at eq; rcases lt_trichotomy p c with l|l|l
    · linarith only [mono _ _ hp.1 l,eq,ec]
    · exact l
    · linarith only [mono _ _ pc l,eq,ec]
  · intro p hp lt; have above := mono _ _ pc lt; rw [ec] at above
    obtain ⟨J,h⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.1.le
        hp.2).eventually_lt_const (sub_pos.mpr above))
    refine ⟨J,fun j hj ↦ ?_⟩
    rw [factor]
    apply mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hp.2) (pow_pos hp.1 _))
    have e := h (2*j+2*d+1) (by omega); change 1-f p+p^_<0; linarith only [e]
  · intro N ε pe; let term := fun p : ℝ ↦ 1-f p+p^(2*N+2*d+1)
    have ct : Continuous term := by dsimp [term,f]; fun_prop
    have good : 0<term c := by dsimp only [term]; rw [ec]; linarith only [pow_pos pc (2*N+2*d+1)]
    obtain ⟨δ,pδ,near⟩ := Metric.eventually_nhds_iff.mp (continuousAt_const.eventually_lt
        ct.continuousAt good)
    have room : c < min (min 1 (c+ε)) (c+δ) := lt_min (lt_min lc (by linarith)) (by linarith)
    obtain ⟨p,lp,pl⟩ := exists_between room
    have close := lt_min_iff.mp pl
    have hp : p∈Ioo (0:ℝ) 1 := ⟨pc.trans lp,(lt_min_iff.mp close.1).1⟩
    have dist : dist p c < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr lp)]; linarith only [close.2]
    have z := near dist
    refine ⟨p,⟨lp,close.1⟩,fun j hj ↦ ?_⟩; rw [factor]
    apply mul_pos (mul_pos (sub_pos.mpr hp.2) (pow_pos hp.1 _))
    have e : p^(2*N+2*d+1)≤p^(2*j+2*d+1) := by
      exact pow_le_pow_of_le_one hp.1.le hp.2.le (by omega)
    dsimp only [term] at z; change 0<1-f p+p^_; linarith only [e,z]

end MathlibExt.Probability.ResonantDoubleHitRetryBudget
