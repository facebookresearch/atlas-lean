/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **Two-time silence identifies the duration law of discrete Poisson pulses.**
At each integer start time, length-$l$ pulses have their own independent Poisson stream of
rate $z_{l-1}$, with $1\le l\le N$. A length-$l$ pulse can cover either of two probes at
lag $h$ from $l+\min(h,l)$ start times. Thus the joint silence probabilities $P_h$ depend
on lag, not on the absolute probe times. Write $D_h=\log P_h-\log P_{h+1}$. Then
$D_0$ is the total arrival rate and $D_j-D_{j+1}$ is the length-$(j+1)$ rate. Conversely,
for a positive table constant from $N$ onward with $P_N=P_0^2$, nonnegative recovered
rates are necessary and sufficient for realizability. Only pairwise silence is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.12, p. 177 (the zero-count probability of a Poisson variable).
Proved here: bounded pulse-duration recovery and its range from lagged two-probe silence.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem pulse_duration_silence_inverse (N : ℕ) (P : ℕ → ℝ) (pos : ∀ h, 0 < P h)
    (plateau : ∀ h, N ≤ h → P h = P N) (far : P N = (P 0) ^ 2) :
    let obs := fun (z : ℕ → ℝ) (h : ℕ) => exp (-(∑ j ∈ range N,z j*(j+1+min h (j+1):ℕ)))
    let D := fun h => log (P h)-log (P (h+1))
    let rate := fun j => D j-D (j+1)
    (∀ z : ℕ → ℝ,(∀ h,obs z h=P h) ↔ ∀ j<N,z j=rate j) ∧
      ((∃ z : ℕ → ℝ,(∀ j<N,0≤z j) ∧ ∀ h,obs z h=P h) ↔ ∀ j<N,D (j+1)≤D j) ∧
      D 0=∑ j ∈ range N,rate j := by
  intro obs D rate
  let delta := fun (z : ℕ → ℝ) h => log (obs z h)-log (obs z (h+1))
  have step (z : ℕ → ℝ) h : delta z h=∑ j ∈ range N,if h ≤ j then z j else 0 := by
    dsimp only [delta,obs]; rw [log_exp,log_exp,neg_sub_neg,←sum_sub_distrib]
    apply sum_congr rfl; intro j _
    by_cases e : h ≤ j
    · simp [e,min_eq_left (by omega : h ≤ j+1)]; ring
    · simp [e,min_eq_right (by omega : j+1≤h+1),min_eq_right (by omega : j+1≤h)]
  have sec (z : ℕ → ℝ) i (hi : i<N) : delta z i-delta z (i+1)=z i := by
    rw [step,step,←sum_sub_distrib]
    have pt j : (if i ≤ j then z j else 0)-(if i+1≤j then z j else 0)=
        (if j=i then z i else 0) := by split_ifs <;> first | omega | subst_vars; ring
    simp_rw [pt]; simp [hi]
  have flat h (hh : N ≤ h) : D h=0 := by
    dsimp only [D]; rw [plateau h hh,plateau (h+1) (by omega),sub_self]
  have agree (z : ℕ → ℝ) (hz : ∀ j<N,z j=rate j) : ∀ h,delta z h=D h := by
    have high h (hn : N ≤ h) : delta z h=D h := by
      rw [flat h hn,step]; apply sum_eq_zero; intro i hi
      simp [show ¬ h ≤ i by have := mem_range.mp hi; omega]
    have down k (hk : k≤N) : delta z (N-k)=D (N-k) := by
      induction k with
      | zero => simpa using high N le_rfl
      | succ k ih =>
        let j := N-(k+1); have ji : j<N := by dsimp [j]; omega
        have prev := ih (by omega); rw [show N-k=j+1 by dsimp [j]; omega] at prev
        have e := sec z j ji; rw [hz j ji] at e; dsimp only [rate] at e; linarith only [e,prev]
    intro h; rcases le_total N h with hi|lo
    · exact high _ hi
    · simpa [Nat.sub_sub_self lo] using down (N-h) (Nat.sub_le ..)
  have inv z : (∀ h,obs z h=P h) ↔ ∀ j<N,z j=rate j := by
    constructor
    · intro fit j hj; rw [←sec z j hj]; simp only [delta,fit,D,rate]
    · intro hz; have same h : log (obs z h)-log (P h)=log (obs z 0)-log (P 0) := by
                    induction h with
                    | zero => rfl
                    | succ h ih =>
                      have e := agree z hz h; dsimp only [delta,D] at e; linarith only [ih,e]
      have twice : log (obs z N)=2*log (obs z 0) := by
        simp only [obs,log_exp,Nat.zero_min,Nat.add_zero]; rw [mul_neg,mul_sum]
        congr 1; exact sum_congr rfl fun j hj => by
          rw [min_eq_right (mem_range.mp hj)]; push_cast; ring
      have zN : log (P N)=2*log (P 0) := by rw [far,log_pow]; norm_num
      have edge := same N; rw [twice,zN] at edge
      intro h; apply (Real.log_injOn_pos (exp_pos _) (pos h)); linarith only [same h,edge]
  refine ⟨inv,⟨?_,?_⟩,?_⟩
  · rintro ⟨z,nn,ok⟩ j hj
    have e := (inv z).mp ok j hj; have nz := nn j hj; rw [e] at nz; exact sub_nonneg.mp nz
  · intro ok; exact ⟨rate,fun j hj => sub_nonneg.mpr (ok j hj),(inv rate).mpr (fun _ _ => rfl)⟩
  · rw [←agree rate (fun _ _ => rfl) 0,step]; simp

end InformationTheory
