/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Conditional held-out risk after a common tape passes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53; §2.3.1, uniform sampling, p. 24. Vadhan gives a sufficient condition
for fixing one tape correct on every input. The held-out audit without replacement and dispersion
threshold are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.HeldOutTapeFailureShift
open Finset
variable {S I : Type*} [Fintype S] [Fintype I] [DecidableEq I]

/-- **Ordered pass-then-fail count.** For each tape, count ordered pairs of distinct
inputs on which the first input passes and the second fails, and sum these counts with the
real tape weights $p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53; §2.3.1, uniform sampling, p. 24. Vadhan studies tapes that work for
all inputs. Here only one input is used for validating the tape. -/
noncomputable def passFail (p : S → ℝ) (bad : S → Finset I) :=
  ∑ s,p s*(∑ i,∑ j,if i ∉ bad s ∧ j ∈ bad s ∧ i≠j then (1:ℝ) else 0)

/-- **Failure shift after a successful audit.** Let $p$ be real tape weights summing to one,
on $N\ge2$ inputs, and let $m$ and $v$ be the $p$-weighted mean and variance across tapes of
the number of failing inputs. The weighted pass-then-fail count is $m(N-m)-v$. If $m<N$, its
ratio $r$ to $(N-1)(N-m)$ satisfies $r-m/N=(m(N-m)-Nv)/(N(N-1)(N-m))$, and each of the three
signs of $r-m/N$ holds exactly when $v$ compares the opposite way with $m(1-m/N)$.

Reading, not proved here: for nonnegative weights, a tape drawn from $p$ is tested on a uniform
input and then on a distinct uniform input, and $r$ is read as the second failure rate given a
first pass. This uses the same tape twice and different inputs, not a fresh tape or repeated
testing of one input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.2, Proposition 3.5, p. 53; §2.3.1, uniform sampling, p. 24. Vadhan gives a sufficient
condition for one tape to work throughout an input length. The pass-conditioned held-out formula
and dispersion criterion are proved here. -/
theorem shift (p : S → ℝ) (bad : S → Finset I) (norm : ∑ s, p s = 1) (size : 2 ≤ Fintype.card I) :
    let N : ℝ := Fintype.card I; let K := fun s ↦ ((bad s).card:ℝ); let m := ∑ s,p s*K s
    let v := ∑ s,p s*(K s-m)^2; let rate := passFail p bad/((N-1)*(N-m))
    passFail p bad=m*(N-m)-v ∧ (m<N →
      rate-m/N=(m*(N-m)-N*v)/(N*(N-1)*(N-m)) ∧ (rate>m/N ↔ v<m*(1-m/N)) ∧
      (rate=m/N ↔ v=m*(1-m/N)) ∧ (rate<m/N ↔ m*(1-m/N)<v)) := by
  classical
  intro N K m v rate
  have count s : (∑ i,∑ j,if i ∉ bad s ∧ j ∈ bad s ∧ i≠j then (1:ℝ) else 0)=(N-K s)*K s := by
    have row i : (∑ j,if i ∉ bad s ∧ j ∈ bad s ∧ i≠j then (1:ℝ) else 0)=
        if i ∈ bad s then 0 else K s := by
      by_cases hi : i ∈ bad s
      · simp [hi]
      · rw [ite_eq_right hi]; have cell j : (if i ∉ bad s ∧ j ∈ bad s ∧ i≠j then (1:ℝ) else 0)=
            if j ∈ bad s then 1 else 0 := by by_cases h : j ∈ bad s <;> simp_all; grind
        simp_rw [cell]; simp [K]
    simp_rw [row]; rw [sum_ite]; simp only [sum_const_zero,zero_add,sum_const,nsmul_eq_mul]
    rw [show univ.filter (fun i ↦ i ∉ bad s)=(bad s)ᶜ by ext; simp,
      card_compl,Nat.cast_sub (card_le_univ _)]
  have pt s : p s*(K s-m)^2=p s*(K s)^2-2*m*(p s*K s)+p s*m^2 := by ring
  have vv : v=(∑ s,p s*(K s)^2)-m^2 := by
    dsimp only [v]; simp_rw [pt,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,norm]
    change _-2*m*m+1*m^2=_; ring
  have pw s : p s*((N-K s)*K s)=N*(p s*K s)-p s*(K s)^2 := by ring
  have eq : passFail p bad=m*(N-m)-v := by
    dsimp only [passFail]; simp_rw [count,pw,sum_sub_distrib,← mul_sum]
    change N*m-_= _; rw [vv]; ring
  refine ⟨eq,?_⟩; intro less
  have large : (2:ℝ)≤N := by dsimp [N]; exact_mod_cast size
  have n0 : 0<N := by linarith
  have n1 : 0<N-1 := by linarith
  have diff : rate-m/N=(m*(N-m)-N*v)/(N*(N-1)*(N-m)) := by dsimp [rate]; rw [eq]; field_simp; ring
  have den : 0<N*(N-1)*(N-m) := mul_pos (mul_pos n0 n1) (sub_pos.mpr less)
  have key : m*(N-m)-N*v=N*(m*(1-m/N)-v) := by field_simp
  rw [key] at diff
  have sign : (rate-m/N)*((N*(N-1)*(N-m))/N)=m*(1-m/N)-v := by rw [diff]; field_simp
  let f := (N*(N-1)*(N-m))/N
  have pos : 0<f := div_pos den n0
  change (rate-m/N)*f=m*(1-m/N)-v at sign
  refine ⟨by rwa [← key] at diff,?_,?_,?_⟩
  · calc rate>m/N ↔ 0<rate-m/N := sub_pos.symm
         _ ↔ 0<(rate-m/N)*f := (mul_pos_iff_of_pos_right pos).symm
         _ ↔ _ := by rw [sign,sub_pos]
  · rw [← sub_eq_zero,← sub_eq_zero (a := v),show v-m*(1-m/N)= -(m*(1-m/N)-v) by ring,
      neg_eq_zero,← sign,mul_eq_zero]; simp [pos.ne']
  · constructor
    · intro h; have nh := mul_neg_of_neg_of_pos (sub_neg.mpr h) pos; linarith
    · intro h; by_contra! no; have nh := mul_nonneg (sub_nonneg.mpr no) pos.le; linarith


end MathlibExt.Probability.HeldOutTapeFailureShift
