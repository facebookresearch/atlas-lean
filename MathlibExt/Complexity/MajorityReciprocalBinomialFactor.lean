/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Finset Real Filter
open scoped Topology

/-- **The reciprocal odd binomial moment admits a uniform two-sided estimate.**
For $X$ the count of heads in $m$ independent fair flips, put $B_m=E[1/(2X+1)]$.
Then $(m+1)B_m$ is at least $1-2^{-m-1}$, and exceeds that lower bound by at most
$4/(m+2)$. In particular it tends to one. The estimate applies to the binomial factor
in the odd-majority spectral norm formula; it does not identify a Fourier coefficient.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.26(b–c), p. 137, which asks for a binomial expectation
representation and asymptotics of the spectral norm of majority. The finite bounds and
normalized limit for the reciprocal binomial expectation appearing in that representation are
proved here; the Fourier identity itself is not claimed. -/
theorem majority_reciprocal_binomial_factor :
    let B := fun m : ℕ => (∑ j ∈ range (m+1), (m.choose j:ℝ)/(2*j+1))/2^m
    (∀ m : ℕ, 1-1/2^(m+1) ≤ (m+1:ℝ)*B m ∧ (m+1:ℝ)*B m ≤ 1-1/2^(m+1)+4/(m+2)) ∧
      Tendsto (fun m : ℕ => (m+1:ℝ)*B m) atTop (𝓝 1) := by
  intro B
  have pas (m j : ℕ) : ((m+1).choose (j+1):ℝ)*(j+1)=(m.choose j:ℝ)*(m+1) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m j).symm.trans (Nat.mul_comm ..)
  have sum1 m : (∑ j∈range (m+1),((m+1).choose (j+1):ℝ))=2^(m+1)-1 := by
    have t : (∑ j∈range ((m+1)+1),((m+1).choose j:ℝ))=2^(m+1) := by
      exact_mod_cast Nat.sum_range_choose (m+1)
    rw [sum_range_succ'] at t; simpa using (eq_sub_of_add_eq t)
  have all (m : ℕ) : 1-1/(2:ℝ)^(m+1) ≤ (m+1:ℝ)*B m ∧
      (m+1:ℝ)*B m ≤ 1-1/(2:ℝ)^(m+1)+4/(m+2) := by
    let basic j := ((m+1).choose (j+1):ℝ)/2
    let bonus j := ((m+2).choose (j+2):ℝ)/(m+2)
    let val j := (m+1:ℝ)*(m.choose j:ℝ)/(2*j+1)
    have low j : basic j ≤ val j := by
      have p := pas m j; dsimp [basic,val]; have z : 0<(2*j+1:ℝ) := by positivity
      apply (div_le_div_iff₀ (by norm_num) z).mpr
      nlinarith only [p,Nat.cast_nonneg ((m+1).choose (j+1)) (α := ℝ)]
    have high j : val j ≤ basic j+bonus j := by
      let A : ℝ := (m+1).choose (j+1)
      have nonneg : 0≤A := Nat.cast_nonneg _
      have v : val j=A*(j+1)/(2*j+1) := by
        dsimp [A,val]; rw [pas,mul_comm (m+1:ℝ)]
      have bb : bonus j=A/(j+2) := by
        dsimp only [bonus,A]; apply (div_eq_div_iff (by positivity) (by positivity)).mpr
        simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using pas (m+1) (j+1)
      rw [v,bb]; change _≤A/2+A/(j+2); field_simp
      nlinarith only [mul_nonneg nonneg (Nat.cast_nonneg j (α := ℝ))]
    have bval : (∑ j∈range (m+1),basic j)/2^m=1-1/(2:ℝ)^(m+1) := by
      dsimp only [basic]; rw [← sum_div,sum1,pow_succ]; field_simp
    have vval : (∑ j∈range (m+1),val j)/2^m=(m+1:ℝ)*B m := by
      dsimp [val,B]; simp_rw [mul_div_assoc,← mul_sum,mul_div_assoc]
    have bonusSum : (∑ j∈range (m+1),bonus j) / 2^m ≤ 4/(m+2:ℝ) := by
      have t := sum1 (m+1); rw [sum_range_succ'] at t
      have h : (∑ j∈range (m+1),((m+2).choose (j+2):ℝ)) ≤ 2^(m+2) := by
        linarith only [t,Nat.cast_nonneg ((m+2).choose 1) (α := ℝ)]
      dsimp only [bonus]; rw [← sum_div]; apply (div_le_iff₀ (by positivity)).mpr
      apply (div_le_iff₀ (by positivity)).mpr; convert h using 1; field_simp; ring
    rw [← bval,← vval]; constructor
    · gcongr; exact low _
    · have t := div_le_div_of_nonneg_right (sum_le_sum (s := range (m+1)) (fun j _ => high j))
          (show (0:ℝ)≤2^m by positivity)
      rw [sum_add_distrib,add_div] at t; linarith only [t,bonusSum]
  refine ⟨all,?_⟩
  have decay : Tendsto (fun m : ℕ => 1/(2:ℝ)^(m+1)) atTop (𝓝 0) := by
    simp only [one_div,← inv_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have linear : Tendsto (fun m : ℕ => 4/(m+2:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have lo := tendsto_const_nhds.sub decay (a := (1:ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using lo) (by simpa using lo.add linear)
    (fun m => (all m).1) (fun m => (all m).2)

end MathlibExt.Complexity
