/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Five-adic logarithm and exponential to precision 3125 -/

namespace MetaMathlibExt
open Filter Topology PadicInt
local instance faloeaierInst1 : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev K := ℚ_[5]
private lemma normP : ‖(5:K)‖=1/5 := by simpa using Padic.norm_p (p:=5)
private lemma bound {x : K} {d n m k : ℕ} (hm : m ≠ 0) (X : ‖x‖ = (5 : ℝ) ^ (-(d : ℤ)))
    (H : k + multiplicity 5 m ≤ d * n) : ‖x^n/(m:K)‖≤(5:ℝ)^(-(k:ℤ)) := by
  rw [norm_div,norm_pow,X,Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm),
    Padic.valuation_natCast,← zpow_natCast,← zpow_mul,Nat.cast_ofNat,
    ← zpow_sub₀ (by norm_num : (5:ℝ)≠0)]
  apply zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤5)
  have h' : (k:ℤ)+multiplicity 5 m ≤ (d:ℤ)*n := by exact_mod_cast H
  linarith

private lemma sums (f : ℕ → K)
    (B : ∀ n, 0 < n → ‖f n‖ ≤ (5 : ℝ) ^ (-((n / 2 : ℕ) : ℤ))) : Summable f := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  have T : Tendsto (fun n : ℕ ↦ n/2) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun a ↦ ⟨2*a,by intro k h; omega⟩)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun n hn ↦ B n hn)
  simp only [zpow_neg,zpow_natCast,← inv_pow]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (5:ℝ)⁻¹<1)).comp T

private lemma tail (f : ℕ → K) (n : ℕ) (h : ∀ j, n ≤ j → ‖f j‖ ≤ (5 : ℝ) ^ (-5 : ℤ)) :
    ‖∑' i : ℕ, f (i+n)‖≤(5:ℝ)^(-5:ℤ) := (IsUltrametricDist.norm_tsum_le _).trans
      (ciSup_le (fun i ↦ h _ (by omega)))

private lemma residue (x : K) (a : ℕ) (H : ‖x - a‖ ≤ (5 : ℝ) ^ (-5 : ℤ)) :
    ∃ z : ℤ_[5], (z:K)=x ∧ toZModPow 5 z=a := by
  have A : ‖(a:K)‖≤1 := by exact_mod_cast Padic.norm_int_le_one (p:=5) (a:ℤ)
  let z : ℤ_[5] := ⟨x,by
    rw [← sub_add_cancel x (a:K)]; apply (Padic.nonarchimedean ..).trans
    exact max_le (H.trans (by norm_num)) A⟩
  refine ⟨z,rfl,?_⟩; rw [← map_natCast (toZModPow 5) a,← sub_eq_zero,← map_sub,
    ← RingHom.mem_ker,ker_toZModPow,← norm_le_pow_iff_mem_span_pow]
  exact H

/-- **The five-adic logarithm of eleven is $85$ and the exponential of $85$ is eleven, modulo
$3125$.**
In $\mathbb Q_5$, the series with terms $(-1)^{n+1}10^n/n$ (the logarithm series at $1+10$) and
$85^n/n!$ (the exponential series at $85$) are both summable. Modulo $3125$, the logarithm of $11$
is $85$ and the exponential of $85$ is $11$. The logarithm series' first five nonzero terms sum to
$53380/3$. In both series every term from index six on vanishes modulo $3125$.

Source: K. Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
Examples 8.3 and 8.16, pp. 26–27, 33. The exponential tail verification is derived here. -/
public theorem five_adic_logarithm_of_eleven_and_inverse_exponential_residue :
    letI : Fact (Nat.Prime 5) := ⟨by decide⟩
    let l (n : ℕ) : ℚ_[5] := (-1)^(n+1)*(10^n/n)
    let e (n : ℕ) : ℚ_[5] := 85^n/n.factorial
    Summable l ∧ Summable e ∧ (∑ n ∈ Finset.range 6, l n)=53380/3 ∧
    (∀ n ≥ 6, ‖l n‖≤1/3125 ∧ ‖e n‖≤1/3125) ∧
    (∃ z : ℤ_[5], (z:ℚ_[5])=NormedSpace.log 11 ∧ toZModPow 5 z=85) ∧
    ∃ z : ℤ_[5], (z:ℚ_[5])=NormedSpace.exp 85 ∧ toZModPow 5 z=11 := by
  let l (n : ℕ) : K := (-1)^(n+1)*(10^n/n)
  let e (n : ℕ) : K := 85^n/n.factorial
  have base (m : ℕ) (h : Nat.Coprime 5 m) : ‖(5*(m:K))‖=(5:ℝ)^(-(1:ℤ)) := by
    rw [norm_mul,Padic.norm_natCast_eq_one_iff.mpr h]; rw [normP]; norm_num
  have x : ‖(10:K)‖=(5:ℝ)^(-(1:ℤ)) := by convert base 2 (by decide) using 2; norm_num
  have y : ‖(85:K)‖=(5:ℝ)^(-(1:ℤ)) := by convert base 17 (by decide) using 2; norm_num
  have vals (n k : ℕ) (pos : 0<n) (h : k+multiplicity 5 n.factorial ≤ n) :
      ‖l n‖≤(5:ℝ)^(-(k:ℤ)) ∧ ‖e n‖≤(5:ℝ)^(-(k:ℤ)) := by
    have M : multiplicity 5 n ≤ multiplicity 5 n.factorial :=
      (multiplicity_dvd_iff_le (Nat.factorial_ne_zero n)).mp
        (dvd_trans (pow_multiplicity_dvd 5 n) (Nat.dvd_factorial pos le_rfl))
    change ‖(-1:K)^(n+1)*(10^n/n)‖≤_ ∧ _; rw [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact ⟨bound (d:=1) pos.ne' x (by omega),bound (d:=1) (Nat.factorial_ne_zero n) y (by omega)⟩
  have B (n : ℕ) (h : 0<n) : 4*multiplicity 5 n.factorial<n :=
    sub_one_mul_multiplicity_factorial_lt_of_ne_zero 5 h.ne'
  have L := sums l (fun n h ↦ (vals n (n/2) h (by have := B n h; omega)).1)
  have E := sums e (fun n h ↦ (vals n (n/2) h (by have := B n h; omega)).2)
  have C (n : ℕ) (h : 6≤n) := vals n 5 (by omega) (by have := B n (by omega); omega)
  have fl : (∑ n ∈ Finset.range 6, l n)=(53380/3:K) := by norm_num [l,Finset.sum_range_succ]
  have fe : (∑ n ∈ Finset.range 6, e n)=(471078257/12:K) := by
    norm_num [e,Finset.sum_range_succ,Nat.factorial]
  have dl : ‖(53380/3:K)-85‖≤(5:ℝ)^(-5:ℤ) := by
    rw [show (53380/3:K)-85=5^5*(17/3) by norm_num,norm_mul,norm_div,norm_pow,normP,
      show ‖(17:K)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 17),
      show ‖(3:K)‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 5 3)]; norm_num
  have de : ‖(471078257/12:K)-11‖≤(5:ℝ)^(-5:ℤ) := by
    rw [show (471078257/12:K)-11=5^5*(150745/12) by norm_num,norm_mul,norm_pow,normP]
    have J := Padic.norm_rat_le_one (p:=5) (q:=(150745/12:ℚ)) (by decide +kernel)
    push_cast at J; rw [norm_div] at J; norm_num; nlinarith
  refine ⟨L,E,fl,fun n h ↦ ⟨((C n h).1).trans (by norm_num),((C n h).2).trans (by norm_num)⟩,?_,?_⟩
  · apply residue (NormedSpace.log (11:K)) 85
    have eq : NormedSpace.log (11:K)=∑' n, l n := by
      rw [NormedSpace.log_eq_tsum K]; apply tsum_congr; intro n
      change (-1:K)^(n+1)/n*(11-1)^n=_; dsimp only [l]; rw [show (11:K)-1=10 by norm_num]; ring
    rw [eq,← L.sum_add_tsum_nat_add 6,fl,add_sub_right_comm]
    exact (Padic.nonarchimedean ..).trans (max_le dl (tail l 6 (fun n h ↦ (C n h).1)))
  · apply residue (NormedSpace.exp (85:K)) 11
    rw [NormedSpace.exp_eq_tsum_div]; change ‖(∑' n, e n)-(11:K)‖≤_
    rw [← E.sum_add_tsum_nat_add 6,fe,add_sub_right_comm]
    exact (Padic.nonarchimedean ..).trans (max_le de (tail e 6 (fun n h ↦ (C n h).2)))

end MetaMathlibExt
