/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Opposite limits for one rational Newton iteration -/

namespace MetaMathlibExt
open Filter Topology
private def next (x : ℚ) : ℚ := (x+x⁻¹)/2

/-- **Newton iteration from two converges to opposite real and three-adic square roots of one.**
At step $n$, starting at $n=0$, the iterate is $(3^{2^n}+1)/(3^{2^n}-1)$. In the real
numbers it approaches $1$; its three-adic distance to $-1$ is exactly $3^{-2^n}$.

Source: K. Conrad, [*Hensel’s lemma*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/hensel.pdf),
Example 5.3, p. 11. The closed form and exact error order are derived here. -/
public theorem one_rational_newton_sequence_two_opposite_local_limits :
    let a (n : ℕ) : ℚ := (fun x : ℚ ↦ (x+x⁻¹)/2)^[n] 2
    (∀ n, a n=(3^(2^n)+1)/(3^(2^n)-1)) ∧ (List.range 4).map a=[2,5/4,41/40,3281/3280] ∧
    Tendsto (fun n ↦ (a n:ℝ)) atTop (𝓝 1) ∧ Tendsto (fun n ↦ (a n:ℚ_[3])) atTop (𝓝 (-1)) ∧
    ∀ n, ‖(a n:ℚ_[3])+1‖=(1/3:ℝ)^(2^n) := by
  let a (n : ℕ) := next^[n] 2
  have closed (n : ℕ) : a n=(3^(2^n)+1)/(3^(2^n)-1) := by
    induction n with
    | zero => norm_num [a]
    | succ n ih =>
      change next^[n+1] 2=_; rw [Function.iterate_succ_apply']; change next (a n)=_
      rw [ih,pow_succ 2,pow_mul]
      let t := (3:ℚ)^(2^n); change ((t+1)/(t-1)+((t+1)/(t-1))⁻¹)/2=(t^2+1)/(t^2-1)
      have L : 1<t := one_lt_pow₀ (by norm_num) (by positivity)
      have ne : t^2-1≠0 := by nlinarith [sq_nonneg (t-1)]
      field_simp [ne]; ring
  have G : Tendsto (fun n : ℕ ↦ 2^n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have H : Tendsto (fun n : ℕ ↦ (3:ℝ)^(2^n)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1<(3:ℝ))).comp G
  have realLim : Tendsto (fun n ↦ (a n:ℝ)) atTop (𝓝 1) := by
    have T := tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right atTop (-1) H))
    have eq (n : ℕ) : (a n:ℝ)=1+2*(((3:ℝ)^(2^n))-1)⁻¹ := by
      rw [closed]; push_cast; have J : 1<(3:ℝ)^(2^n) := one_lt_pow₀ (by norm_num) (by positivity)
      field_simp; ring
    simp_rw [eq]; simpa only [Function.comp_apply,sub_eq_add_neg,mul_zero,add_zero] using
      tendsto_const_nhds.add (tendsto_const_nhds.mul T)
  have N : ‖(3:ℚ_[3])‖=1/3 := by simpa using Padic.norm_p (p:=3)
  have small : ‖(3:ℚ_[3])‖<1 := by rw [N]; norm_num
  have T := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one small).comp G
  have e (n : ℕ) : (a n:ℚ_[3])=((3:ℚ_[3])^(2^n)+1)/((3:ℚ_[3])^(2^n)-1) := by
    rw [closed]; push_cast; rfl
  have lim : Tendsto (fun n ↦ (a n:ℚ_[3])) atTop (𝓝 (-1)) := by
    simp_rw [e]; simpa [Pi.div_def,Function.comp_def] using
      (T.add (tendsto_const_nhds (x:=(1:ℚ_[3])))).div (T.sub tendsto_const_nhds)
      (by simp : (0:ℚ_[3])-1≠0)
  refine ⟨closed,by decide +kernel,realLim,lim,?_⟩; intro n
  let t := (3:ℚ_[3])^(2^n)
  have S : ‖t‖<1 := by
    rw [show ‖t‖=‖(3:ℚ_[3])‖^(2^n) from norm_pow ..,N]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (by positivity)
  have J : ‖t-1‖=1 := by
    rw [sub_eq_add_neg,Padic.add_eq_max_of_ne (by simpa using S.ne),norm_neg,norm_one,
      max_eq_right S.le]
  have V : t-1≠0 := by intro Z; rw [Z,norm_zero] at J; norm_num at J
  change ‖(a n:ℚ_[3])+1‖=_; rw [e]; change ‖(t+1)/(t-1)+1‖=_
  rw [show (t+1)/(t-1)+1=2*t/(t-1) by field_simp; ring,norm_div,norm_mul,J,div_one,
    show ‖(2:ℚ_[3])‖=1 from Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 3 2),
    one_mul,norm_pow,N]

end MetaMathlibExt
