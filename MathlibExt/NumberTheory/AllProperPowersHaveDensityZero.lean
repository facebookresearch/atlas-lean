/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# The density of the union of all proper powers

An integer $a^k$ in $[2,N]$ with $k\ge 2$ has base at most $\sqrt N$ and exponent at
most $\log_2 N$. Counting such pairs only overcounts the powers and suffices for density zero.
-/

namespace MathlibExt.NumberTheory
open Finset Filter Topology

/-- **The positive proper powers, with all exponents allowed, have natural density zero.**

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction*, Chapter 10, §3,
Example 4, p. 140. The example states the density; the counting proof is derived here.
<https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf>. -/
public theorem all_proper_powers_have_density_zero :
    let P := {x : ℕ | ∃ a k : ℕ, 0 < a ∧ 2 ≤ k ∧ a^k = x}
    Tendsto (fun N : ℕ ↦ ((P ∩ Set.Icc 1 N).ncard : ℝ)/N) atTop (𝓝 0) := by
  classical
  intro P
  let B (N : ℕ) := Icc 1 (Nat.sqrt N) ×ˢ Icc 1 (Nat.log 2 N)
  have bound (N : ℕ) : (P ∩ Set.Icc 1 N).ncard ≤ 1 + N.sqrt * Nat.log 2 N := by
    let S := (B N).image (fun ak ↦ ak.1^ak.2)
    have h : P ∩ Set.Icc 1 N ⊆ (insert 1 S : Finset ℕ) := by
      rintro x ⟨⟨a,k,ha,hk,rfl⟩,_,hx⟩; by_cases h1 : a = 1
      · simp [h1]
      · have ha2 : 2 ≤ a := by omega
        have amax := Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right ha hk).trans hx)
        have kmax := Nat.le_log_of_pow_le (by decide : 1 < 2)
          ((Nat.pow_le_pow_left ha2 k).trans hx)
        apply mem_insert_of_mem; apply mem_image.mpr
        exact ⟨(a,k),by simp [B,amax,kmax]; omega,rfl⟩
    apply (Set.ncard_le_ncard h).trans; rw [Set.ncard_coe_finset]
    have hc := card_insert_le 1 S; have hi := card_image_le (s := B N) (f := fun ak ↦ ak.1^ak.2)
    exact hc.trans (by simpa [B,add_comm] using Nat.add_le_add_right hi 1)
  have root (N : ℕ) : (N.sqrt:ℝ) ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le; exact_mod_cast Nat.sqrt_le' N
  have decay : Tendsto (fun N : ℕ ↦ Real.log (N:ℝ)/Real.sqrt N) atTop (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def, one_div] using
      ((isLittleO_log_rpow_atTop (r := (1/2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop))
  have lim := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).add
    (decay.div_const (Real.log 2))
  apply squeeze_zero' (Eventually.of_forall (fun _ ↦ by positivity)) _ (by simpa using lim)
  filter_upwards [eventually_gt_atTop 0] with N hN
  have len : 0 < (N:ℝ) := by exact_mod_cast hN
  calc ((P ∩ Set.Icc 1 N).ncard : ℝ)/N ≤ (1+(N.sqrt:ℝ)*(Nat.log 2 N:ℝ))/N := by
         gcongr; exact_mod_cast bound N
       _ ≤ (1+Real.sqrt N*Real.logb 2 N)/N := by
         gcongr
         · exact root N
         · exact Real.natLog_le_logb ..
       _ = _ := by
         rw [Real.logb]; field_simp [len.ne',(Real.sqrt_pos.mpr len).ne',
           Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num)]
         linear_combination Real.log (N:ℝ) * Real.sq_sqrt len.le

end MathlibExt.NumberTheory
