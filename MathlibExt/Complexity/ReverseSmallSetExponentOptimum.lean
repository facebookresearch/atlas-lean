/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Set Filter
open scoped Topology

/-- **The reverse small-set exponent has an exact minimum, with boundary-only endpoint cases.**
For nonnegative thresholds $a,b$ and $0<\rho<1$, vary $r$ over $(\rho^2,1)$ and set
$s=\rho^2/r$. The infimum of $a^2/(1-r)+b^2/(1-s)$ is
$(a^2+2\rho ab+b^2)/(1-\rho^2)$. When $a,b>0$ the unique minimizing $r$ is
$\rho(\rho a+b)/(a+\rho b)$. With exactly one threshold zero no interior point attains
the infimum; with both zero every point does.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 10.9, p. 315, and Remark 10.3, p. 285, which give the reverse
small-set exponent and ask for the parameter substitution. The exact optimization and equality
criterion for positive thresholds and the unattained boundary infima for one zero threshold are
proved here; no reverse hypercontractivity theorem is assumed proved by this calculation. -/
theorem reverse_small_set_exponent_optimum (ρ a b : ℝ) (hr : 0 < ρ) (hρ : ρ < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let I := Ioo (ρ^2) 1
    let F := fun r : ℝ => a^2/(1-r)+b^2/(1-ρ^2/r)
    let M := (a^2+2*ρ*a*b+b^2)/(1-ρ^2)
    let opt := ρ*(ρ*a+b)/(a+ρ*b)
    IsGLB (F '' I) M ∧ (∀ r∈I, F r=M ↔ (a+ρ*b)*r=ρ*(ρ*a+b)) ∧
      (0<a → 0<b → opt∈I ∧ F opt=M) ∧
      ((a=0 ∧ 0<b ∨ 0<a ∧ b=0) → ∀ r∈I, M<F r) := by
  intro I F M opt
  have den : 0<1-ρ^2 := by nlinarith [mul_pos (sub_pos.mpr hρ) (show 0<1+ρ by linarith)]
  have sep r (h : r∈I) : F r-M=((a+ρ*b)*r-ρ*(ρ*a+b))^2/((1-ρ^2)*(1-r)*(r-ρ^2)) := by
    have rp : 0<r := lt_trans (sq_pos_of_pos hr) h.1
    have e : 1-ρ^2/r=(r-ρ^2)/r := by field_simp
    dsimp [F,M]; rw [e]; field_simp [den.ne',(sub_pos.mpr h.1).ne',(sub_pos.mpr h.2).ne']; ring
  have lower r (h : r∈I) : M≤F r := by
    have eq := sep r h; have d := mul_pos (mul_pos den (sub_pos.mpr h.2)) (sub_pos.mpr h.1)
    exact sub_nonneg.mp (eq.trans_ge (div_nonneg (sq_nonneg _) d.le))
  have exactAt r (h : r∈I) : F r=M ↔ (a+ρ*b)*r=ρ*(ρ*a+b) := by
    rw [← sub_eq_zero,sep r h,div_eq_zero_iff]
    have d := mul_pos (mul_pos den (sub_pos.mpr h.2)) (sub_pos.mpr h.1)
    simp [d.ne',sub_eq_zero]
  have attain (ap : 0<a) (bp : 0<b) : opt∈I ∧ F opt=M := by
    have v : 0<a+ρ*b := by positivity
    have l : ρ^2<opt := (lt_div_iff₀ v).mpr (by nlinarith [mul_pos (mul_pos hr bp) den])
    have u : opt<1 := (div_lt_one v).mpr (by nlinarith [mul_pos ap den])
    refine ⟨⟨l,u⟩,(exactAt _ ⟨l,u⟩).mpr ?_⟩; dsimp [opt]; field_simp
  have side (z : a=0 ∧ 0<b ∨ 0<a ∧ b=0) r (h : r∈I) : M<F r := by
    apply lt_of_le_of_ne (lower r h); intro e; have eq := (exactAt _ h).mp e.symm
    rcases z with ⟨rfl,bp⟩|⟨ap,rfl⟩
    · nlinarith [mul_pos (mul_pos hr bp) (sub_pos.mpr h.2)]
    · nlinarith [mul_pos ap (sub_pos.mpr h.1)]
  refine ⟨⟨?_,?_⟩,exactAt,attain,side⟩
  · rintro _ ⟨r,h,rfl⟩; exact lower r h
  · intro x hx
    by_cases az : a=0
    · subst a; have h : Tendsto F (𝓝[<] 1) (𝓝 M) := by
        dsimp [F,M]; simp only [zero_pow (by decide : 2≠0),zero_div,zero_mul,mul_zero,zero_add]
        have z : ContinuousAt (fun r : ℝ => b^2/(1-ρ^2/r)) 1 := by
          fun_prop (disch := norm_num [den.ne'])
        simpa only [div_one] using (z.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1)))
      apply ge_of_tendsto h; filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by linarith : ρ^2<1))] with r u l
      exact hx ⟨r,⟨l,u⟩,rfl⟩
    · by_cases bz : b=0
      · subst b; have h : Tendsto F (𝓝[>] (ρ^2)) (𝓝 M) := by
          dsimp [F,M]; simp only [zero_pow (by decide : 2≠0),zero_div,mul_zero,add_zero]
          have z : ContinuousAt (fun r : ℝ => a^2/(1-r)) (ρ^2) := by
            fun_prop (disch := exact den.ne')
          exact z.continuousWithinAt
        apply ge_of_tendsto h; filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by linarith : ρ^2<1))] with r l u
        exact hx ⟨r,⟨l,u⟩,rfl⟩
      · obtain ⟨mem,eq⟩ := attain (lt_of_le_of_ne ha (Ne.symm az)) (lt_of_le_of_ne hb (Ne.symm bz))
        exact hx ⟨opt,mem,eq⟩

end MathlibExt.Complexity
