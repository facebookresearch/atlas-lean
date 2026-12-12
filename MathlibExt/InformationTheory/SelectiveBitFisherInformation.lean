/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace InformationTheory

/-- **Most informative selective erasure of a Bernoulli observation at low reveal budget.**
A bit of bias $p\le1/2$ is reported truthfully or erased. Keep its conditional reporting
probabilities fixed when differentiating in $p$. At the design point the total probability
of a report is $s\le p$. Writing $x$ for the probability of a reported one, the Fisher
information is maximal at $x=s$: spend all reports on the rarer symbol. The maximum is
$s/[p^2(1-s)]$. For a fair bit, reporting only zeros is also optimal. The exact shortfall
for every allocation includes the information carried by seeing the erasure symbol itself.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercises I.13 (p. 177) and I.46 (pp. 184–185), treat independent erasure
and Fisher information after processing, respectively. The fixed-budget selective design and
its equality cases are derived here, not the independent-erasure mutual information identity.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem selective_bit_fisher_information (p s : ℝ) (hp : 0 < p) (half : p ≤ 1 / 2)
    (hs : 0 ≤ s) (cap : s ≤ p) :
    let F := fun x : ℝ => x/p^2 + (s-x)/(1-p)^2 + ((s-x)/(1-p)-x/p)^2/(1-s)
    let top := s/(p^2*(1-s))
    IsGreatest (F '' Set.Icc 0 s) top ∧ ∀ x ∈ Set.Icc (0:ℝ) s,
      top - F x = (s-x)*(1-2*p+x)/((1-s)*p^2*(1-p)^2) ∧
      (F x = top ↔ x = s ∨ p = 1/2 ∧ x = 0) := by
  intro F top
  have qpos : 0 < 1-p := by linarith
  have tpos : 0 < 1-s := by linarith
  have den : 0 < (1-s)*p^2*(1-p)^2 := by positivity
  have diff x : top-F x = (s-x)*(1-2*p+x)/((1-s)*p^2*(1-p)^2) := by
    dsimp only [F,top]; field_simp [hp.ne',qpos.ne',tpos.ne']; ring
  have non x (hx : x ∈ Set.Icc (0:ℝ) s) : F x ≤ top := by
    apply sub_nonneg.mp; rw [diff]; exact div_nonneg
      (mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1])) den.le
  have best : F s = top := by
    have h := diff s; simp only [sub_self,zero_mul,zero_div] at h; linarith
  refine ⟨⟨⟨s,⟨hs,le_rfl⟩,best⟩,?_⟩,?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact non x hx
  · intro x hx; refine ⟨diff x,⟨?_,?_⟩⟩
    · intro e; have z := diff x; rw [e,sub_self] at z
      have prod := (div_eq_zero_iff.mp z.symm).resolve_right den.ne'
      rcases mul_eq_zero.mp prod with u|u
      · exact Or.inl (sub_eq_zero.mp u).symm
      · exact Or.inr ⟨by linarith [hx.1],by linarith [hx.1]⟩
    · rintro (rfl|⟨rfl,rfl⟩)
      · exact best
      · have h := diff 0; norm_num at h; linarith

end InformationTheory
