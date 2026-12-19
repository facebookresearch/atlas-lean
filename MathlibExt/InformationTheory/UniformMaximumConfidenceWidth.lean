/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

namespace InformationTheory
open intervalIntegral

/-- **Shortest scale-equivariant endpoint intervals based on a uniform sample maximum.**
For $k+1$ independent uniforms on $[0,\theta]$ with $\theta>0$, the maximum $M$ divided by
$\theta$ has density $(k+1)u^k$ on the unit interval. At fixed width $wM$ with $w>0$, compare
intervals $[aM,(a+w)M]$ for $a\ge1$. The maximum coverage is $1-(1+w)^{-(k+1)}$, attained
only at $a=1$. Thus shifting the interval above the observed maximum strictly worsens coverage
at the same realized width. Coverage is computed using the pivot density itself.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, asks for sufficiency of the maximum in a uniform
endpoint model. The equivariant coverage and uniqueness comparison are derived here, not a
squared-error optimization for an endpoint estimator.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_maximum_confidence_width (k : ℕ) (w : ℝ) (hw : 0 < w) :
    let C := fun a : ℝ => ∫ u in (1/(a+w))..(1/a), ((k:ℝ)+1)*u^k
    let best := 1 - (1/(1+w))^(k+1)
    IsGreatest (C '' Set.Ici 1) best ∧ ∀ a ≥ (1:ℝ),
      C a = (1/a)^(k+1)-(1/(a+w))^(k+1) ∧ (C a = best ↔ a=1) := by
  intro C best
  have val a : C a = (1/a)^(k+1)-(1/(a+w))^(k+1) := by
    dsimp only [C]; rw [integral_const_mul,integral_pow]; field_simp
  have one : C 1 = best := by simp [val,best]
  have strict a (ha : 1 < a) : C a < best := by
    have pa : 0 < a := by linarith
    have paw := add_pos pa hw; have pw := add_pos zero_lt_one hw
    have cmp : 1/(1+w) ≤ a/(a+w) := (div_le_div_iff₀ pw paw).mpr
      (by nlinarith only [mul_pos (sub_pos.mpr ha) hw])
    have sz : (1/a)^(k+1) < 1 := pow_lt_one₀ (one_div_pos.mpr pa).le
      ((div_lt_one pa).mpr ha) (Nat.succ_ne_zero _)
    have small : (a/(a+w))^(k+1) < 1 := pow_lt_one₀ (div_nonneg pa.le paw.le)
      ((div_lt_one paw).mpr (by linarith)) (Nat.succ_ne_zero _)
    have pos : 0 < 1-(a/(a+w))^(k+1) := sub_pos.mpr small
    have id : (1/a)*(a/(a+w)) = 1/(a+w) := by field_simp
    rw [val,←id,mul_pow]; dsimp only [best]
    have mono := pow_le_pow_left₀ (one_div_pos.mpr pw).le cmp (k+1)
    nlinarith only [mul_lt_mul_of_pos_right sz pos,mono]
  refine ⟨⟨⟨1,le_rfl,one⟩,?_⟩,?_⟩
  · rintro _ ⟨a,ha,rfl⟩; rcases (show 1 ≤ a from ha).eq_or_lt with e|e
    · rw [←e,one]
    · exact (strict a e).le
  · intro a ha; refine ⟨val a,⟨?_,fun e => e ▸ one⟩⟩
    intro h; by_contra ne; exact (strict a (lt_of_le_of_ne ha (Ne.symm ne))).ne h

end InformationTheory
