/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

namespace InformationTheory
open Real

/-- **One-step aliases of a two-state chain observed every second transition.**
Let $A,B>0$ be the observed two-step switching probabilities and $A+B\le1$.
Write $t=\sqrt{1-A-B}$. The one-step switching probabilities are either $(A,B)/(1+t)$
or $(A,B)/(1-t)$. The first pair always gives a stochastic kernel. The second does
so exactly when $\max(A,B)\le 1-t$, and coincides with the first exactly at $A+B=1$.
For any proposed one-step kernel the criterion below is necessary and sufficient, not
merely a condition on its second eigenvalue.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §33.4 (mixing of Markov chains).
Proved here: the inverse two-step kernels and their feasibility threshold.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_step_markov_aliases (A B : ℝ) (hA : 0 < A) (hB : 0 < B) (s : A + B ≤ 1) :
    let t := sqrt (1-A-B)
    let K := fun a b x : ℝ => (1-x)*a+x*(1-b)
    let good := fun a b : ℝ => a ∈ Set.Icc 0 1 ∧ b ∈ Set.Icc 0 1
    let first := (A/(1+t),B/(1+t))
    let second := (A/(1-t),B/(1-t))
    good first.1 first.2 ∧ (good second.1 second.2 ↔ max A B ≤ 1-t) ∧
      (first=second ↔ A+B=1) ∧ ∀ a b : ℝ,
        (K a b (K a b 0)=A ∧ 1-K a b (K a b 1)=B) ↔
          (a,b)=first ∨ (a,b)=second := by
  intro t K good first second
  have t0 : 0 ≤ t := sqrt_nonneg _; have tt : t^2=1-A-B := sq_sqrt (by linarith)
  have l : 0 < 1-t := by nlinarith only [tt,t0,hA,hB]
  have r : 0 < 1+t := by linarith
  refine ⟨⟨⟨div_nonneg hA.le r.le,(div_le_one r).mpr (by linarith)⟩,
    ⟨div_nonneg hB.le r.le,(div_le_one r).mpr (by linarith)⟩⟩,?_,?_,?_⟩
  · change (0 ≤ A/(1-t) ∧ A/(1-t) ≤ 1) ∧ (0 ≤ B/(1-t) ∧ B/(1-t) ≤ 1) ↔ _
    simp only [div_nonneg hA.le l.le,div_nonneg hB.le l.le,
      true_and,div_le_one l,max_le_iff]
  · constructor
    · intro eq; have e : A/(1+t)=A/(1-t) := congrArg Prod.fst eq
      have cross := (div_eq_div_iff r.ne' l.ne').mp e
      have zero : A*t=0 := by linarith only [cross]
      rw [(mul_eq_zero.mp zero).resolve_left hA.ne'] at tt
      linarith
    · intro eq; have z : t=0 := by nlinarith only [tt,eq]
      dsimp only [first,second]; rw [z]; simp
  · intro a b; let d := 1-a-b
    have e₁ : K a b (K a b 0)=a*(1+d) := by dsimp [d,K]; ring
    have e₂ : 1-K a b (K a b 1)=b*(1+d) := by dsimp [d,K]; ring
    rw [e₁,e₂]; constructor
    · rintro ⟨x,y⟩; have sq : d^2=t^2 := by dsimp only [d] at *; linarith only [tt,x,y]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with e|e
      · left; exact Prod.ext ((eq_div_iff r.ne').mpr (e ▸ x)) ((eq_div_iff r.ne').mpr (e ▸ y))
      · right; rw [e,←sub_eq_add_neg] at x y
        exact Prod.ext ((eq_div_iff l.ne').mpr x) ((eq_div_iff l.ne').mpr y)
    · rintro (eq|eq)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have e : d=t := by dsimp only [d,first]; field_simp; linarith only [tt]
        rw [e]; exact ⟨div_mul_cancel₀ _ r.ne',div_mul_cancel₀ _ r.ne'⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        have e : d= -t := by dsimp only [d,second]; field_simp; linarith only [tt]
        rw [e,←sub_eq_add_neg]; exact ⟨div_mul_cancel₀ _ l.ne',div_mul_cancel₀ _ l.ne'⟩

end InformationTheory
