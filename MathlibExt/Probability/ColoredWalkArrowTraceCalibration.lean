/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Two-color walk direction with a pooled return audit

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes a random walk by a transition matrix.
The two independent direction attenuations, cross-bank current conservation and pooled return
calibration are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ColoredWalkArrowTraceCalibration
open Finset

/-- **Pooled two-step return reading with two unmarked direction gains.** Index one
orientation of each undirected edge. Its symmetric traffic is $m$, its signed
measured skew is $a$, and the bank selects inverse attenuation $u$ or $v$. The
opposed underlying flows are $m+sa,m-sa$. The positive weight $w$ can include
the stationary-mass correction for each reciprocal-edge product.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan describes walk probabilities by transition
matrices. This pooled two-bank reciprocal-traffic audit is defined here. -/
noncomputable def returns {E : Type*} [Fintype E] (bank : E → Bool) (m a w : E → ℝ) (u v : ℝ) :=
  ∑ e,let x := (if bank e then u else v)*a e; w e*(m e+x)*(m e-x)

/-- **Current conservation identifies the relative gain unless each bank conserves separately.**
There are finitely many measured edges. The incidence coefficient $d_{ie}$ assigns the signed
contribution of measured edge $e$ to row $i$. Assume positive inverse attenuations in the
reference and rival, a balanced reference traffic, and nonzero weighted skew energy in both
banks. Then equality of the pooled return audit and balance of the rival determine both gains
uniquely whenever a row has nonzero first-bank imbalance. If every such row vanishes, the entire
positive equal-energy ellipse remains, including the explicit unequal fit below. These algebraic
fits must also respect any separately imposed nonnegativity bounds on individual reconstructed
directed flows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, walk transition matrices, p. 36. Vadhan uses two successive walk transitions. The
conservation-plus-pooled-return inverse and its separately balanced ambiguity are derived here.
-/
theorem calibrate {I E : Type*} [Fintype E] (bank : E → Bool) (m a w : E → ℝ) (d : I → E → ℝ)
    (u v : ℝ) (pos : 0 < u ∧ 0 < v) :
    let red := fun i ↦ ∑ e,if bank e then d i e*a e else 0
    let blue := fun i ↦ ∑ e,if bank e then 0 else d i e*a e
    let R := ∑ e,if bank e then w e*(a e)^2 else 0
    let B := ∑ e,if bank e then 0 else w e*(a e)^2
    let ok := fun U V : ℝ ↦ (∀ i,U*red i+V*blue i=0) ∧
      returns bank m a w U V=returns bank m a w u v
    0<R → 0<B → (∀ i,u*red i+v*blue i=0) →
      (∀ U V : ℝ,0<U → 0<V → (ok U V ↔ (U=u ∧ V=v) ∨
        (∀ i,red i=0) ∧ R*U^2+B*V^2=R*u^2+B*v^2)) ∧
        ((∀ i,red i=0) → ∃ V>v,ok (u/2) V) := by
  classical
  intro red blue R B ok rpos bpos balance
  have form U V : returns bank m a w U V=(∑ e,w e*(m e)^2)-U^2*R-V^2*B := by
    dsimp only [returns,R,B]; rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl; intro e _; cases bank e <;> simp only [Bool.false_eq_true,
      ite_true,ite_false] <;> ring
  have clear (z : ∀ i,red i=0) i : blue i=0 := by
    have b := balance i; rw [z i,mul_zero,zero_add] at b
    exact (mul_eq_zero.mp b).resolve_left pos.2.ne'
  constructor
  · intro U V pu pv; constructor
    · rintro ⟨bal,score⟩; rw [form,form] at score
      by_cases z : ∀ i,red i=0
      · exact .inr ⟨z,by linarith only [score]⟩
      · push Not at z; obtain ⟨i,non⟩ := z
        have prop : U*v=V*u := by
          apply mul_right_cancel₀ non; linear_combination v*bal i-V*balance i
        have norm : R*u^2+B*v^2>0 := add_pos (mul_pos rpos (sq_pos_of_pos pos.1))
          (mul_pos bpos (sq_pos_of_pos pos.2))
        have quad : (V^2-v^2)*(R*u^2+B*v^2)=0 := by
          linear_combination -v^2*score-R*(U*v+V*u)*prop
        have vv := (pow_left_inj₀ pv.le pos.2.le (by decide : 2≠0)).mp
          (sub_eq_zero.mp ((mul_eq_zero.mp quad).resolve_right norm.ne'))
        rw [vv,mul_comm v u] at prop; exact .inl ⟨mul_right_cancel₀ pos.2.ne' prop,vv⟩
    · rintro (⟨rfl,rfl⟩|⟨z,eq⟩)
      · exact ⟨balance,rfl⟩
      · refine ⟨fun i ↦ by rw [z i,clear z i]; ring,?_⟩; rw [form,form]; linarith only [eq]
  · intro z; let t := 3*R*u^2/(4*B); have pt : 0<t := by
      dsimp only [t]; exact div_pos (mul_pos (by positivity) (sq_pos_of_pos pos.1)) (by positivity)
    let V := Real.sqrt (v^2+t); have sq : V^2=v^2+t := Real.sq_sqrt (by positivity)
    have bt : 4*B*t=3*R*u^2 := by dsimp only [t]; field_simp
    refine ⟨V,?_,fun i ↦ by rw [z i,clear z i]; ring,?_⟩
    · have nn : 0≤V := Real.sqrt_nonneg _; nlinarith only [sq,nn,pt,pos.2]
    · rw [form,form,sq]; linear_combination -bt/4

end MathlibExt.Probability.ColoredWalkArrowTraceCalibration
