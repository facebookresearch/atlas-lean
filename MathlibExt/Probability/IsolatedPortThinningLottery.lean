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
# Optimal thinning against one or many witnesses

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan considers whether a neighbor is incident to exactly one
selected edge. This randomized gating design with hidden arity is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.IsolatedPortThinningLottery
open Finset

/-- **Exactly one survivor among $k+3$ independently gated active ports.** The
controller chooses a common probability $t$; conditional on that choice the gates
are independent. If instead there is only a single active port its success rate
is simply $t$. The controller does not get to see the arity before choosing.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan calls a neighbor unique when exactly one edge reaches it
from the selected set. This uncertain-arity independent gating payoff is defined here. -/
def crowded (k : ℕ) (t : ℝ) := ((k:ℝ)+3)*t*(1-t)^(k+2)

private theorem tangent (k : ℕ) (u : ℝ) (pu : 0 ≤ u) :
    (u-1)^2≤1-((k:ℝ)+2)*u^(k+1)+((k:ℝ)+1)*u^(k+2) := by
  induction k with
  | zero => norm_num; ring_nf; rfl
  | succ k ih =>
    have h := mul_nonneg (mul_nonneg (by positivity : 0≤(k:ℝ)+2) (pow_nonneg pu (k+1)))
      (sq_nonneg (u-1))
    simp only [Nat.cast_succ,pow_succ] at h ih ⊢; nlinarith only [h,ih]

/-- **In the high-arity regime the only optimal doses are the tangent point and one.**
Let $a=1/(k+2)$ and let $c$ be the largest crowded payoff per unit of $1-t$.
When the two endpoint constraints meet above $a$, all optimal finite lotteries
have mean $V=c/(1+c)$ and put positive mass only on $a$ and one. The stated
mix attains $V$; in this strict regime no single deterministic dose does so.
For example the strict regime already holds at crowded arity four.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan studies unique incidence at right vertices. This exact
two-arity minimax law and rigidity of its support are derived here. -/
theorem lottery (k : ℕ) :
    let a : ℝ := 1/((k:ℝ)+2); let c := ((k:ℝ)+3)*a*(1-a)^(k+1); let V := c/(1+c)
    a<V → let w := (1-V)/(1-a)
      w∈Set.Ioo (0:ℝ) 1 ∧ w*a+(1-w)*1=V ∧ w*crowded k a+(1-w)*crowded k 1=V ∧
      (∀ {I : Type} [Fintype I] (p t : I → ℝ),(∀ i,0≤p i ∧ t i∈Set.Icc (0:ℝ) 1) → (∑ i,p i)=1 →
        let A := ∑ i,p i*t i; let B := ∑ i,p i*crowded k (t i)
        min A B≤V ∧ (min A B=V ↔ A=V ∧ ∀ i,0<p i → t i=a ∨ t i=1)) ∧
      ∀ t∈Set.Icc (0:ℝ) 1,min t (crowded k t)<V := by
  classical
  intro a c V cross w; have pk : (0:ℝ)≤k := by positivity
  have pa : 0<a := by dsimp [a]; positivity
  have a1 : a<1 := (div_lt_one (by positivity : 0<(k:ℝ)+2)).mpr (by linarith only [pk])
  have ca : ((k:ℝ)+2)*a=1 := by dsimp [a]; field_simp
  have pc : 0<c := by dsimp [c]; positivity [sub_pos.mpr a1]
  have v1 : V<1 := (div_lt_one (by positivity : 0<1+c)).mpr (by linarith)
  have vc : c*(1-V)=V := by dsimp [V]; field_simp; ring
  have pw : w∈Set.Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr v1) (sub_pos.mpr a1),
    (div_lt_one (sub_pos.mpr a1)).mpr (by linarith only [cross])⟩
  have chord t (ht : t∈Set.Icc (0:ℝ) 1) :
      crowded k t≤c*(1-t) ∧ (crowded k t=c*(1-t) ↔ t=a ∨ t=1) := by
    let u := (1-t)/(1-a); have pu : 0≤u := div_nonneg (sub_nonneg.mpr ht.2) (sub_pos.mpr a1).le
    have eq : u*(1-a)=1-t := div_mul_cancel₀ _ (sub_pos.mpr a1).ne'
    have line : a*(((k:ℝ)+2)-((k:ℝ)+1)*u)=t := by linear_combination (1-u)*ca-eq
    have gap : c*(1-t)-crowded k t=c*(1-t)*(1-((k:ℝ)+2)*u^(k+1)+((k:ℝ)+1)*u^(k+2)) := by
      have P : (1-t)^(k+1)=u^(k+1)*(1-a)^(k+1) := by rw [←eq,mul_pow]
      dsimp only [c,crowded]; rw [pow_succ (1-t) (k+1),P,pow_succ u (k+1)]
      linear_combination ((k:ℝ)+3)*(1-a)^(k+1)*(1-t)*u^(k+1)*line
    have e := tangent k u pu; have bound : crowded k t≤c*(1-t) := by
      nlinarith only [gap,mul_nonneg (mul_nonneg pc.le (sub_nonneg.mpr ht.2))
        (le_trans (sq_nonneg _) e)]
    refine ⟨bound,⟨?_,?_⟩⟩
    · intro z; by_cases h : t=1
      · exact .inr h
      · left; have nz := mul_ne_zero pc.ne' (sub_ne_zero.mpr (Ne.symm h)); rw [z,sub_self] at gap
        have s := (mul_eq_zero.mp gap.symm).resolve_left nz
        have same : u=1 := by nlinarith only [e,s,sq_nonneg (u-1)]
        rw [same] at eq; linarith only [eq]
    · rintro (rfl|rfl) <;> simp [crowded,c,pow_succ]; ring
  have W : w*(1-a)=1-V := div_mul_cancel₀ _ (sub_pos.mpr a1).ne'
  refine ⟨pw,by linear_combination -W,?_,?_,?_⟩
  · rw [((chord a ⟨pa.le,a1.le⟩).2.mpr (.inl rfl)),
      ((chord 1 ⟨zero_le_one,le_rfl⟩).2.mpr (.inr rfl))]
    linear_combination c*W+vc
  · intro I _ p t ok unit A B
    have gap i := (chord (t i) (ok i).2).1
    have z : (∑ i,p i*(c*(1-t i)-crowded k (t i)))=c*(1-A)-B := by
      have each i : p i*(c*(1-t i)-crowded k (t i))=c*p i-c*(p i*t i)-p i*crowded k (t i) := by ring
      dsimp only [A,B]
      rw [sum_congr rfl (fun i _ ↦ each i),sum_sub_distrib,sum_sub_distrib,
        ←mul_sum,←mul_sum,unit]; ring
    have nn i (_ : i∈(univ : Finset I)) := mul_nonneg (ok i).1 (sub_nonneg.mpr (gap i))
    have le := sum_nonneg (s:=(univ : Finset I)) nn; rw [z] at le
    have bound : min A B≤V := by
      by_contra! h; simp only [lt_min_iff] at h
      nlinarith only [le,vc,mul_pos pc (sub_pos.mpr h.1),h.2]
    refine ⟨bound,⟨?_,?_⟩⟩
    · intro eq; have u := min_le_left A B; have v := min_le_right A B; rw [eq] at u v
      have aeq : A=V := by
        rcases u.eq_or_lt with h|h
        · exact h.symm
        · nlinarith only [le,vc,mul_pos pc (sub_pos.mpr h),v]
      have beq : B=V := by rw [aeq,vc] at le; linarith only [le,v]
      rw [aeq,beq,vc,sub_self] at z; have all := (sum_eq_zero_iff_of_nonneg nn).mp z
      exact ⟨aeq,fun i h ↦ (chord _ (ok i).2).2.mp
        (sub_eq_zero.mp ((mul_eq_zero.mp (all i (mem_univ _))).resolve_left h.ne')).symm⟩
    · rintro ⟨aeq,sites⟩; have all i : p i*(c*(1-t i)-crowded k (t i))=0 := by
        by_cases e : p i=0
        · rw [e,zero_mul]
        · rw [(chord _ (ok i).2).2.mpr (sites i (lt_of_le_of_ne (ok i).1 (Ne.symm e))),
            sub_self,mul_zero]
      rw [sum_congr rfl (fun i _ ↦ all i),sum_const_zero] at z; rw [aeq,vc] at z
      have eq : B=V := by linarith only [z]
      rw [aeq,eq,min_self]
  · intro t ok; have bound := (chord t ok).1; rcases lt_trichotomy t V with l|e|h
    · exact lt_of_le_of_lt (min_le_left ..) l
    · subst t; have ne := not_congr (chord V ok).2
      have strict : crowded k V<c*(1-V) := lt_of_le_of_ne bound (ne.mpr (by grind))
      rw [vc] at strict; exact lt_of_le_of_lt (min_le_right ..) strict
    · apply lt_of_le_of_lt (min_le_right ..); nlinarith only [bound,vc,mul_pos pc (sub_pos.mpr h)]

end MathlibExt.Probability.IsolatedPortThinningLottery
