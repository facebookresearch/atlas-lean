/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Stability of first-witness credits under reprioritization

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan assigns a satisfying assignment to its first
satisfied clause. The randomized priority model, quantitative cut bound and aggregate
identifiability criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.WitnessRaceOrderGapStability
open Finset

/-- **Total credit of a clause set after reprioritizing first witnesses.** Rows are
assignments with weights $w_s$. The reference probabilities $p_{si}$ sum to one on
the satisfying clauses of each assignment and vanish off them. Multiplying priorities
by shared ratios $r_i$ and renormalizing within each row gives the new credit.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan credits each satisfying assignment to its first
satisfied clause. The weighted random choice among witnesses and its aggregate credit are defined
here. -/
noncomputable def credit {S I : Type*} [Fintype S] [Fintype I] (w : S → ℝ) (p : S → I → ℝ)
    (r : I → ℝ) (T : Finset I) := ∑ s,w s*(∑ i∈T,(p s i*r i))/(∑ i,(p s i*r i))

/-- **Separated priority groups force an observable credit gain across every live crossing.**
For nonnegative weights on finitely many assignments and normalized nonnegative reference rows
over finitely many witnesses, all priority ratios are positive. When inside ratios are at least
$u$ and outside ratios at most $l$, with $0<l<u$, compare against the two-level change taking
exactly these values. This least possible cut credit is attained; it has the displayed formula
using only the original inside shares. Moreover *every* aggregate credit is unchanged precisely
if each positive-weight witness row has a single ratio on its support.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan selects the first satisfying clause of an
assignment in an ordering. The sharp ratio-gap comparison and complete invisibility criterion for
aggregated credit are derived here. -/
theorem stability {S I : Type*} [Fintype S] [Fintype I] [DecidableEq I] (w : S → ℝ) (p : S → I → ℝ)
    (r : I → ℝ) (weights : ∀ s, 0 ≤ w s) (prob : ∀ s i, 0 ≤ p s i)
    (unit : ∀ s, ∑ i, p s i = 1) (positive : ∀ i, 0 < r i) :
    let base := credit w p (fun _ ↦ 1); let newC := credit w p r
    (∀ (T : Finset I) (l u : ℝ),0<l → l<u → (∀ i∈T,u≤r i) → (∀ i∉T,r i≤l) →
      let h := fun s ↦ ∑ i∈T,p s i; let low := fun i ↦ if i∈T then u else l
      let val := ∑ s,w s*(u*h s)/(u*h s+l*(1-h s))
      credit w p low T=val ∧ val≤newC T) ∧
      ((∀ T,newC T=base T) ↔ ∀ s,0<w s → ∀ i j,0<p s i → 0<p s j → r i=r j) := by
  classical
  intro base newC; let Z := fun s ↦ ∑ i,(p s i*r i)
  have nz s : 0<Z s := by
    apply sum_pos' (fun i _ ↦ mul_nonneg (prob _ _) (positive _).le)
    have ex : ∃ i,0<p s i := by
      by_contra! no; have eq i := le_antisymm (no i) (prob s i); have h := unit s; simp [eq] at h
    obtain ⟨i,h⟩ := ex; exact ⟨i,mem_univ _,mul_pos h (positive i)⟩
  constructor
  · intro T l u pl lu inside outside h low val
    let C := univ\T
    have sumC (f : I → ℝ) : (∑ i∈C,f i)+(∑ i∈T,f i)=∑ i,f i := sum_sdiff (subset_univ T)
    have c s : (∑ i∈C,p s i)=1-h s := by have eq := sumC (p s); rw [unit] at eq; dsimp [h]; linarith
    have lowT s : (∑ i∈T,(p s i*low i))=u*h s := by
      rw [mul_sum]; apply sum_congr rfl; intro i hi; dsimp only [low]; rw [ite_eq_left hi,mul_comm]
    have lowC s : (∑ i∈C,(p s i*low i))=l*(1-h s) := by
      rw [←c,mul_sum]; apply sum_congr rfl; intro i hi; dsimp only [low]
      rw [ite_eq_right (mem_sdiff.mp hi).2,mul_comm]
    constructor
    · dsimp only [credit,val]; apply sum_congr rfl; intro s _
      rw [←sumC (fun i ↦ p s i*low i),lowT,lowC,add_comm (l*_)]
    · dsimp only [newC,credit,val]; apply sum_le_sum; intro s _
      let X := ∑ i∈T,(p s i*r i); let Y := ∑ i∈C,(p s i*r i)
      have x : u*h s≤X := by
        rw [mul_sum]; apply sum_le_sum; intro i hi; rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (inside i hi) (prob _ _)
      have y : Y≤l*(1-h s) := by
        rw [←c,mul_sum]; apply sum_le_sum; intro i hi; rw [mul_comm l]
        exact mul_le_mul_of_nonneg_left (outside i (mem_sdiff.mp hi).2) (prob _ _)
      have H : 0≤h s := sum_nonneg (fun i _ ↦ prob s i)
      have C0 : 0≤1-h s := c s ▸ sum_nonneg (fun i _ ↦ prob s i)
      have den : 0<u*h s+l*(1-h s) := by nlinarith only [mul_nonneg (sub_nonneg.mpr lu.le) H,pl]
      rw [div_le_div_iff₀ den (nz s)]; have eq := sumC (fun i ↦ p s i*r i); change Y+X=Z s at eq
      change w s*(u*h s)*Z s≤w s*X*_; rw [←eq]
      have bound := mul_le_mul y x (mul_nonneg (pl.trans lu).le H) (mul_nonneg pl.le C0)
      nlinarith only [mul_nonneg (weights s) (sub_nonneg.mpr bound)]
  · have one i : base {i}=∑ s,w s*p s i := by simp [base,credit,unit]
    have row i : newC {i}=∑ s,w s*(p s i*r i)/Z s := by simp [newC,credit,Z]
    constructor
    · intro eq; have vd i := eq {i}; simp only [one,row] at vd
      let D := fun s i ↦ w s*p s i*(r i-Z s)^2/Z s
      have zero : (∑ s,∑ i,D s i)=0 := by
        have identity s : (∑ i,D s i)=∑ i,r i*(w s*(p s i*r i)/Z s-w s*p s i) := by
          have delta i : D s i-r i*(w s*(p s i*r i)/Z s-w s*p s i)=
              w s*Z s*p s i-w s*(p s i*r i) := by dsimp only [D]; field_simp [(nz s).ne']; ring
          rw [←sub_eq_zero,←sum_sub_distrib]
          simp only [delta,sum_sub_distrib,←mul_sum,unit,mul_one]
          change w s*Z s-w s*Z s=0; ring
        simp_rw [identity]; rw [sum_comm]
        simp only [←mul_sum,sum_sub_distrib,vd,sub_self,mul_zero,sum_const_zero]
      have non s i : 0≤D s i :=
        div_nonneg (mul_nonneg (mul_nonneg (weights _) (prob _ _)) (sq_nonneg _)) (nz s).le
      have recover s i (ws : 0<w s) (pi : 0<p s i) : r i=Z s := by
        have bound := (single_le_sum (s:=univ) (fun j _ ↦ non s j) (mem_univ i)).trans
          (single_le_sum (s:=univ) (fun u _ ↦ sum_nonneg (fun j _ ↦ non u j)) (mem_univ s))
        rw [zero] at bound; by_contra ne; have pos : 0<D s i :=
          div_pos (mul_pos (mul_pos ws pi) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))) (nz s)
        linarith
      exact fun s h i j hi hj ↦ (recover s i h hi).trans (recover s j h hj).symm
    · intro same T; dsimp only [base,newC,credit]; apply sum_congr rfl; intro s _
      simp only [mul_one,unit,div_one]; change w s*_ / Z s=_
      by_cases ws : w s=0
      · simp [ws]
      · have point i : p s i*r i=p s i*Z s := by
          by_cases pi : p s i=0
          · simp [pi]
          · have z : Z s=r i := by
              change (∑ j,(p s j*r j))=r i; conv_rhs => rw [←one_mul (r i),←unit s,Finset.sum_mul]
              apply sum_congr rfl; intro j _; by_cases pj : p s j=0
              · simp [pj]
              · rw [same s (lt_of_le_of_ne (weights s) (Ne.symm ws)) j i
                  (lt_of_le_of_ne (prob s j) (Ne.symm pj)) (lt_of_le_of_ne (prob s i) (Ne.symm pi))]
            rw [z]
        simp_rw [point]; rw [←sum_mul]; field_simp [(nz s).ne']

end MathlibExt.Probability.WitnessRaceOrderGapStability
