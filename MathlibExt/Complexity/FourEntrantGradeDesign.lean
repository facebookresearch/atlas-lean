/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Set

private noncomputable def risk (v x : ℝ) := v*x^4+(1+x)*(1-x)^3/2

private theorem splitExists (v : ℝ) (pos : 0 < v) :
    ∃ r∈Ioo (0:ℝ) 1,4*v*r^3=(1-r)^2*(1+2*r) := by
  let f := fun x : ℝ => 4*v*x^3-(1-x)^2*(1+2*x)
  have l : f 0<0 := by norm_num [f]
  have h : 0<f 1 := by dsimp [f]; linarith
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc zero_le_one (by dsimp only [f]; fun_prop)
    (show (0:ℝ)∈Icc (f 0) (f 1) from ⟨l.le,h.le⟩)
  exact ⟨x,⟨lt_of_le_of_ne hx.1 (by rintro rfl; linarith),
    lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩,sub_eq_zero.mp e⟩

private theorem splitStrict (v r : ℝ) (pos : 0 < v) (hr : r ∈ Ioo (0 : ℝ) 1)
    (eqn : 4 * v * r ^ 3 = (1 - r) ^ 2 * (1 + 2 * r)) (x : ℝ)
    (hx : x ∈ Icc (0 : ℝ) 1) (ne : x ≠ r) :
    risk v r < risk v x := by
  let A := x^2+2*x*r+3*r^2
  let B := x*(1-x)+x*(1-r)+r*(1-x)+3*r*(1-r)
  have pa : 0<A := by
    dsimp only [A]; nlinarith only [sq_nonneg x,mul_nonneg hx.1 hr.1.le,sq_pos_of_pos hr.1]
  have pb : 0≤B := by
    dsimp only [B]; nlinarith only [mul_nonneg hx.1 (sub_nonneg.mpr hx.2),
      mul_nonneg hx.1 (sub_nonneg.mpr hr.2.le),mul_nonneg hr.1.le (sub_nonneg.mpr hx.2),
      mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)]
  have exactDiff : 2*(risk v x-risk v r)=(x-r)^2*(2*v*A+B) := by
    dsimp only [A,B,risk]; linear_combination 2*(x-r)*eqn
  have p := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    (add_pos_of_pos_of_nonneg (mul_pos (mul_pos (by norm_num : (0:ℝ)<2) pos) pa) pb)
  linarith only [p,exactDiff]

/-- **Four contestants favor unequal score-level frequencies when a winner must beat everyone.**
Four contestants independently draw ordered grades. In every pair match the higher grade
wins; a tie is settled by its own independent fair coin. The event to minimize is that
nobody beats all three opponents. With a single grade its probability is one half. On
adding a new highest grade, assign a fraction $x\in[0,1]$ to the old grades with their
relative frequencies unchanged. Four old grades preserve the old failure risk. With
three contestants on the new grade the risk is one quarter; with four it is one half.
With one or two contestants on the new grade there is always an undefeated player.
For every finite grade count, the optimal cumulative splits are unique. If the previous
optimum is $v$, the new optimizing fraction $r$ solves $4vr^3=(1-r)^2(1+2r)$ strictly
between zero and one. The first such split puts more than half on the lower grade: a
uniform grade law is not optimal, even when there are only two grades.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite draws. The
four-entrant tournament optimization and its optimal grade splits are proved here. -/
theorem four_entrant_grade_design :
    let loss := fun (x : ℕ → ℝ) (n : ℕ) => Nat.rec (1/2:ℝ)
      (fun j e => (x j)^4*e+4*(x j)*(1-x j)^3*(1/4)+(1-x j)^4*(1/2)) n
    ∃ t v : ℕ → ℝ, v 0=1/2 ∧ 1/2<t 0 ∧
      (∀ j,0<v j ∧ t j∈Ioo (0:ℝ) 1 ∧ 4*v j*(t j)^3=(1-t j)^2*(1+2*t j) ∧
        v (j+1)=(t j)^4*v j+(1+t j)*(1-t j)^3/2) ∧
      ∀ n (x : ℕ → ℝ),(∀ j,j<n → x j∈Icc (0:ℝ) 1) →
        v n≤loss x n ∧ (v n=loss x n ↔ ∀ j,j<n → x j=t j) := by
  classical
  intro loss
  let R := fun v : ℝ => if h : 0<v then (splitExists v h).choose else 0
  have prop v (pv : 0<v) : R v∈Ioo (0:ℝ) 1 ∧ 4*v*(R v)^3=(1-R v)^2*(1+2*R v) := by
    simpa only [R,dite_eq_left pv] using (splitExists v pv).choose_spec
  let v : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (1/2:ℝ) (fun _ e => risk e (R e))
  let t := fun n => R (v n)
  have base : v 0=1/2 := rfl
  have step n : v (n+1)=risk (v n) (t n) := rfl
  have pv n : 0<v n := by
    induction n with
    | zero => rw [base]; norm_num
    | succ n ih =>
      have box := (prop _ ih).1; rw [step]; dsimp only [risk,t]
      exact add_pos (mul_pos ih (pow_pos box.1 _)) (div_pos (mul_pos (by linarith [box.1])
        (pow_pos (sub_pos.mpr box.2) _)) (by norm_num))
  have boxes j : t j∈Ioo (0:ℝ) 1 := (prop _ (pv j)).1
  have roots j : 4*v j*(t j)^3=(1-t j)^2*(1+2*t j) := (prop _ (pv j)).2
  have first : 1/2<t 0 := by
    by_contra! small; have box := boxes 0; have e := roots 0; rw [base] at e
    have h : (t 0)^3≤(1/2:ℝ)^3 := pow_le_pow_left₀ box.1.le small _
    have l : (1/2:ℝ)^2≤(1-t 0)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) _
    nlinarith only [h,l,e,mul_pos (sq_pos_of_pos (sub_pos.mpr box.2)) box.1]
  refine ⟨t,v,base,first,fun j => ⟨pv _,boxes _,roots _,by rw [step]; dsimp [risk]; ring⟩,?_⟩
  have recu x n : loss x (n+1)=risk (loss x n) (x n) := by
    change _^4*_+4*_*(1-_)^3*(1/4)+(1-_)^4*(1/2)=_; dsimp only [risk]; ring
  intro n; induction n with
  | zero => intro x _; simp [base,loss]
  | succ n ih =>
    intro x allowed; have h := ih x (fun j hj => allowed j (by omega))
    have box := allowed n (by omega); rw [step,recu]
    have add : risk (v n) (x n)≤risk (loss x n) (x n) := by
      dsimp only [risk]; linarith only [mul_nonneg (sub_nonneg.mpr h.1) (pow_nonneg box.1 4)]
    by_cases e : x n=t n
    · rw [e] at add ⊢; refine ⟨add,?_⟩; constructor
      · intro eq; have old : loss x n=v n := by
          dsimp only [risk] at eq; have z : (loss x n-v n)*(t n)^4=0 := by linarith only [eq]
          exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (pow_pos (boxes n).1 _).ne')
        intro j hj; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
        · exact h.2.mp old.symm j lt
        · exact e
      · intro eq; rw [h.2.mpr (fun j hj => eq j (by omega))]
    · have strict := (splitStrict _ _ (pv n) (boxes n) (roots n) _ box e).trans_le add
      exact ⟨strict.le,⟨fun z => (strict.ne z).elim,fun z => (e (z n (by omega))).elim⟩⟩

end MathlibExt.Probability
