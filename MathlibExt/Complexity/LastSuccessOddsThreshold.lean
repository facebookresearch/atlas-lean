/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Backward odds determine when to stop on the last success.**
Read independent bits in reverse index order, so index zero is observed last. On a one,
stopping wins exactly when every remaining bit is zero; on a zero, continue. Each bias
is in $[0,1)$. Stop on a one whenever the remaining odds sum is at most one. This policy
is optimal even against randomized rules depending on the entire observed history. At a
one, stopping is strictly better for a remaining sum below one and ties at one. For some
terminal suffix the optimum is its all-failure probability times its odds sum; the suffix
is the whole sequence or crosses one for the first time. Empty horizons are included.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, sets up independent coordinates of a finite
product law. The last-success stopping policy for unequal biases is proved here. -/
theorem last_success_odds_threshold (p : ℕ → ℝ) (hp : ∀ i, p i ∈ Set.Ico (0 : ℝ) 1) :
    let Q := fun n => ∏ i ∈ range n, (1-p i)
    let o := fun i => p i/(1-p i); let R := fun n => ∑ i ∈ range n, o i
    let V : ℕ → ℝ := Nat.rec (0:ℝ) (fun n v => (1-p n)*v+p n*max (Q n) v)
    let pay := fun (s : ℕ → ℕ → ℝ) => Nat.rec (motive := fun _ => ℕ → ℝ)
      (fun _ : ℕ => (0:ℝ)) (fun n f h =>
      (1-p n)*f (2*h)+p n*(s n h*Q n+(1-s n h)*f (2*h+1)))
    let stop := fun n (_ : ℕ) => if R n≤1 then (1:ℝ) else 0
    (∀ n,(V n<Q n ↔ R n<1) ∧ (V n=Q n ↔ R n=1)) ∧
      (∀ n h,pay stop n h=V n ∧ ∀ s,(∀ j i,s j i∈Set.Icc (0 : ℝ) 1) → pay s n h≤V n) ∧
      ∀ n,∃ k≤n,V n=Q k*R k ∧ (k=n ∨ 1≤R k) ∧ (∀ j<k,R j≤1) := by
  intro Q o R V pay stop
  have pos n : 0<Q n := prod_pos fun i _ => sub_pos.mpr (hp i).2
  have nn i : 0≤o i := div_nonneg (hp i).1 (sub_pos.mpr (hp i).2).le
  have qr i : Q (i+1)=Q i*(1-p i) := prod_range_succ ..
  have rr i : R (i+1)=R i+o i := sum_range_succ ..
  have cancel i : (1-p i)*o i=p i := by dsimp only [o]; field_simp [(sub_pos.mpr (hp i).2).ne']
  have step n : V (n+1)=(1-p n)*V n+p n*max (Q n) (V n) := rfl
  have inv n : Q n*R n≤V n ∧ (R n≤1 → V n=Q n*R n) := by
    induction n with
    | zero => simp [Q,R,V]
    | succ n ih =>
      have e : Q (n+1)*R (n+1)=(1-p n)*(Q n*R n)+p n*Q n := by
        rw [qr,rr]; linear_combination Q n*cancel n
      rw [e,step]; constructor
      · exact add_le_add (mul_le_mul_of_nonneg_left ih.1 (sub_pos.mpr (hp n).2).le)
          (mul_le_mul_of_nonneg_left (le_max_left ..) (hp n).1)
      · intro low; rw [rr] at low; have l : R n≤1 := by linarith only [low,nn n]
        have le : Q n*R n≤Q n := by nlinarith only [mul_nonneg (pos n).le (sub_nonneg.mpr l)]
        rw [ih.2 l,max_eq_left le]
  have cmp n : (V n<Q n ↔ R n<1) ∧ (V n=Q n ↔ R n=1) := by
    rcases le_or_gt (R n) 1 with l|l
    · rw [(inv n).2 l]; constructor
      · simpa only [mul_one] using (mul_lt_mul_iff_right₀ (pos n) : Q n*R n<Q n*1 ↔ _)
      · simpa only [mul_one] using (mul_right_inj' (pos n).ne' : Q n*R n=Q n*1 ↔ _)
    · have v : Q n<V n := lt_of_lt_of_le (by nlinarith only [mul_pos (pos n) (sub_pos.mpr l)])
        (inv n).1
      simp [not_lt.mpr v.le,v.ne',not_lt.mpr l.le,l.ne']
  have c n : V n≤Q n ↔ R n≤1 := by
    rw [le_iff_lt_or_eq,le_iff_lt_or_eq (a := R n)]; rw [(cmp n).1,(cmp n).2]
  refine ⟨cmp,?_,?_⟩
  · intro n; induction n with
    | zero => intro h; exact ⟨rfl,fun _ _ => le_rfl⟩
    | succ n ih =>
      intro h; rw [step]; constructor
      · change (1-p n)*pay stop n _+p n*(stop n h*Q n+(1-stop n h)*pay stop n _)=_
        rw [(ih _).1,(ih _).1]; by_cases le : R n≤1
        · simp [stop,le,max_eq_left ((c n).mpr le)]
        · simp [stop,le,max_eq_right (le_of_not_ge (fun v => le ((c n).mp v)))]
      · intro s hs; change (1-p n)*pay s n _+p n*(s n h*Q n+(1-s n h)*pay s n _)≤_
        apply add_le_add (mul_le_mul_of_nonneg_left ((ih _).2 s hs) (sub_pos.mpr (hp n).2).le)
        apply mul_le_mul_of_nonneg_left _ (hp n).1
        have a := le_max_left (Q n) (V n)
        have b := ((ih (2*h+1)).2 s hs).trans (le_max_right (Q n) _)
        linarith only [mul_le_mul_of_nonneg_left a (hs n h).1,
          mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (hs n h).2)]
  · intro n; induction n with
    | zero => exact ⟨0,le_rfl,by simp [V,Q,R],Or.inl rfl,by omega⟩
    | succ n ih =>
      by_cases l : R n≤1
      · refine ⟨n+1,le_rfl,?_,Or.inl rfl,?_⟩
        · rw [step,max_eq_left ((c n).mpr l),(inv n).2 l,qr,rr]; linear_combination -Q n*cancel n
        · intro j lt; apply le_trans _ l; exact sum_le_sum_of_subset_of_nonneg
            (range_mono (by omega)) (fun i _ _ => nn i)
      · obtain ⟨k,b,e,g,u⟩ := ih; refine ⟨k,by omega,?_,Or.inr ?_,u⟩
        · rw [step,max_eq_right (le_of_not_ge (fun v => l ((c n).mp v)))]; linear_combination e
        · rcases g with rfl|h
          · exact (lt_of_not_ge l).le
          · exact h

end MathlibExt.Probability
