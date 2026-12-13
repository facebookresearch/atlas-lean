/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set

/-- **The best single-contact half-circle timetable switches at miss probability one third.**
Place four distinct appointments on $2n$ slots, $n\ge3$. Choose a half-circle of $n$
consecutive slots uniformly. Each appointment there is missed independently with chance
$0<q<1$; the objective is exactly one successful contact. Group complementary starts in
$n$ pairs. Let $A$ count pairs split zero/four and $B$ those split two/two; all others
split one/three. At least one pair splits two/two. Below $q=1/3$ precisely the layouts
with $A=0,B=1$ maximize; above it exactly $B=n$ maximize; at equality precisely $A=0$
maximize. The scores omit the common positive factor $(1-q)/(2n)$. The bound holds even
for abstract half-window counts bounded by four that move by at most one and end at the
complement of their starting count. A balanced layout uses two antipodal pairs; a single
antipodal pair plus two adjacent extra sites realizes the other optimum. The regression
counts actual missed appointments and starts on an eight-slot circle.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, describes independent finite-coordinate
sampling. The switch in optimal timetables under a one-contact objective is derived here. -/
theorem half_circle_single_contact (n : ℕ) (hn : 3 ≤ n) (q : ℝ) (pq : q ∈ Ioo (0 : ℝ) 1) :
    let ok := fun f : ℕ → ℕ => (∀ j≤n,f j≤4) ∧ f 0+f n=4 ∧
      ∀ j<n,f j≤f (j+1)+1 ∧ f (j+1)≤f j+1
    let cnt := fun (f : ℕ → ℕ) (p : ℕ → Bool) => ((range n).filter fun j => p (f j)).card
    let A := fun f => cnt f (fun k => decide (k=0 ∨ k=4))
    let B := fun f => cnt f (fun k => decide (k=2))
    let Z := 4*q^3; let O := 1+3*q^2; let T := 4*q
    let score := fun f => (n:ℝ)*O+(A f:ℝ)*(Z-O)+(B f:ℝ)*(T-O)
    let best := if q<1/3 then (n:ℝ)*O+T-O else n*T
    (∀ f,ok f → 1≤B f ∧ score f≤best ∧
      (score f=best ↔ A f=0 ∧ (q<1/3 → B f=1) ∧ (1/3<q → B f=n))) ∧
      (∃ f,ok f ∧ A f=0 ∧ B f=1) ∧ (∃ f,ok f ∧ A f=0 ∧ B f=n) := by
  classical
  intro ok cnt A B Z O T score best
  have neg : Z<O := by
    dsimp only [Z,O]; nlinarith only [mul_pos (sub_pos.mpr pq.2)
      (show 0<4*q^2+q+1 by positivity [pq.1]),sq_nonneg q]
  have cmp : T-O=(1-q)*(3*q-1) := by dsimp only [T,O]; ring
  constructor
  · intro f good; obtain ⟨cap,edge,step⟩ := good
    have hit : ∃ j<n,f j=2 := by
      by_contra! none
      have same j (h : j≤n) : (f 0<2 → f j<2) ∧ (2<f 0 → 2<f j) := by
        induction j with
        | zero => exact ⟨id,id⟩
        | succ j ih =>
          have st := step j (by omega); obtain ⟨l,r⟩ := ih (by omega)
          by_cases last : j+1=n
          · subst n; constructor <;> intro z <;> have e := none 0 (by omega) <;> omega
          · have e := none (j+1) (by omega); constructor <;> intro z <;> omega
      have e := same n le_rfl; have no := none 0 (by omega); omega
    have live : 1≤B f := by
      obtain ⟨j,hj,eq⟩ := hit; apply card_pos.mpr
      exact ⟨j,by simp [mem_filter,Finset.mem_range,hj,eq]⟩
    have nb : B f≤n := (card_filter_le ..).trans_eq (card_range n)
    have nr : (B f:ℝ)≤n := by exact_mod_cast nb
    have br : (1:ℝ)≤B f := by exact_mod_cast live
    have ar : 0≤(A f:ℝ) := by positivity
    refine ⟨live,?_⟩; dsimp only [score,best]
    rcases lt_trichotomy q (1/3) with low|tie|high
    · rw [ite_eq_left low]
      have d : T-O<0 := by rw [cmp]; exact mul_neg_of_pos_of_neg (sub_pos.mpr pq.2) (by linarith)
      have h := mul_nonpos_of_nonneg_of_nonpos ar (sub_neg.mpr neg).le
      have g := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr br) d.le
      refine ⟨by nlinarith only [h,g],?_⟩
      simp only [low,true_implies,low.not_gt,false_implies,and_true]
      constructor
      · intro e; constructor
        · by_contra! x; have pos : 0<(A f:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero x
          nlinarith only [e,mul_neg_of_pos_of_neg pos (sub_neg.mpr neg),g]
        · by_contra! x; have pos : (1:ℝ)<B f := by exact_mod_cast lt_of_le_of_ne live (Ne.symm x)
          nlinarith only [e,h,mul_neg_of_pos_of_neg (sub_pos.mpr pos) d]
      · rintro ⟨z,b⟩; rw [z,b]; push_cast; ring
    · subst q; norm_num only [lt_self_iff_false,ite_false,false_implies,and_true]
      constructor
      · linarith only [ar]
      · constructor
        · intro eq; by_contra! ap
          have pos : 0<(A f:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ap
          linarith only [eq,pos]
        · intro eq; rw [eq]; push_cast; ring
    · rw [ite_eq_right high.not_gt]
      have d : 0<T-O := by rw [cmp]; exact mul_pos (sub_pos.mpr pq.2) (by linarith)
      have h := mul_nonpos_of_nonneg_of_nonpos ar (sub_neg.mpr neg).le
      have g := mul_nonneg (sub_nonneg.mpr nr) d.le
      refine ⟨by nlinarith only [h,g],?_⟩
      simp only [high,true_implies,high.not_gt,false_implies,true_and]
      constructor
      · intro e; constructor
        · by_contra! x; have pos : 0<(A f:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero x
          nlinarith only [e,mul_neg_of_pos_of_neg pos (sub_neg.mpr neg),g]
        · by_contra! x; have pos : (B f:ℝ)<n := by exact_mod_cast lt_of_le_of_ne nb x
          nlinarith only [e,h,mul_pos (sub_pos.mpr pos) d]
      · rintro ⟨z,b⟩; rw [z,b]; push_cast; ring
  · let f := fun j : ℕ => if j=0 ∨ j=n then 2 else 1
    have is (j : ℕ) : f j=1 ∨ f j=2 := by dsimp only [f]; split <;> simp
    refine ⟨⟨f,⟨fun j _ => by rcases is j with e|e <;> omega,by simp [f],?_⟩,?_,?_⟩,
      ⟨fun _ => 2,⟨fun _ _ => by norm_num,rfl,fun _ _ => by norm_num⟩,?_,?_⟩⟩
    · intro j _; rcases is j with e|e <;> rcases is (j+1) with z|z <;> omega
    · suffices off : ∀ j<n,¬f j=0 ∧ ¬f j=4 by simpa [A,cnt] using off
      intro j _; rcases is j with e|e <;> omega
    · dsimp only [B,cnt]; have eq : ((range n).filter fun j => decide (f j=2))={0} := by
        ext j; simp [f,Finset.mem_range]; by_cases z : j=0 <;> simp [z] <;> omega
      rw [eq,Finset.card_singleton]
    · simp [A,cnt]
    · simp [B,cnt]

end MathlibExt.Probability
