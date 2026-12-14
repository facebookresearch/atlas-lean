/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

/-- **Minimax Hellinger center of two finite laws, with exact regret.**
Use squared Hellinger distance without the factor one half. Normalize the sum of the two
vectors of square-root probabilities to unit length, then square coordinatewise. This
law uniquely minimizes the larger of its two squared distances. Excess radius is the sum
of a scaled squared distance to the center and the absolute difference in affinities to
the endpoints. The identity also holds for disjoint supports.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 117, (7.5) and the sentence following it: squared Hellinger
distance is twice one minus the affinity. Write $D=\sqrt{2+2B(p,q)}$, where $B(p,q)$ is the
affinity of the two laws. Their minimax center, radius $2-D$ and exact regret identity are
proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem hellinger_two_law_center {I : Type*} [Fintype I] (p q : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (pm : ∑ i, p i = 1) (qm : ∑ i, q i = 1) :
    let B := fun (x y : I → ℝ) => ∑ i,sqrt (x i)*sqrt (y i)
    let H := fun x y => 2-2*B x y
    let D := sqrt (2+2*B p q)
    let c := fun i => ((sqrt (p i)+sqrt (q i))/D)^2
    let prob := fun (x : I → ℝ) => (∀ i,0≤x i) ∧ (∑ i,x i)=1
    prob c ∧ H c p=2-D ∧ H c q=2-D ∧ ∀ r, prob r →
      max (H r p) (H r q)-(2-D)=D/2*H r c+|B r p-B r q| ∧
      2-D≤max (H r p) (H r q) ∧ (max (H r p) (H r q)=2-D ↔ r=c) := by
  intro B H D c prob
  have bp : 0≤B p q := sum_nonneg fun i _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have two : 0<2+2*B p q := by linarith
  have pos := sqrt_pos.mpr two; change 0<D at pos
  have sq : D^2=2+2*B p q := sq_sqrt two.le
  have sc i : sqrt (c i)=(sqrt (p i)+sqrt (q i))/D := sqrt_sq (div_nonneg
    (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) pos.le)
  have unit (x : I → ℝ) (hx : ∀ i,0≤x i) i := sq_sqrt (hx i)
  have cm : prob c := by
    refine ⟨fun i => sq_nonneg _,?_⟩; dsimp only [c]; simp_rw [div_pow,←sum_div]
    apply (div_eq_one_iff_eq (pow_ne_zero 2 pos.ne')).mpr; rw [sq]
    have split i : (sqrt (p i)+sqrt (q i))^2=p i+q i+2*(sqrt (p i)*sqrt (q i)) := by
      nlinarith only [unit _ hp i,unit _ hq i]
    simp_rw [split,sum_add_distrib,←mul_sum,pm,qm]; dsimp only [B]; ring
  have comm x y : B x y=B y x := by dsimp only [B]; apply sum_congr rfl; intros; ring
  have self x (hx : prob x) : B x x=1 := by
    dsimp only [B]; simpa only [fun i => Real.mul_self_sqrt (hx.1 i)] using hx.2
  have dot r : D*B r c=B r p+B r q := by
    dsimp only [B]; rw [mul_sum,←sum_add_distrib]; apply sum_congr rfl; intro i _; rw [sc]
    field_simp [pos.ne']
  have left : H c p=2-D := by
    have e := dot p; rw [self p ⟨hp,pm⟩,←comm c p] at e
    dsimp only [H]; apply (mul_left_cancel₀ pos.ne'); nlinarith only [e,sq]
  have right : H c q=2-D := by
    have e := dot q; rw [self q ⟨hq,qm⟩,comm q p,←comm c q] at e
    dsimp only [H]; apply (mul_left_cancel₀ pos.ne'); nlinarith only [e,sq]
  refine ⟨cm,left,right,?_⟩; intro r hr
  have norm : H r c=∑ i,(sqrt (r i)-sqrt (c i))^2 := by
    have eq i : (sqrt (r i)-sqrt (c i))^2=r i+c i-2*(sqrt (r i)*sqrt (c i)) := by
      nlinarith only [unit _ hr.1 i,unit _ cm.1 i]
    simp_rw [eq,sum_sub_distrib,sum_add_distrib,←mul_sum,hr.2,cm.2]; dsimp only [H,B]; ring
  have identity : max (H r p) (H r q)-(2-D)=D/2*H r c+|B r p-B r q| := by
    dsimp only [H]; rcases le_total (B r p) (B r q) with h|h
    · rw [max_eq_left (by linarith),abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [dot r]
    · rw [max_eq_right (by linarith),abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [dot r]
  have nn : 0≤H r c := norm ▸ sum_nonneg fun i _ => sq_nonneg _
  have pn := mul_nonneg (show 0≤D/2 by positivity) nn
  refine ⟨identity,by linarith only [identity,pn,abs_nonneg (B r p-B r q)],⟨?_,?_⟩⟩
  · intro h; have z : H r c=0 := by nlinarith only [identity,h,pos,nn,abs_nonneg (B r p-B r q)]
    rw [norm] at z; funext i
    have e := sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => sq_nonneg (sqrt (r i)-sqrt (c i)))).mp z i (mem_univ _)))
    nlinarith only [congrArg (fun a : ℝ => a^2) e,unit _ hr.1 i,unit _ cm.1 i]
  · rintro rfl; rw [left,right,max_self]

end InformationTheory
