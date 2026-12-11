/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import MathlibExt.InformationTheory.LogSum
import Mathlib.Algebra.BigOperators.Field

namespace InformationTheory

open Finset Real

/-- **Uniform finite sources have an explicit Hamming rate–distortion curve.**
For a uniform source on $m\ge2$ symbols and a positive probability-of-error budget $D$,
put $s=\min(D,1-1/m)$. The least mutual information of a reproduction on the same alphabet
is $\log m+(1-s)\log(1-s)+s\log(s/(m-1))$ nats. Uniform reconstruction with posterior
probabilities $1-s$ on the matching symbol and $s/(m-1)$ on each other symbol attains it.
Above the threshold the information cost is zero. Competitors may use any reproduction
weights and posterior rows whose mixture is the source, including zero weights or entries.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part V, Exercise V.6, displayed uniform-source formula, p. 546. The exercise
asks for the uniform memoryless source's piecewise rate–distortion function. The attained finite
posterior-law minimum in nats for positive budgets, including an explicit attaining
reconstruction, is proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem uniform_hamming_rate {X : Type*} [Fintype X]
    (card : 2 ≤ Fintype.card X) (D : ℝ) (dp : 0 < D) :
    let m : ℝ := Fintype.card X
    let s := min D (1 - 1 / m)
    let law := fun f : X → ℝ => (∀ i, 0 ≤ f i) ∧ (∑ i, f i) = 1
    let info := fun (w : X → ℝ) (r : X → X → ℝ) => log m - ∑ y, w y * ∑ x, negMulLog (r y x)
    let err := fun (w : X → ℝ) (r : X → X → ℝ) => ∑ y, w y * (1 - r y y)
    let v := log m + (1 - s) * log (1 - s) + s * log (s / (m - 1))
    IsLeast {a | ∃ w r, law w ∧ (∀ y, law (r y)) ∧ (∀ x, ∑ y, w y * r y x = 1 / m) ∧
      err w r ≤ D ∧ a = info w r} v ∧ (1 - 1 / m ≤ D → v = 0) := by
  classical
  intro m s law info err v
  have m2 : (2:ℝ)≤m := by dsimp only [m]; exact_mod_cast card
  have m0 : 0<m := by linarith
  have t0 : 0<1-1/m := by rw [sub_pos,div_lt_one m0]; linarith
  have sp : 0<s := lt_min dp t0
  have ss : s≤1-1/m := min_le_right _ _
  have s1 : 0<1-s := by linarith [one_div_pos.mpr m0]
  have mm : m-1≠0 := by linarith
  let o := s/(m-1); have op : 0<o := div_pos sp (by linarith)
  let k := fun y x : X => if x=y then 1-s else o
  have count (x : X) (a b : ℝ) : (∑ j : X, if j=x then a else b) = a+(m-1)*b := by
    have e j : (if j=x then a else b)=(if j=x then a-b else 0)+b := by split <;> ring
    simp_rw [e,sum_add_distrib]; simp [m]; ring
  have on : (m-1)*o=s := by dsimp [o]; field_simp [mm]
  have kn y : law (k y) :=
    ⟨fun x => by dsimp [k]; split <;> first | exact s1.le | exact op.le,
      by dsimp [k]; rw [count,on]; ring⟩
  let u := fun _ : X => 1/m
  have un : law u := ⟨fun _ => (one_div_pos.mpr m0).le,by simp [u,m,m0.ne']⟩
  have col x : ∑ y,u y*k y x=1/m := by
    dsimp only [u,k]
    rw [← mul_sum]
    rw [show (∑ y : X, if x=y then 1-s else o) = ∑ y : X, if y=x then 1-s else o by
      apply sum_congr rfl; intro y _; by_cases h : x=y <;> simp [h,Ne.symm],count,on]; ring
  have ke : err u k=s := by
    dsimp only [err,k]
    simp only [ite_true,sub_sub_cancel,← sum_mul,un.2,one_mul]
  let A := log (1-s); let B := log o
  have cost y (r : X → ℝ) (rn : ∑ x,r x=1) : (∑ x,r x*log (k y x))=r y*A+(1-r y)*B := by
    have atom x : r x*log (k y x) = (if x=y then r y*(A-B) else 0)+r x*B := by
      by_cases h : x=y <;> simp [k,h,A,B]; ring
    simp_rw [atom,sum_add_distrib,← sum_mul,rn,one_mul]; simp; ring
  have H y (r : X → ℝ) (rl : law r) : (∑ x,negMulLog (r x)) ≤ -(r y*A+(1-r y)*B) := by
    have kp x : 0<k y x := by dsimp [k]; split <;> assumption
    have kl := sum_mul_log_sum_div_sum_le_sum_mul_log_div univ r (k y)
      (fun x _ => (rl.1 x)) (fun x _ => kp x)
    have term x : r x*log (r x/k y x) = -negMulLog (r x)-r x*log (k y x) := by
      rcases (rl.1 x).eq_or_lt with h|h
      · simp [← h]
      · rw [log_div h.ne' (kp x).ne',negMulLog_def]; ring
    rw [rl.2,(kn y).2,div_one,log_one,mul_zero] at kl
    simp_rw [term,sum_sub_distrib,sum_neg_distrib,cost y r rl.2] at kl
    linarith
  have val : info u k=v := by
    have hh y : (∑ x,negMulLog (k y x)) = -((1-s)*A+s*B) := by
      simp only [negMulLog_def,neg_mul,sum_neg_distrib]; rw [cost y (k y) (kn y).2]; simp [k]
    dsimp only [info]; simp_rw [hh,← sum_mul,un.2,one_mul]; dsimp [v,A,B,o]; ring
  have slope : B≤A := log_le_log op (by
    dsimp [o]; apply (div_le_iff₀ (by linarith : 0<m-1)).mpr
    have sm := le_sub_iff_add_le.mp ss; field_simp at sm; nlinarith)
  have high (h : 1-1/m≤D) : s=1-1/m := min_eq_right h
  have equal (h : 1-1/m≤D) : o=1-s := by rw [high h]; dsimp [o]; rw [high h]; field_simp [mm]; ring
  refine ⟨⟨⟨u,k,un,kn,col,ke.trans_le (min_le_left _ _),val.symm⟩,?_⟩,?_⟩
  · rintro _ ⟨w,r,wl,rl,_,feas,rfl⟩
    have le := sum_le_sum (s := univ) fun y _ =>
      mul_le_mul_of_nonneg_left (H y (r y) (rl y)) (wl.1 y)
    have iden : (∑ y,w y*(-(r y y*A+(1-r y y)*B))) = -A+(err w r)*(A-B) := by
      have atom y : w y*(-(r y y*A+(1-r y y)*B))=w y*(-A)+(w y*(1-r y y))*(A-B) := by ring
      simp_rw [atom,sum_add_distrib,← sum_mul,wl.2,one_mul]; rfl
    rw [iden] at le; change log m+(1-s)*A+s*B ≤ log m-_; rcases le_total D (1-1/m) with h|h
    · have h' : err w r≤s := by rw [show s=D from min_eq_left h]; exact feas
      nlinarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr slope)]
    · have same : B=A := congrArg log (equal h); rw [same] at le ⊢; linarith
  · intro h
    change log m+(1-s)*A+s*B=0
    rw [show B=A from congrArg log (equal h)]
    dsimp [A]
    rw [high h,sub_sub_cancel,one_div,log_inv]
    ring

end InformationTheory
