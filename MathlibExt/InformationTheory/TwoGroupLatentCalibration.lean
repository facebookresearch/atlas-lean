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

/-- **Calibrating two binary readouts from two unlabeled groups.**
The groups have ordered latent-one probabilities $p<q$. Each readout has its own pair of
conditional response probabilities, shared across groups and distinct within each pair.
The two responses are independent conditional on the hidden class. The two observed means
and their covariance in each group determine both group probabilities and all four readout
probabilities. The positive square root fixes the orientation $q>p$; no assumption about
which way either readout ranks the classes is needed.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise III.11, p. 331 (two-class sampling).
Proved here: recovery of both group proportions and both readouts from the two tables.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem two_group_latent_calibration (p q a b c d : ℝ) (pq : p < q)
    (ab : a ≠ b) (cd : c ≠ d) :
    let X := fun s => (1-s)*a+s*b
    let Y := fun s => (1-s)*c+s*d
    let V := fun s => (1-s)*a*c+s*b*d-X s*Y s
    let U := X q-X p
    let W := Y q-Y p
    let T := U*W
    let K := (V q-V p)/T
    let D := 1/sqrt (4*(V p/T)+(1+K)^2)
    let P := (1-D*(1+K))/2
    let Q := P+D
    T≠0 ∧ D=q-p ∧ P=p ∧ Q=q ∧
      X p-P*U/D=a ∧ X p+(1-P)*U/D=b ∧ Y p-P*W/D=c ∧ Y p+(1-P)*W/D=d := by
  intro X Y V U W T K D P Q
  have pos := sub_pos.mpr pq
  have xu : U=(q-p)*(b-a) := by dsimp only [U,X]; ring
  have yw : W=(q-p)*(d-c) := by dsimp only [W,Y]; ring
  have v s : V s=s*(1-s)*(b-a)*(d-c) := by dsimp only [V,X,Y]; ring
  have nz₁ := sub_ne_zero.mpr ab.symm; have nz₂ := sub_ne_zero.mpr cd.symm
  have tn : T≠0 := by
    dsimp only [T]; rw [xu,yw]
    exact mul_ne_zero (mul_ne_zero pos.ne' nz₁) (mul_ne_zero pos.ne' nz₂)
  have odds : K=(1-p-q)/(q-p) := by
    dsimp only [K,T]; rw [v,v,xu,yw]; field_simp [pos.ne',nz₁,nz₂]; ring
  have vfrac : V p/T=p*(1-p)/(q-p)^2 := by
    dsimp only [T]; rw [v,xu,yw]; field_simp [pos.ne',nz₁,nz₂]
  have arg : 4*(V p/T)+(1+K)^2=(1/(q-p))^2 := by
    rw [vfrac,odds]; field_simp [pos.ne']; ring
  have delta : D=q-p := by dsimp only [D]; rw [arg,sqrt_sq (one_div_pos.mpr pos).le,one_div_one_div]
  have pp : P=p := by dsimp only [P]; rw [delta,odds]; field_simp [pos.ne']; ring
  refine ⟨tn,delta,pp,by dsimp only [Q]; rw [pp,delta]; ring,?_⟩
  rw [pp,delta,xu,yw]; dsimp only [X,Y]; refine ⟨?_,?_,?_,?_⟩ <;>
    field_simp [pos.ne'] <;> ring

end InformationTheory
