/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Opposite exclusive atoms identify both laws in a pair of contaminated mixtures.**
Take two cube laws $u,v$, each positive at an atom where the other vanishes. Observe only
$p=(1-a)u+av$ and $q=(1-b)u+bv$ with unknown $0<a<b<1$. The smallest $p/q$ on positive
$q$ atoms is $R=a/b$; the smallest reverse ratio is $S=(1-b)/(1-a)$. In particular
$b=(1-S)/(1-RS)$ and $a=Rb$, and the two original mass tables are recovered by a linear
inverse. Atoms absent from both observations need not be assigned a likelihood ratio.

Source: G. Blanchard, M. Flaska, G. Handy, S. Pozzi and C. Scott, *Classification with
asymmetric label noise: consistency and maximal denoising*,
[arXiv:1303.1208v3](https://arxiv.org/abs/1303.1208v3): the model (1)–(2) with
$P_0=u$, $P_1=v$, $\pi_0=a$, $\pi_1=1-b$; Lemma 2 and Proposition 8, equation (12), for the
two least ratios; the remark after Proposition 8 for exclusive atoms; and Theorem 12 with
equation (14) for the unique recovery of both fractions and both laws. The explicit inverse
formulas for $u$ and $v$ solve the two mixture equations, as the proof of Theorem 12 does by
subtracting them; no novelty is claimed for them. -/
theorem cube_contamination_demixing {n : ℕ} (u v : BoolCube n → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) (U : (∑ x, u x) = 1) (V : (∑ x, v x) = 1)
    (pureU : ∃ x, 0 < u x ∧ v x = 0) (pureV : ∃ x, u x = 0 ∧ 0 < v x)
    (a b : ℝ) (ha : 0 < a) (ab : a < b) (hb : b < 1) :
    let mix := fun t x => (1-t)*u x+t*v x
    let p := mix a; let q := mix b
    (∑ x,p x)=1 ∧ (∑ x,q x)=1 ∧
      IsLeast {r : ℝ | ∃ x,0<q x ∧ r=p x/q x} (a/b) ∧
      IsLeast {r : ℝ | ∃ x,0<p x ∧ r=q x/p x} ((1-b)/(1-a)) ∧
      ∀ R S : ℝ, IsLeast {r : ℝ | ∃ x,0<q x ∧ r=p x/q x} R →
        IsLeast {r : ℝ | ∃ x,0<p x ∧ r=q x/p x} S →
        let B := (1-S)/(1-R*S); let A := R*B
        B=b ∧ A=a ∧ ∀ x,u x=(B*p x-A*q x)/(B-A) ∧
          v x=((1-A)*q x-(1-B)*p x)/(B-A) := by
  classical
  intro mix p q
  have norm t : (∑ x,mix t x)=1 := by dsimp only [mix]; simp_rw [sum_add_distrib,←mul_sum,U,V]; ring
  have pb := ha.trans ab; have ca := sub_pos.mpr (ab.trans hb); have cb := sub_pos.mpr hb
  obtain ⟨x,px,zx⟩ := pureU; obtain ⟨y,zy,py⟩ := pureV
  have low : IsLeast {r : ℝ | ∃ x,0<q x ∧ r=p x/q x} (a/b) := by
    constructor
    · refine ⟨y,?_,?_⟩ <;> dsimp only [q,p,mix] <;> rw [zy,mul_zero,zero_add]
      · exact mul_pos pb py
      · rw [mul_zero,zero_add]; field_simp
    · rintro _ ⟨z,positive,rfl⟩; apply (div_le_div_iff₀ pb positive).mpr
      dsimp only [p,q,mix]; nlinarith only [mul_nonneg (sub_pos.mpr ab).le (hu z)]
  have rev : IsLeast {r : ℝ | ∃ x,0<p x ∧ r=q x/p x} ((1-b)/(1-a)) := by
    constructor
    · refine ⟨x,?_,?_⟩ <;> dsimp only [q,p,mix] <;> rw [zx,mul_zero,add_zero]
      · exact mul_pos ca px
      · rw [mul_zero,add_zero]; field_simp
    · rintro _ ⟨z,positive,rfl⟩; apply (div_le_div_iff₀ ca positive).mpr
      dsimp only [p,q,mix]; nlinarith only [mul_nonneg (sub_pos.mpr ab).le (hv z)]
  refine ⟨norm a,norm b,low,rev,?_⟩; intro R S hR hS B A
  have r := hR.unique low; have s := hS.unique rev
  have denom : 1-R*S=(b-a)/(b*(1-a)) := by rw [r,s]; field_simp; ring
  have eqB : B=b := by
    dsimp only [B]; rw [denom,s]; field_simp [(sub_pos.mpr ab).ne',pb.ne',ca.ne']; ring
  have eqA : A=a := by dsimp only [A]; rw [eqB,r]; field_simp
  refine ⟨eqB,eqA,?_⟩; intro z; rw [eqA,eqB]; dsimp only [p,q,mix]
  constructor <;> field_simp [(sub_pos.mpr ab).ne'] <;> ring

end BooleanCube
