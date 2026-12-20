/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter Finset
open scoped Topology

/-- **A positive fourth derivative gives the first nonzero midpoint correction for the profile.**
Center coordinates at the evaluation point. Let $U$ be four times continuously
differentiable there, with $u=U(0)>0$ and $U U''=-1$ on a neighborhood of zero. Put
$G(t)=\sqrt{U(t)^2+t^2}$ and $V(t)=(G(t)+G(-t))/2$. Then $V(0)=u$, its first three
derivatives vanish at zero, and $V^{(4)}(0)=(2+10U'(0)^2)/u^3>0$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition: proof of Bobkov's Two-Point Inequality, (11.21) and the values
$V_y(0)=U(y)$, $V_y'(0)=V_y''(0)=0$, p. 349; Exercise 11.23, whose hint gives $V_y'''(0)=0$
and $V_y''''(0)=(2+10U'(y)^2)/U(y)^3>0$, p. 374; Remark 11.53, p. 348, which notes that the
argument needs only the equation $UU''=-1$. Here that equation is assumed only near the
point, with $U$ positive and four times continuously differentiable there. The uniform
small-step submartingale assertion (Claim 11.54) is not formalized here. -/
theorem profile_midpoint_fourth_jet (U : ℝ → ℝ) (reg : ContDiffAt ℝ 4 U 0) (pos : 0 < U 0)
    (ode : ∀ᶠ x in 𝓝 (0 : ℝ), U x * iteratedDeriv 2 U x = -1) :
    let G := fun t : ℝ => sqrt ((U t)^2+t^2)
    let V := fun t : ℝ => (G t+G (-t))/2
    V 0=U 0 ∧ iteratedDeriv 1 V 0=0 ∧ iteratedDeriv 2 V 0=0 ∧ iteratedDeriv 3 V 0=0 ∧
      iteratedDeriv 4 V 0=(2+10*(deriv U 0)^2)/(U 0)^3 ∧ 0 < iteratedDeriv 4 V 0 := by
  intro G V
  let u := U 0; let a := deriv U 0
  have pu : 0<u := pos
  have g0 : G 0=u := by simp [G,u,sqrt_sq pos.le]
  have rg : ContDiffAt ℝ 4 G 0 := by dsimp only [G]; fun_prop (disch := norm_num [pos.ne'])
  have r2 : ContDiffAt ℝ 2 (iteratedDeriv 2 U) 0 := by
    rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero]
    exact (reg.derivWithin (m := 3) (by norm_num)).derivWithin (by norm_num)
  have oe : (fun x => U x*iteratedDeriv 2 U x) =ᶠ[𝓝 0] (fun _ => (-1:ℝ)) := ode
  have odeJets (k : ℕ) (h : k≤2) :
      (∑ i∈range (k+1),(k.choose i:ℝ)*iteratedDeriv i U 0*iteratedDeriv (k-i+2) U 0)=
      iteratedDeriv k (fun _ : ℝ => (-1:ℝ)) 0 := by
    have e := oe.iteratedDeriv_eq k
    change iteratedDeriv k (fun x => U x*iteratedDeriv 2 U x) 0=_ at e
    rw [iteratedDeriv_fun_mul (reg.of_le (by exact_mod_cast (show k≤4 by omega)))
      (r2.of_le (by exact_mod_cast h))] at e
    simpa only [iteratedDeriv_eq_iterate,Function.iterate_add_apply] using e
  have gJets (k : ℕ) (h : k≤4) :
      (∑ i∈range (k+1),(k.choose i:ℝ)*iteratedDeriv i G 0*iteratedDeriv (k-i) G 0)=
      (∑ i∈range (k+1),(k.choose i:ℝ)*iteratedDeriv i U 0*iteratedDeriv (k-i) U 0)+
        (if k=2 then 2 else 0) := by
    have id : (fun t => G t*G t)=(fun t => U t*U t+t^2) := by
      funext t; dsimp [G]; rw [← sq,sq_sqrt (by positivity),sq]
    have e := congrArg (fun f : ℝ → ℝ => iteratedDeriv k f 0) id
    have ru := reg.of_le (by exact_mod_cast h : (k:WithTop ℕ∞)≤4)
    have gr := rg.of_le (by exact_mod_cast h : (k:WithTop ℕ∞)≤4)
    change iteratedDeriv k (fun t => G t*G t) 0=iteratedDeriv k (fun t => U t*U t+t^2) 0 at e
    rw [iteratedDeriv_fun_mul gr gr,iteratedDeriv_fun_add (ru.mul ru) (by fun_prop),
      iteratedDeriv_fun_mul ru ru,iteratedDeriv_fun_pow_zero] at e
    simpa [eq_comm] using e
  have vjet k (h : k≤4) :
      iteratedDeriv k V 0=(iteratedDeriv k G 0+(-1:ℝ)^k*iteratedDeriv k G 0)/2 := by
    have gr := rg.of_le (by exact_mod_cast h : (k:WithTop ℕ∞)≤4)
    have gr' : ContDiffAt ℝ k G (-(0:ℝ)) := by simpa using gr
    have neg : ContDiffAt ℝ k (fun x : ℝ => G (-x)) 0 :=
      gr'.comp 0 (contDiffAt_id.neg : ContDiffAt ℝ k (fun x : ℝ => -x) 0)
    dsimp only [V]; simp_rw [div_eq_mul_inv]; rw [iteratedDeriv_mul_const_field,
      iteratedDeriv_fun_add gr neg,iteratedDeriv_comp_neg]; simp [smul_eq_mul]
  have o0 := odeJets 0 (by decide); have o1 := odeJets 1 (by decide)
  have o2 := odeJets 2 (by decide)
  have g1 := gJets 1 (by decide); have g2 := gJets 2 (by decide)
  have g3 := gJets 3 (by decide); have g4 := gJets 4 (by decide)
  norm_num [sum_range_succ,Nat.choose,iteratedDeriv_const,iteratedDeriv_zero,iteratedDeriv_one,g0,
    show U 0=u from rfl,show deriv U 0=a from rfl] at o0 o1 o2 g1 g2 g3 g4
  have U2 : iteratedDeriv 2 U 0= -1/u := by apply (eq_div_iff pu.ne').mpr; linarith only [o0]
  have U3 : iteratedDeriv 3 U 0=a/u^2 := by
    rw [U2] at o1; field_simp at o1 ⊢; nlinarith only [o1]
  have U4 : iteratedDeriv 4 U 0=(-1-2*a^2)/u^3 := by
    rw [U2,U3] at o2; field_simp at o2 ⊢; nlinarith only [o2]
  have G1 : deriv G 0=a := by
    apply mul_left_cancel₀ (a := u) pu.ne'; nlinarith only [g1]
  have G2 : iteratedDeriv 2 G 0=0 := by
    rw [G1,U2] at g2; field_simp at g2
    apply mul_left_cancel₀ (a := u) pu.ne'; nlinarith only [g2]
  have G3 : iteratedDeriv 3 G 0= -2*a/u^2 := by
    rw [G1,G2,U2,U3] at g3; field_simp at g3 ⊢; nlinarith only [g3,pu.ne']
  have G4 : iteratedDeriv 4 G 0=(2+10*a^2)/u^3 := by
    rw [G1,G2,G3,U2,U3,U4] at g4; field_simp at g4 ⊢; nlinarith only [g4,pu.ne']
  have z4 := vjet 4 (by decide); rw [G4] at z4
  refine ⟨by simp [V,g0,u],?_,?_,?_,?_,?_⟩
  · linarith only [vjet 1 (by decide)]
  · rw [vjet 2 (by decide),G2]; norm_num
  · linarith only [vjet 3 (by decide)]
  · dsimp only [u,a] at z4; linarith only [z4]
  · rw [z4]; norm_num; positivity

end MathlibExt.Complexity
