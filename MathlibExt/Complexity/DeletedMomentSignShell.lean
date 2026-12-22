/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Two labeled deletion-moment decks leave sign ambiguity only at one radius.**
Center a sample of $n\ge4$ real observations. Delete each label in turn, recenter the
remaining entries, and record their second and third power sums. Two centered samples
have identical readings exactly when each differing entry has reversed sign and lies
at squared distance $3(n-1)S_2/(n(n+1))$ from zero, where $S_2$ is the full squared
sum. Centering of both candidates is essential; the rule is not an unrestricted license
to flip individual exceptional entries.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 8.24, p. 214, expresses a conditional variance in a finite
product setting. Reconstruction of a centered sample from its labeled deletion scatters and
third moments is proved here. -/
theorem deleted_moment_sign_shell {I : Type*} [Fintype I] [DecidableEq I]
    (many : 4 ≤ Fintype.card I) (x y : I → ℝ) (cx : ∑ i, x i = 0) (cy : ∑ i, y i = 0) :
    let n : ℝ := Fintype.card I; let k := n-1
    let V := fun (z : I → ℝ) => ∑ i,(z i)^2
    let D := fun (z : I → ℝ) i (p : ℕ) => ∑ j∈univ.erase i,(z j+z i/k)^p
    (∀ i,D x i 2=D y i 2 ∧ D x i 3=D y i 3) ↔
      ∀ i,y i=x i ∨ (y i= -x i ∧ n*(n+1)*(x i)^2=3*k*V x) := by
  classical
  intro n k V D; let T := fun (z : I → ℝ) => ∑ i,(z i)^3
  have hn : 4≤n := by dsimp only [n]; exact_mod_cast many
  have pk : 0<k := by dsimp [k]; linarith only [hn]
  let C := n/k; let B := n*(n+1)/k^2
  have Ck : C*k=n := div_mul_cancel₀ _ pk.ne'
  have Bk : B*k^2=n*(n+1) := div_mul_cancel₀ _ (pow_ne_zero _ pk.ne')
  have pc : 0<C := div_pos (by linarith only [hn]) pk
  have form z (hz : ∑ i,z i=0) i : D z i 2=V z-C*(z i)^2 ∧
      D z i 3=T z+3*V z*(z i/k)-B*(z i)^3 := by
    let t := z i/k; have kt : k*t=z i := by dsimp only [t]; rw [mul_comm,div_mul_cancel₀ _ pk.ne']
    have full (p : ℕ) : D z i p+(z i+t)^p=∑ j,(z j+t)^p :=
      sum_erase_add _ _ (mem_univ i)
    have u := full 2; have v := full 3
    simp_rw [show ∀ j,(z j+t)^2=(z j)^2+2*t*z j+t^2 by intro j; ring] at u
    simp_rw [show ∀ j,(z j+t)^3=(z j)^3+3*t*(z j)^2+3*t^2*z j+t^3 by intro j; ring] at v
    simp only [sum_add_distrib,←mul_sum,hz,mul_zero,add_zero,sum_const,nsmul_eq_mul,
      card_univ] at u v
    change _=V z+n*t^2 at u; change _=T z+3*t*V z+n*t^3 at v
    have eq2 : C*(z i)^2=n*k*t^2 := by rw [←kt]; linear_combination (k*t^2)*Ck
    have eq3 : B*(z i)^3=n*(n+1)*k*t^3 := by rw [←kt]; linear_combination (k*t^3)*Bk
    change _=V z-C*(z i)^2 ∧ _=T z+3*V z*t-B*(z i)^3
    rw [eq2,eq3]; rw [←kt] at u v; dsimp only [k] at u v ⊢; constructor
    · linear_combination u
    · linear_combination v
  constructor
  · intro obs
    have eq2 i : V x-C*(x i)^2=V y-C*(y i)^2 :=
      (form x cx i).1.symm.trans ((obs i).1.trans (form y cy i).1)
    have eq3 i : T x+3*V x*(x i/k)-B*(x i)^3=T y+3*V y*(y i/k)-B*(y i)^3 :=
      (form x cx i).2.symm.trans ((obs i).2.trans (form y cy i).2)
    have sums := sum_congr (s₁ := univ) rfl (fun i _ => eq2 i)
    simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,←mul_sum] at sums
    have neq : n-C≠0 := by intro e; dsimp only [k] at Ck; nlinarith only [e,Ck,hn,sq_nonneg (n-4)]
    have same : V x=V y := by
      apply mul_left_cancel₀ neq; exact (by linear_combination sums : (n-C)*V x=(n-C)*V y)
    have sq i : (x i)^2=(y i)^2 := by
      have e := eq2 i; rw [same] at e; apply mul_left_cancel₀ pc.ne'; linarith only [e]
    have g := sum_congr (s₁ := univ) rfl (fun i _ => eq3 i)
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,←mul_sum,
      ←sum_div,cx,cy,zero_div,mul_zero,add_zero] at g
    have nb : n-B≠0 := by
      intro e; have l : B=n := by linarith only [e]
      rw [l] at Bk; dsimp only [k] at Bk
      nlinarith only [Bk,mul_pos (by positivity : 0<n^2) (show 0<n-3 by linarith only [hn])]
    have third : T x=T y := by
      apply mul_left_cancel₀ nb; exact (by linear_combination g : (n-B)*T x=(n-B)*T y)
    intro i; have e := eq3 i; rw [←third,←same] at e
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sq i).symm with m|m; · exact Or.inl m
    by_cases zero : x i=0; · left; rw [m,zero,neg_zero]
    right; refine ⟨m,?_⟩; rw [m] at e; field_simp [pk.ne'] at e
    apply mul_left_cancel₀ zero; linear_combination -(k*e)/2-(x i)^3*Bk
  · intro obs
    have sq i : (y i)^2=(x i)^2 := by rcases obs i with e|⟨e,_⟩ <;> rw [e]; ring
    have same : V y=V x := sum_congr rfl (fun i _ => sq i)
    have cube i : n*(n+1)*((y i)^3-(x i)^3)=3*k*V x*(y i-x i) := by
      rcases obs i with e|⟨e,v⟩
      · rw [e]; ring
      · rw [e]; linear_combination -(2*x i)*v
    have eq := sum_congr (s₁ := univ) rfl (fun i _ => cube i)
    simp only [←mul_sum,sum_sub_distrib,cx,cy,sub_self,mul_zero] at eq
    have third : T y=T x := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity))
    intro i; rw [(form x cx i).1,(form y cy i).1,(form x cx i).2,(form y cy i).2,same,third,sq]
    refine ⟨rfl,?_⟩; apply mul_right_cancel₀ (pow_ne_zero 2 pk.ne')
    have ax := div_mul_cancel₀ (x i) pk.ne'; have ay := div_mul_cancel₀ (y i) pk.ne'
    linear_combination cube i+((y i)^3-(x i)^3)*Bk+3*V x*k*(ax-ay)


end MathlibExt.Probability
