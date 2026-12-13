/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **A reciprocal pair of square-root interpolants detects commutation with coarsening.**
For each of finitely many output bins let $p_i,q_i$ be its two positive endpoint masses and $c_i$
its sum of fine-label square-root affinities. Its maximal possible affinity is
$u_i=\sqrt{p_iq_i}$. Root interpolation with odds $t$ followed by aggregation gives
masses proportional to $p_i+2tc_i+t^2q_i$; reversing the steps replaces $c_i$ by
$u_i$. Agreement at $t$ and $1/t$ for one positive $t\ne1$ certifies agreement at every
positive odds. Either every bin preserves affinity, or both coarse laws coincide and
the fine affinities are a common multiple of their bin masses.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), pp. 37–38, asks about the squared norm of a cube
density and its collision probability. The compatibility criterion for normalized square-root
interpolation and coarsening is proved here. -/
theorem coarsened_root_interpolation {I : Type*} [Fintype I] (p q c : I → ℝ)
    (pp : ∀ i, 0 < p i) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (pc : ∀ i, 0 ≤ c i) (bound : ∀ i, c i ≤ Real.sqrt (p i * q i)) (t : ℝ)
    (pt : 0 < t) (neq : t ≠ 1) :
    let u := fun i => Real.sqrt (p i*q i)
    let X := fun w (t : ℝ) i => p i+2*t*w i+t^2*q i
    let Z := fun w t => 1+2*t*(∑ i,w i)+t^2
    let same := fun t => ∀ i,X c t i/Z c t=X u t i/Z u t
    (∀ z,(∑ i,X c z i)=Z c z) ∧ (same t ∧ same (1/t) ↔ (∀ i,c i=u i) ∨ p=q ∧ ∃ k,∀ i,c i=k*p i) ∧
      ((∀ z>0,same z) ↔ same t ∧ same (1/t)) := by
  classical
  intro u X Z same
  have nn i : 0≤u i := Real.sqrt_nonneg _
  let d := (∑ i,u i)-(∑ i,c i)
  have dn : 0≤d := sub_nonneg.mpr (sum_le_sum (fun i _ => bound i))
  have pos w (hw : ∀ i,0≤w i) z (hz : 0<z) : 0<Z w z := by
    have s := sum_nonneg (s := univ) (fun i _ => hw i); dsimp only [Z]; positivity
  have loss z (hz : 0<z) (h : same z) i : (u i-c i)*Z u z=d*X u z i := by
    have e := (div_eq_div_iff (pos c pc z hz).ne' (pos u nn z hz).ne').mp (h i)
    apply mul_left_cancel₀ (mul_pos two_pos hz).ne'; dsimp only [Z,X,d] at e ⊢
    linear_combination -e
  have classify (h : same t ∧ same (1/t)) : (∀ i,c i=u i) ∨ p=q ∧ ∃ k,∀ i,c i=k*p i := by
    by_cases zero : d=0
    · left; have eq : (∑ i,c i)=∑ i,u i := by dsimp only [d] at zero; linarith only [zero]
      exact fun i => (sum_eq_sum_iff_of_le (fun j _ => bound j)).mp eq i (mem_univ _)
    · right; have h2 : t^2≠1 := by intro eq; apply neq; nlinarith only [eq,pt]
      have eq i : p i=q i := by
        have a := loss t pt h.1 i; have b := loss (1/t) (one_div_pos.mpr pt) h.2 i
        dsimp only [X,Z] at a b; field_simp [pt.ne'] at b
        have v : d*(1-t^2)*(p i-q i)=0 := by linear_combination b-a
        exact sub_eq_zero.mp ((mul_eq_zero.mp v).resolve_left
          (mul_ne_zero zero (sub_ne_zero.mpr h2.symm)))
      refine ⟨funext eq,1-d,fun i => ?_⟩
      have up i : u i=p i := by dsimp only [u]; rw [←eq i,←pow_two,Real.sqrt_sq (pp i).le]
      have su : (∑ i,u i)=1 := by simp_rw [up,sp]
      have v := loss t pt h.1 i; dsimp only [X,Z] at v; rw [up i,←eq i,su] at v
      apply mul_right_cancel₀ (pos u nn t pt).ne'
      dsimp only [Z]; rw [su]; linear_combination -v
  have every (h : (∀ i,c i=u i) ∨ p=q ∧ ∃ k,∀ i,c i=k*p i) z (hz : 0<z) : same z := by
    rcases h with eq|⟨eq,k,prop⟩
    · intro i; rw [funext eq]
    · have up i : u i=p i := by dsimp only [u]; rw [←eq,←pow_two,Real.sqrt_sq (pp i).le]
      have xs (w : I → ℝ) k (wk : ∀ i,w i=k*p i) i : X w z i=p i*Z w z := by
        dsimp only [X,Z]; simp_rw [wk,←mul_sum,sp,←eq]; ring
      intro i; rw [xs c k prop,xs u 1 (fun i => by rw [up,one_mul])]
      field_simp [(pos c pc z hz).ne',(pos u nn z hz).ne']
  refine ⟨fun z => ?_,⟨classify,fun h => ⟨every h t pt,every h _ (one_div_pos.mpr pt)⟩⟩,
    ⟨fun h => ⟨h t pt,h _ (one_div_pos.mpr pt)⟩,fun h => every (classify h)⟩⟩
  dsimp only [X,Z]; simp only [sum_add_distrib,←mul_sum,sp,sq,mul_one]

end MathlibExt.Probability
