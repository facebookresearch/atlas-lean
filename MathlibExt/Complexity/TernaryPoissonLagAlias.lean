/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Complex
open scoped BigOperators

/-- **Observation-lag aliases of the ternary clockwise–counterclockwise count harmonic.**
Subtract independent Poisson counts of rates $a,b$ and read their difference modulo
three. With $\omega=(-1+i\sqrt3)/2$, the observed harmonic is the product of the two
Poisson generating series at $\omega,\bar\omega$. At lag $t>0$ it identifies the sum
$a+b$ and the drift $a-b$ modulo $4\pi/(t\sqrt3)$. At two positive lags of irrational
ratio the rates are individually identifiable; no logarithm branch is selected.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.32, p. 240, asks for Fourier identities with complex-valued
scores on finite alphabets. The complete rate ambiguity of the ternary walk harmonic at a fixed
lag and its resolution at two lags is proved here. -/
theorem ternary_poisson_lag_alias (a b A B : ℝ) (t : ℝ) (pt : 0 < t) :
    let w : ℂ := (-1+(Real.sqrt 3 : ℂ)*I)/2
    let P := fun (r : ℝ) (z : ℂ) => exp (-r)*∑' n : ℕ,((r:ℂ)*z)^n/(n.factorial:ℂ)
    let F := fun (x y u : ℝ) => P (u*x) w*P (u*y) (star w)
    let drift := a-b-(A-B)
    (F a b t=F A B t ↔ a+b=A+B ∧ ∃ n : ℤ,t*Real.sqrt 3*drift=4*Real.pi*n) ∧
      ∀ u>0,Irrational (u/t) → ((F a b t=F A B t ∧ F a b u=F A B u) ↔ a=A ∧ b=B) := by
  intro w P F drift
  have pg r z : P r z=exp ((r:ℂ)*(z-1)) := by
    have e : (∑' n : ℕ,((r:ℂ)*z)^n/(n.factorial:ℂ))=exp ((r:ℂ)*z) := by
      rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div]
    dsimp only [P]; rw [e,←Complex.exp_add]; congr 1; ring
  let E := fun (x y u : ℝ) => (u*x:ℂ)*(w-1)+(u*y:ℂ)*(star w-1)
  have enc x y u : F x y u=exp (E x y u) := by dsimp only [F,E]; rw [pg,pg,←exp_add]; push_cast; rfl
  have realPart x y u : (E x y u).re= -(3/2)*u*(x+y) := by
    dsimp only [E,w]; norm_num [Complex.mul_re,Complex.sub_re,Complex.add_re]; ring
  have imagPart x y u : (E x y u).im=Real.sqrt 3/2*u*(x-y) := by
    dsimp only [E,w]; norm_num [Complex.mul_im,Complex.sub_im,Complex.add_im]; ring
  have one u (pu : 0<u) : F a b u=F A B u ↔ a+b=A+B ∧ ∃ n : ℤ,u*Real.sqrt 3*drift=4*Real.pi*n := by
    rw [enc,enc,exp_eq_exp_iff_exists_int]; constructor
    · rintro ⟨n,h⟩; have r := congrArg Complex.re h; have i := congrArg Complex.im h
      simp [realPart,imagPart,Complex.mul_re,Complex.mul_im] at r i
      refine ⟨r.resolve_right pu.ne',n,?_⟩
      dsimp only [drift]; linarith only [i]
    · rintro ⟨total,n,v⟩; refine ⟨n,Complex.ext ?_ ?_⟩
      · simp [realPart,Complex.mul_re,Complex.mul_im,total]
      · simp [imagPart,Complex.mul_re,Complex.mul_im]; dsimp only [drift] at v; linarith only [v]
  refine ⟨one t pt,fun u pu irrational => ⟨?_,?_⟩⟩
  · rintro ⟨e,f⟩; obtain ⟨sum,n,nt⟩ := (one _ pt).mp e; obtain ⟨_,m,mu⟩ := (one _ pu).mp f
    by_cases h : n=0
    · rw [h,Int.cast_zero,mul_zero] at nt
      have z := (mul_eq_zero.mp nt).resolve_left (mul_pos pt (Real.sqrt_pos.mpr (by norm_num))).ne'
      dsimp only [drift] at z; constructor <;> linarith only [sum,z]
    · exfalso; apply (irrational_iff_ne_rational _).mp irrational m n h
      apply (div_eq_div_iff pt.ne' (by exact_mod_cast h)).mpr
      apply mul_left_cancel₀ (show (4*Real.pi:ℝ)≠0 by positivity)
      linear_combination t*mu-u*nt
  · rintro ⟨rfl,rfl⟩; simp

end MathlibExt.Probability
