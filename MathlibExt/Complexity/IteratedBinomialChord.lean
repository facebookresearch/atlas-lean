/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Filter
open scoped BigOperators unitInterval Topology

/-- **Repeated binomial averaging contracts chord error by an exact product.**
At step $s$ average a score at the possible head fractions of $N_s>0$ independent bits
with common bias $x$. Write $H(x)=x(1-x)$. For initial scores whose difference from their
endpoint chord is bounded in absolute value by $H$, the largest possible absolute error
after $t$ steps at $x$ equals $H(x)\prod_{s<t}(1-1/N_s)$. One quadratic score attains the
bound at every point and time. All scores in this class converge pointwise to their chords
exactly when the product tends to zero, including schedules with a one-bit batch.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, uses count layers of bit strings. The exact
contraction for successive binomial averaging steps is proved here. -/
theorem iterated_binomial_chord (N : ℕ → ℕ) (pos : ∀ i, 0 < N i) :
    let H := fun x : I => (x:ℝ)*(1-x)
    let chord := fun (f : I → ℝ) (x : I) => (1-(x:ℝ))*f 0+(x:ℝ)*f 1
    let ok := fun f => ∀ x,|f x-chord f x|≤H x
    let B := fun n (f : I → ℝ) (x : I) => ∑ j : Fin (n+1),bernstein n j x*f (bernstein.z j)
    let run := fun f => Nat.rec (motive := fun _ => I → ℝ) f (fun i g => B (N i) g)
    let M := fun t => ∏ i∈range t,(1-1/(N i:ℝ))
    (∀ t x,IsGreatest {e | ∃ f,ok f ∧ |run f t x-chord f x|=e} (M t*H x)) ∧
      (Tendsto M atTop (𝓝 0) ↔ ∀ f,ok f → ∀ x,
        Tendsto (fun t => run f t x) atTop (𝓝 (chord f x))) := by
  intro H chord ok B run M
  have hpos (x : I) : 0≤H x := mul_nonneg x.2.1 (sub_nonneg.mpr x.2.2)
  have shrink i : 0≤1-1/(N i:ℝ) := sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (pos i))).mpr
    (by exact_mod_cast (pos i)))
  have nn t : 0≤M t := prod_nonneg fun i _ => shrink i
  have scaled n c (f : I → ℝ) x : B n (fun z => c*f z) x=c*B n f x := by
    dsimp only [B]; simp_rw [mul_left_comm _ c,←mul_sum]
  have mean (n : ℕ) (hn : n≠0) (x : I) : B n (fun z => (z:ℝ)) x=x := by
    have e := congrArg (Polynomial.aeval (x:ℝ)) (bernsteinPolynomial.sum_smul ℝ n)
    simp only [map_sum,nsmul_eq_mul,sum_range] at e
    dsimp only [B,bernstein.z]; simp_rw [←mul_div_assoc,←sum_div]
    apply (div_eq_iff (Nat.cast_ne_zero.mpr hn)).mpr
    simpa [bernstein,Polynomial.toContinuousMapOn,Polynomial.toContinuousMap,mul_comm] using e
  have affine n (hn : n≠0) (a b : ℝ) (x : I) : B n (fun z => a+b*(z:ℝ)) x=a+b*(x:ℝ) := by
    have e := mean n hn x; dsimp only [B] at e ⊢
    simp_rw [mul_add,sum_add_distrib,←sum_mul,bernstein.probability,one_mul,mul_left_comm _ b,
      ←mul_sum,e]
  have fix n (hn : n≠0) f x : B n (chord f) x=chord f x := by
    have shape : chord f=fun z : I => f 0+(f 1-f 0)*(z:ℝ) := by funext z; dsimp only [chord]; ring
    rw [shape,affine n hn]
  have eigen n (hn : n≠0) (x : I) : B n H x=(1-1/(n:ℝ))*H x := by
    let X := fun (j : Fin (n+1)) => (bernstein.z j:ℝ); let W := fun j : Fin (n+1) => bernstein n j x
    have v := bernstein.variance hn x; change (∑ j,((x:ℝ)-X j)^2*W j)=H x/n at v
    have first := mean n hn x; change (∑ j,W j*X j)=(x:ℝ) at first
    have e j : W j*H (bernstein.z j)=(1-2*(x:ℝ))*(W j*X j)+(x:ℝ)^2*W j-((x:ℝ)-X j)^2*W j := by
      dsimp only [H,X]; ring
    change (∑ j,W j*H (bernstein.z j))=_
    simp_rw [e,sum_sub_distrib,sum_add_distrib,←mul_sum,first,v]
    rw [show (∑ j,W j)=1 from bernstein.probability ..]; dsimp only [H]; ring
  have eqH t x : run H t x=M t*H x := by
    induction t generalizing x with
    | zero => simp [run,M]
    | succ t ih =>
      change B (N t) (run H t) x=_; rw [funext ih,scaled,eigen _ (pos t).ne']
      dsimp only [M]; rw [prod_range_succ]; ring
  have bound f (hf : ok f) t x : |run f t x-chord f x|≤M t*H x := by
    induction t generalizing x with
    | zero => simpa [run,M] using hf x
    | succ t ih =>
      change |B (N t) (run f t) x-chord f x|≤_
      rw [←fix (N t) (pos t).ne' f x]; dsimp only [B]; rw [←sum_sub_distrib]; simp_rw [←mul_sub]
      apply (abs_sum_le_sum_abs ..).trans
      calc _ ≤ B (N t) (fun z => M t*H z) x := sum_le_sum fun j _ => by
             rw [abs_mul,abs_of_nonneg bernstein_nonneg]
             exact mul_le_mul_of_nonneg_left (ih _) bernstein_nonneg
           _ = _ := by rw [scaled,eigen _ (pos t).ne']; dsimp only [M]; rw [prod_range_succ]; ring
  have ch x : chord H x=0 := by simp [chord,H]
  have good : ok H := fun x => by rw [ch,sub_zero,abs_of_nonneg (hpos x)]
  refine ⟨fun t x => ⟨⟨H,good,by rw [ch,sub_zero,eqH,abs_of_nonneg (mul_nonneg (nn t) (hpos x))]⟩,
    fun _ ⟨f,h,e⟩ => e ▸ bound f h t x⟩,⟨?_,?_⟩⟩
  · intro lim f hf x; apply tendsto_iff_norm_sub_tendsto_zero.mpr; simp only [Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) (fun t => bound f hf t x)
      (by simpa using lim.mul_const (H x))
  · intro all; let x : I := ⟨1/2,by constructor <;> norm_num⟩
    have lim := all H good x; simp_rw [eqH,ch] at lim
    have p : H x≠0 := by norm_num [H,x]
    simpa [p] using lim.div_const (H x)

end MathlibExt.Probability
