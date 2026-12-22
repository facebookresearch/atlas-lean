/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real Set
open scoped BigOperators

/-- **The fourth-moment deficit bounds all Lipschitz errors of a skew-matched two-site law.**
Center a finite law of strictly positive variance. Its first three moments select two
real sites of opposite sign and the unique centered probabilities on them. Even for
unbounded observables of Lipschitz constant one, the quadrature error is bounded by
twice the square root of the fourth-moment deficit divided by the site separation.
Only the positive-deficit case is needed; the bound is quantitative away from equality.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.14, p. 37, asks about means and variances of cube scores. The
quantitative two-site approximation from a fourth-moment deficit is proved here. -/
theorem skew_quadrature_stability {I : Type*} [Fintype I] (p x : I → ℝ)
    (pp : ∀ i, 0 ≤ p i) (unit : ∑ i, p i = 1) (center : ∑ i, p i * x i = 0) :
    let E := fun f : ℝ → ℝ => ∑ i,p i*f (x i)
    let v := E (·^2); let s := E (·^3)/v; let d := sqrt (s^2+4*v)
    let l := (s-d)/2; let h := (s+d)/2; let D := E (·^4)-v^2-s^2*v
    0<v → 0<D →
      ∀ f : ℝ → ℝ,(∀ a b,|f a-f b|≤|a-b|) → |E f-(h*f l-l*f h)/d|≤2*sqrt D/d := by
  intro E v s d l h D pv defect; have sd : d^2=s^2+4*v := sq_sqrt (by positivity)
  have pd : 0<d := sqrt_pos.mpr (by positivity)
  have gap : h-l=d := by dsimp only [h,l]; ring
  let P := fun z : ℝ => (z-l)*(z-h)
  have poly z : P z=z^2-s*z-v := by dsimp only [P,l,h]; linear_combination -sd/4
  have raw : ∑ i,p i*(P (x i))^2=D := by
    have id i : p i*(P (x i))^2=p i*(x i)^4-2*s*(p i*(x i)^3)
          +(s^2-2*v)*(p i*(x i)^2)+2*s*v*(p i*x i)+v^2*p i := by rw [poly]; ring
    simp_rw [id]
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,
      ←mul_sum,←mul_sum,center,unit]
    change E (·^4)-2*s*E (·^3)
          +(s^2-2*v)*v+2*s*v*0+v^2*1=D
    have sv : s*v=E (·^3) := div_mul_cancel₀ _ pv.ne'; dsimp only [D]; rw [←sv]; ring
  intro f lip; let A := fun z => ((h-z)*f l+(z-l)*f h)/d
  have point z : d*|f z-A z|≤2*|P z| := by
    have eq : d*(f z-A z)=(h-z)*(f z-f l)+(z-l)*(f z-f h) := by
      dsimp only [A]; field_simp; linear_combination f z*gap.symm
    rw [←abs_of_pos pd,←abs_mul,eq]; dsimp only [P]
    calc _ ≤ |(h-z)*(f z-f l)|+|(z-l)*(f z-f h)| := abs_add_le ..
         _ ≤ |h-z| *|z-l|+|z-l| *|z-h| := by
           rw [abs_mul,abs_mul]
           exact add_le_add (mul_le_mul_of_nonneg_left (lip z l) (abs_nonneg _))
             (mul_le_mul_of_nonneg_left (lip z h) (abs_nonneg _))
         _ = _ := by rw [abs_mul,abs_sub_comm h z]; ring
  let B := ∑ i,p i*|P (x i)|
  have Bpos : 0≤B := sum_nonneg fun i _ => mul_nonneg (pp i) (abs_nonneg _)
  have var := sum_nonneg (s := univ) fun i _ => mul_nonneg (pp i) (sq_nonneg (|P (x i)|-B))
  have id i : p i*(|P (x i)|-B)^2=p i*(P (x i))^2-2*B*(p i*|P (x i)|)+B^2*p i := by
    nlinarith only [congrArg (fun z : ℝ => p i*z) (sq_abs (P (x i)))]
  simp_rw [id] at var; rw [sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,raw,unit] at var
  have le : B≤sqrt D := (le_sqrt Bpos defect.le).mpr (by
    change 0≤D-2*B*B+B^2*1 at var; linarith only [var])
  have avg : E A=(h*f l-l*f h)/d := by
    have id i : p i*A (x i)=(p i*(h*f l-l*f h)+(f h-f l)*(p i*x i))/d := by dsimp only [A]; ring
    dsimp only [E]
    simp_rw [id]
    rw [←sum_div,sum_add_distrib,←sum_mul,←mul_sum,center,unit]
    ring
  rw [←avg,le_div_iff₀ pd,mul_comm]; have eq : E f-E A=∑ i,p i*(f (x i)-A (x i)) := by
    dsimp only [E]; simp_rw [mul_sub]; rw [sum_sub_distrib]
  rw [eq]; have upto := Finset.abs_sum_le_sum_abs (fun i => p i*(f (x i)-A (x i))) univ
  have bound := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (point (x i)) (pp i)
  simp_rw [mul_left_comm (p _) d,mul_left_comm (p _) 2] at bound
  rw [←mul_sum,←mul_sum] at bound; simp_rw [abs_mul,abs_of_nonneg (pp _)] at upto
  nlinarith only [mul_le_mul_of_nonneg_left upto pd.le,bound,le]

end MathlibExt.Probability
