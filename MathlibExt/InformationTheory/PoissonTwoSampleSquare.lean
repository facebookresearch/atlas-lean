/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

namespace InformationTheory
open Real Finset

private noncomputable def atom (r : ℝ) (n : ℕ) := exp (-r)*r^n/(n.factorial:ℝ)
private def falling : ℕ → ℕ → ℝ
  | 0, _ => 1
  | k+1, n => (n:ℝ)*falling k (n-1)

private lemma factSum (r : ℝ) (k : ℕ) : HasSum (fun n => atom r n*falling k n) (r^k) := by
  induction k with
  | zero =>
    have h := (NormedSpace.expSeries_div_hasSum_exp r).mul_left (exp (-r))
    simpa [atom,falling,mul_div_assoc,←Real.exp_eq_exp_ℝ,←exp_add] using h
  | succ k ih =>
    rw [←hasSum_nat_add_iff' 1]
    simp only [sum_range_one,falling,Nat.cast_zero,zero_mul,mul_zero,sub_zero]
    convert ih.mul_left r using 1
    · funext n
      simp only [atom,Nat.add_sub_cancel,Nat.factorial_succ,Nat.cast_mul,pow_succ,Nat.cast_add_one]
      field_simp
    · rw [pow_succ,mul_comm]

private lemma poly (r A B C D E : ℝ) :
    (∑' n : ℕ,atom r n*(A*n^4+B*n^3+C*n^2+D*n+E)) =
      A*(r^4+6*r^3+7*r^2+r)+B*(r^3+3*r^2+r)+C*(r^2+r)+D*r+E := by
  have h := (((((factSum r 4).mul_left A).add ((factSum r 3).mul_left (6*A+B))).add
    ((factSum r 2).mul_left (7*A+3*B+C))).add ((factSum r 1).mul_left (A+B+C+D))).add
    ((factSum r 0).mul_left E)
  convert h.tsum_eq using 1
  · congr 1; funext n; cases n with
    | zero => norm_num [falling]; ring
    | succ n => cases n with
      | zero => norm_num [falling]; ring
      | succ n => cases n with
        | zero => norm_num [falling]; ring
        | succ n => cases n with
          | zero => norm_num [falling]; ring
          | succ n => simp [falling]; ring
  · ring

/-- **Exact squared error of an unbiased two-sample Poisson distance statistic.**
Independent counts $X,Y$ have intensities $a,b$. Subtracting $X+Y$ from $(X-Y)^2$
gives an unbiased estimate of $(a-b)^2$. Its mean squared error is
$2(a+b)^2+4(a+b)(a-b)^2$. In particular the statistic is not noiseless at a common
positive intensity. Both expectations below use the full count masses on the nonnegative
integers, including the point masses at zero when an intensity vanishes.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, p. 3 (Poisson count law) and §28.1 (estimation under loss).
Proved here: the unbiased two-sample statistic and its quadratic risk.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem poisson_two_sample_square (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let P := fun (r : ℝ) (n : ℕ) => exp (-r)*r^n/n.factorial
    let E := fun (f : ℕ → ℕ → ℝ) => ∑' x : ℕ,P a x*(∑' y : ℕ,P b y*f x y)
    let F := fun x y : ℕ => ((x:ℝ)-y)^2-x-y
    let t := (a-b)^2
    E F=t ∧ E (fun x y => (F x y-t)^2)=2*(a+b)^2+4*(a+b)*t ∧
      (E (fun x y => (F x y-t)^2)=0 ↔ a=0 ∧ b=0) := by
  intro P E F t
  let M₂ := b^2+b; let M₃ := b^3+3*b^2+b; let M₄ := b^4+6*b^3+7*b^2+b
  have inner x : (∑' y : ℕ,P b y*F x y) = (x:ℝ)^2+(-2*b-1)*x+b^2 := by
    convert poly b 0 0 1 (-2*(x:ℝ)-1) ((x:ℝ)^2-x) using 1
    · congr 1; funext y; dsimp [P,F,atom]; ring
    · ring
  have riskInner x : (∑' y : ℕ,P b y*(F x y-t)^2) = (x:ℝ)^4+(-2-4*b)*x^3+
      (1-2*t+2*b+6*M₂)*x^2+(2*t+(4*t+2)*b+2*M₂-4*M₃)*x+
      (t^2+2*t*b+(1-2*t)*M₂-2*M₃+M₄) := by
    let B := -2*(x:ℝ)-1; let C := (x:ℝ)^2-x-t
    convert poly b 1 (2*B) (B^2+2*C) (2*B*C) (C^2) using 1
    · congr 1; funext y; dsimp [P,F,atom,B,C]; ring
    · dsimp only [B,C,M₂,M₃,M₄]; ring
  have avg : E F=t := by
    dsimp only [E]; simp_rw [inner]; convert poly a 0 0 1 (-2*b-1) (b^2) using 1
    · congr 1; funext x; dsimp [P,atom]; ring
    · dsimp [t]; ring
  have risk : E (fun x y => (F x y-t)^2)=2*(a+b)^2+4*(a+b)*t := by
    dsimp only [E]; simp_rw [riskInner]
    convert poly a 1 (-2-4*b) (1-2*t+2*b+6*M₂) (2*t+(4*t+2)*b+2*M₂-4*M₃)
      (t^2+2*t*b+(1-2*t)*M₂-2*M₃+M₄) using 1
    · congr 1; funext x; dsimp [P,atom]; ring
    · dsimp [t,M₂,M₃,M₄]; ring
  refine ⟨avg,risk,?_⟩; rw [risk]; constructor
  · intro z; have nn := mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b)); dsimp only [t] at z
    constructor <;> nlinarith only [ha,hb,z,nn,sq_nonneg (a+b)]
  · rintro ⟨rfl,rfl⟩; ring

end InformationTheory
