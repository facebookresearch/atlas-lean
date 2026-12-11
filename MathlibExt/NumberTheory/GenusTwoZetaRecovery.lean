/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Reconstructing a genus-two zeta numerator

Two power sums determine the first two coefficients of a quartic with constant coefficient
one, and reciprocity supplies the remaining coefficients. The example counts points on the
one-point completion of the odd-degree affine equation directly over fields of orders three
and nine. The geometric identification of the numerator is an input, not a new proof of Weil.

## References

* K. S. Kedlaya, *More about zeta functions for function fields*, p. 1,
  <https://kskedlaya.org/math204c-spr15/function-field2.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial

/-- **Two point counts determine a reciprocal genus-two zeta numerator.**
Suppose $P(T)=\prod_{j=1}^4(1-\alpha_j T)$ has the genus-two reciprocity coefficients for a
base field of order $q$, and $N_1,N_2$ satisfy the first two point-count power-sum identities.
Write $t=q+1-N_1$. Then the coefficient of $T$ is $-t$, that of $T^2$ is
$(t^2-q^2-1+N_2)/2$, and $2P(1)=N_1^2+N_2-2q$.

Source: K. S. Kedlaya, *More about zeta functions for function fields*, p. 1, coefficient
symmetry, point-count display and Theorem 1,
<https://kskedlaya.org/math204c-spr15/function-field2.pdf>.
The reconstruction is derived here from those formulas; the class number theorem is not reproved. -/
public theorem genus_two_recovery (q N₁ N₂ u v : ℂ) (α : Fin 4 → ℂ)
    (hP : 1 + C u * X + C v * X ^ 2 + C (q * u) * X ^ 3 + C (q ^ 2) * X ^ 4 =
      ∏ j, (1 - C (α j) * X))
    (h₁ : N₁ = q + 1 - ∑ j, α j) (h₂ : N₂ = q ^ 2 + 1 - ∑ j, (α j) ^ 2) :
    let t := q+1-N₁
    u = -t ∧ 2*v = t^2-q^2-1+N₂ ∧
      2*(1+C u*X+C v*X^2+C (q*u)*X^3+C (q^2)*X^4).eval 1 = N₁^2+N₂-2*q := by
  intro t
  let a := α 0; let b := α 1; let c := α 2; let d := α 3
  have fact : (∏ j, (1-C (α j)*X)) =
      1+C (-(a+b+c+d))*X + C (a*b+a*c+a*d+b*c+b*d+c*d)*X^2 +
      C (-(a*b*c+a*b*d+a*c*d+b*c*d))*X^3+C (a*b*c*d)*X^4 := by
    simp [Fin.prod_univ_succ,a,b,c,d]; ring
  rw [fact] at hP
  have H1 := congrArg (fun f : ℂ[X] ↦ f.coeff 1) hP
  have H2 := congrArg (fun f : ℂ[X] ↦ f.coeff 2) hP
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_one,coeff_X] at H1 H2
  norm_num at H1 H2
  simp only [Fin.sum_univ_succ] at h₁ h₂
  change N₁=q+1-(a+(b+(c+(d+0)))) at h₁
  change N₂=q^2+1-(a^2+(b^2+(c^2+(d^2+0)))) at h₂
  dsimp only [t]; refine ⟨by linear_combination H1 - h₁,?_,?_⟩
  · rw [h₁,h₂]; linear_combination 2*H2
  · simp only [eval_add,eval_one,eval_mul,eval_C,eval_X,mul_one,eval_pow,one_pow]
    rw [h₁,h₂]; linear_combination (2+2*q)*H1+2*H2

private abbrev K := QuadraticAlgebra (ZMod 3) (-1) 0
private instance : Fact (∀ r : ZMod 3, r^2 ≠ -1+0*r) := ⟨by decide +kernel⟩
private instance : Fintype K := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1:ZMod 3) 0).symm
private instance : DecidableEq K := fun x y ↦ decidable_of_iff (x.re=y.re ∧ x.im=y.im)
  ⟨fun H ↦ QuadraticAlgebra.ext H.1 H.2,fun h ↦ h ▸ ⟨rfl,rfl⟩⟩
private abbrev curve (F : Type*) [Field F] := Option {p : F × F // p.2^2 = p.1^5-p.1+1}

/-- **The two counts and forced zeta numerator for a quintic over the field of three elements.**
Adjoin one point at infinity to $y^2=x^5-x+1$. There are seven points over $\mathbb F_3$
and fifteen over its quadratic field extension obtained by adjoining a square root of $-1$.
Under the genus-two zeta identities these counts force the numerator
$1+3T+7T^2+9T^3+9T^4$, whose value at one is $29$.

Source: K. S. Kedlaya, *More about zeta functions for function fields*, p. 1,
<https://kskedlaya.org/math204c-spr15/function-field2.pdf>. The particular equation, counts,
polynomial and value at one are derived here; they are not examples stated in the notes. -/
public theorem genus_two_quintic_three_example :
    let pts := fun (F : Type) [Field F] ↦ Option {p : F × F // p.2^2=p.1^5-p.1+1}
    letI : Fact (∀ r : ZMod 3, r^2 ≠ -1+0*r) := ⟨by decide⟩
    let N₁ := Nat.card (pts (ZMod 3)); let N₂ := Nat.card (pts (QuadraticAlgebra (ZMod 3) (-1) 0))
    N₁=7 ∧ N₂=15 ∧ ∀ u v : ℂ, ∀ α : Fin 4 → ℂ,
      1+C u*X+C v*X^2+C (3*u)*X^3+C (3^2)*X^4 = ∏ j, (1-C (α j)*X) →
      (N₁:ℂ)=3+1-∑ j, α j → (N₂:ℂ)=3^2+1-∑ j, (α j)^2 →
      1+C u*X+C v*X^2+C (3*u)*X^3+C (3^2)*X^4 = 1+3*X+7*X^2+9*X^3+9*X^4 ∧
      (1+C u*X+C v*X^2+C (3*u)*X^3+C (3^2)*X^4).eval 1=29 := by
  intro pts N₁ N₂
  have A : N₁=7 := by
    change Nat.card (curve (ZMod 3))=_; rw [Nat.card_eq_fintype_card]; decide +kernel
  have B : N₂=15 := by change Nat.card (curve K)=_; rw [Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨A,B,?_⟩; intro u v α h h₁ h₂; have H := genus_two_recovery 3 N₁ N₂ u v α h h₁ h₂
  rw [A,B] at H; norm_num at H; obtain ⟨rfl,hv,-⟩ := H; have hv' : v=7 := by linear_combination hv/2
  subst v; constructor <;> norm_num [map_ofNat]

end MathlibExt.NumberTheory
