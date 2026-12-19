/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ComputeDegree
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! # Three polynomial digits in a quadratic base -/

namespace MetaMathlibExt
open Polynomial

/-- **The three digits of a quintic in polynomial base $X^2+1$.**
Over the reals, let $B=X^2+1$. Dividing $X^5+X^2-2$ by $B$ gives quotient $X^3-X+1$ and
remainder $X-3$; dividing $X^3-X+1$ by $B$ gives quotient $X$ and remainder $1-2X$; dividing
$X$ by $B$ gives quotient $0$ and remainder $X$. Moreover, for polynomials $u,v,w$ each of
degree less than two (the zero polynomial included),
$X^5+X^2-2=u+Bv+B^2w$ if and only if $u=X-3$, $v=1-2X$ and $w=X$.

Source: K. Conrad, [*The division algorithm in Z and F[T]*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/divthmZF%5BT%5D.pdf),
Example 5.3, p. 9, for the three divisions. Uniqueness of the digits of degree less than two
is proved here from the uniqueness of quotient and remainder in division by a monic
polynomial. -/
public theorem quadratic_polynomial_radix_three_digits :
    let B := (X : ℝ[X]) ^ 2 + 1; let F := (X : ℝ[X]) ^ 5 + X ^ 2 - 2
    let Q := (X : ℝ[X]) ^ 3 - X + 1
    F /ₘ B = Q ∧ F %ₘ B = X - 3 ∧ Q /ₘ B = X ∧ Q %ₘ B = 1 - 2 * X ∧
    X /ₘ B = 0 ∧ X %ₘ B = X ∧
    ∀ u v w : ℝ[X], u.degree < 2 → v.degree < 2 → w.degree < 2 →
      (F = u + B * v + B ^ 2 * w ↔ u = X - 3 ∧ v = 1 - 2 * X ∧ w = X) := by
  let B := (X:ℝ[X])^2+1; let F := (X:ℝ[X])^5+X^2-2; let Q := (X:ℝ[X])^3-X+1
  have M : B.Monic := monic_X_pow_add_C 1 (by decide : (2:ℕ)≠0)
  have D : B.degree=2 := degree_X_pow_add_C (by decide : 0<2) 1
  have h (p : ℝ[X]) (P : p.natDegree≤1) : p.degree<B.degree := by
    rw [D]; apply degree_le_natDegree.trans_lt; exact_mod_cast (show p.natDegree<2 by omega)
  have A := div_modByMonic_unique Q (X-3) M ⟨(by dsimp [F,B,Q]; ring : X-3+B*Q=F),
    h _ (by compute_degree)⟩
  have J := div_modByMonic_unique X (1-2*X) M ⟨(by dsimp [B,Q]; ring : 1-2*X+B*X=Q),
    h _ (by compute_degree)⟩
  have K := div_modByMonic_unique 0 X M ⟨(by ring : X+B*0=X),h _ (by compute_degree)⟩
  refine ⟨A.1,A.2,J.1,J.2,K.1,K.2,?_⟩
  intro u v w U V W; change (F=u+B*v+B^2*w) ↔ _
  constructor
  · intro E
    have hr₁ : ∀ i, ((![u, v, w] : Fin 3 → ℝ[X]) i).degree < B.degree := by
      rw [D]; intro i; fin_cases i <;> assumption
    have hr₂ : ∀ i, (![(X : ℝ[X]) - 3, 1 - 2 * X, X] i).degree < B.degree := by
      intro i; fin_cases i <;> dsimp <;> exact h _ (by compute_degree)
    have hf : 0 * B ^ 3 + ∑ i, (![u, v, w] : Fin 3 → ℝ[X]) i * B ^ i.1 =
        0 * B ^ 3 + ∑ i, ![(X : ℝ[X]) - 3, 1 - 2 * X, X] i * B ^ i.1 := by
      simp only [Fin.sum_univ_three]; dsimp
      have E₀ : X - 3 + B * (1 - 2 * X) + B ^ 2 * X = F := by dsimp [B, F]; ring
      linear_combination E₀ - E
    have R := (quo_mul_pow_add_sum_rem_mul_pow_unique M hr₁ hr₂ hf).2
    exact ⟨congrFun R 0, congrFun R 1, congrFun R 2⟩
  · rintro ⟨rfl,rfl,rfl⟩; dsimp [B,F]; ring

end MetaMathlibExt
