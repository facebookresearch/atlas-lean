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

/-! # Three polynomial digits in a quadratic base -/

namespace MetaMathlibExt
open Polynomial

/-- **The three digits of a quintic in polynomial base $X^2+1$.**
Over the reals, the low-to-high digits of $X^5+X^2-2$ are $X-3,1-2X,X$. Each successive
quotient and remainder is specified, and no other triple of degree-less-than-two digits
gives the same expansion.

Source: K. Conrad, [*The division algorithm in Z and F[T]*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/divthmZF%5BT%5D.pdf),
Theorem 5.2, p. 8, and Example 5.3, p. 9. -/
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
  intro u v w U V _; change (F=u+B*v+B^2*w) ↔ _
  constructor
  · intro E
    have E₁ := div_modByMonic_unique (f:=F) (v+B*w) u M ⟨by rw [E]; ring,D.symm ▸ U⟩
    have E₂ := div_modByMonic_unique (f:=Q) w v M ⟨E₁.1.symm.trans A.1,D.symm ▸ V⟩
    exact ⟨E₁.2.symm.trans A.2,E₂.2.symm.trans J.2,E₂.1.symm.trans J.1⟩
  · rintro ⟨rfl,rfl,rfl⟩; dsimp [B,F]; ring

end MetaMathlibExt
