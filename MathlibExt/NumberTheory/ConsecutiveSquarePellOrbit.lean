/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Equal sums of two and three consecutive squares

The linear change of variables reduces the equality to a norm-three Pell equation.
Multiplication by the fundamental norm-one unit moves forward; multiplication by its
inverse takes every positive solution other than the initial one strictly downward.

## References

* K. Conrad, *Pell's equation, I*, Theorem 6.5 and Example 6.6, p. 9,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf>.
-/

namespace MathlibExt.NumberTheory

/-- **The norm-three Pell orbit.**
For a natural number $n$, write $(x_n,y_n)$ for the pair starting at $(3,1)$ when $n=0$
and updated by $(x,y)\mapsto(5x+12y,2x+5y)$ at each step.

Source: K. Conrad, *Pell's equation, I*, Example 6.6, p. 9,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf>. The recurrence iterates
the multiplication by $5+2\sqrt6$ used in the example. -/
@[expose] public def normThreeOrbit : ℕ → ℤ × ℤ
  | 0 => (3,1)
  | n+1 => let (x,y) := normThreeOrbit n; (5*x+12*y,2*x+5*y)

private lemma invariant (n : ℕ) :
    let (x,y) := normThreeOrbit n; 0 < x ∧ 0 < y ∧ x ^ 2 - 6 * y ^ 2 = 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain he : ∃ x y, normThreeOrbit n = (x,y) := ⟨_,_,rfl⟩
    obtain ⟨x,y,h⟩ := he; rw [h] at ih; rcases ih with ⟨hx,hy,he⟩
    simp only [normThreeOrbit,h]; refine ⟨by omega,by omega,?_⟩; linear_combination he

private lemma exhaustive (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 - 6 * y ^ 2 = 3) :
    ∃ n, normThreeOrbit n = (x,y) := by
  suffices H : ∀ k : ℕ, ∀ (x y : ℤ), y.toNat = k → 0 < x → 0 < y → x ^ 2 - 6 * y ^ 2 = 3 →
      ∃ n, normThreeOrbit n = (x,y) by exact H _ x y rfl hx hy h
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x y hk hx hy he
    by_cases hsmall : y ≤ 3
    · have hbound : x ≤ 8 := by
        by_contra! hc; nlinarith [sq_nonneg (x-9),
          mul_nonneg (by omega : 0 ≤ 3-y) (by omega : 0 ≤ 3+y)]
      interval_cases y <;> interval_cases x <;> first | exact ⟨0,rfl⟩ | norm_num at he
    let X := 5*x-12*y; let Y := 5*y-2*x
    have hX : 0 < X := by
      dsimp [X]; by_contra! hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 12*y+5*x by omega),sq_nonneg y]
    have hY : 0 < Y := by
      dsimp [Y]; by_contra! hh
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 2*x+5*y by omega),
        mul_nonneg (show 0 ≤ y-4 by omega) (show 0 ≤ y+4 by omega)]
    have hlt : Y < y := by
      dsimp [Y]; by_contra! hh
      have hb : x ≤ 2*y := by omega
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*y+x by omega),sq_nonneg y]
    obtain ⟨n,hn⟩ := ih Y.toNat (by omega) X Y rfl hX hY (by dsimp [X,Y]; linear_combination he)
    exact ⟨n+1, by simp only [normThreeOrbit,hn]; dsimp [X,Y]; congr 1 <;> omega⟩

/-- **Classification of equal consecutive-square sums.**
For positive integers $a,b$, the sum of the squares of $a,a+1$ equals that of $b,b+1,b+2$
if and only if $(2a+1,b+1)$ is a positive-index term of the norm-three Pell orbit, starting
at $(3,1)$ and updated by $(x,y)\mapsto(5x+12y,2x+5y)$.

Source: K. Conrad, *Pell's equation, I*, Theorem 6.5 and Example 6.6, p. 9,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/pelleqn1.pdf>. K. Conrad, *Pell's
Equation, II*, §4, Example 4.1, p. 8 (not read; unverified), describes all integer solutions
of $x^2-6y^2=3$ as $\pm(3+\sqrt6)(5+2\sqrt6)^k$ with $k\in\mathbb Z$. That the positive
solutions are exactly the terms of the orbit of $(3,1)$ is derived here. -/
public theorem consecutive_squares_iff_pell_orbit {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    a^2+(a+1)^2 = b^2+(b+1)^2+(b+2)^2 ↔ ∃ n : ℕ, normThreeOrbit (n+1) = (2*a+1,b+1) := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exhaustive (2*a+1) (b+1) (by omega) (by omega) (by linear_combination 2*h)
    cases n with
    | zero => change (3,1) = _ at hn; have := congrArg Prod.snd hn; simp at this; omega
    | succ n => exact ⟨n,hn⟩
  · rintro ⟨n,hn⟩; have h := invariant (n+1); rw [hn] at h
    obtain ⟨_,_,he⟩ := h; nlinarith [he]

end MathlibExt.NumberTheory
