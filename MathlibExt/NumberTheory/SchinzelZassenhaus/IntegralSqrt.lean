/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import MathlibExt.NumberTheory.SchinzelZassenhaus.Defs

@[expose] public section

/-!
# Integer square roots of power series (Dimitrov, Proposition 2.2)

If `Q = U² + 4V` with `U(0) = 1` and `V(0) = 0`, then `Q` has a square root in
`1 + Xℤ⟦X⟧`: with `W = V/U²` one solves `h + h² = W` coefficientwise and takes
`U (1 + 2h)`. If such a square root is a rational function over `ℚ`, it is a polynomial.

Reference: V. Dimitrov, *A proof of the Schinzel–Zassenhaus conjecture on polynomials*,
arXiv:1912.12545, Proposition 2.2.
-/

namespace MathlibExt.NumberTheory.SchinzelZassenhaus
open Polynomial


/-- Coefficients of the solution `h` of `h + h ^ 2 = W` with `h(0) = W(0)`. -/
private noncomputable def sqrtAux (w : ℕ → ℤ) (n : ℕ) : ℤ :=
  w n - ∑ i : Fin n, if _hi : 0 < (i : ℕ) then sqrtAux w i * sqrtAux w (n - i) else 0
decreasing_by
  all_goals first | exact i.2 | omega

/-- The zeroth coefficient of `sqrtAux w` is `w 0`. -/
private theorem sqrtAux_zero (w : ℕ → ℤ) : sqrtAux w 0 = w 0 := by
  rw [sqrtAux]; simp

/-- For `W ∈ Xℤ⟦X⟧` there is `h ∈ Xℤ⟦X⟧` with `h + h² = W`. -/
private theorem exists_add_sq_eq (W : PowerSeries ℤ) (hW : PowerSeries.constantCoeff W = 0) :
    ∃ h : PowerSeries ℤ, PowerSeries.constantCoeff h = 0 ∧ h + h ^ 2 = W := by
  set w : ℕ → ℤ := fun n => PowerSeries.coeff n W
  have h0 : sqrtAux w 0 = 0 := by
    rw [sqrtAux_zero]; simpa [w] using hW
  refine ⟨PowerSeries.mk (sqrtAux w), by simpa using h0, ?_⟩
  ext n
  rw [map_add, pow_two, PowerSeries.coeff_mul, PowerSeries.coeff_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [PowerSeries.coeff_mk, Nat.sub_self, h0, mul_zero, add_zero]
  conv_lhs => rw [sqrtAux]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => if hi : 0 < i then sqrtAux w i * sqrtAux w (n - i) else 0)]
  have : ∑ i ∈ Finset.range n, (if hi : 0 < i then sqrtAux w i * sqrtAux w (n - i) else 0) =
      ∑ i ∈ Finset.range n, sqrtAux w i * sqrtAux w (n - i) := by
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · rfl
    · have : i = 0 := by omega
      simp [this, h0]
  rw [this]
  simp [w]

/-- If $Q = U^2 + 4V$ in $\mathbb{Z}[X]$ with $U(0) = 1$ and $V(0) = 0$, then $Q$ has a square root
$f \in \mathbb{Z}[[X]]$ with $f(0) = 1$. -/
theorem exists_sqrt_of_eq_sq_add_four_mul (Q U V : ℤ[X]) (hQ : Q = U ^ 2 + 4 * V)
    (hU : U.coeff 0 = 1) (hV : V.coeff 0 = 0) :
    ∃ f : PowerSeries ℤ, PowerSeries.constantCoeff f = 1 ∧ f ^ 2 = (Q : PowerSeries ℤ) := by
  set u : PowerSeries ℤ := (U : PowerSeries ℤ)
  have hu0 : PowerSeries.constantCoeff u = ((1 : ℤˣ) : ℤ) := by
    simp [u, constantCoeff_coe, hU]
  set ui := PowerSeries.invOfUnit u 1
  have hu : u * ui = 1 := PowerSeries.mul_invOfUnit u 1 hu0
  set W : PowerSeries ℤ := (V : PowerSeries ℤ) * ui ^ 2
  have hW : PowerSeries.constantCoeff W = 0 := by
    simp [W, constantCoeff_coe, hV]
  obtain ⟨h, hh0, hh⟩ := exists_add_sq_eq W hW
  refine ⟨u * (1 + 2 * h), ?_, ?_⟩
  · rw [map_mul, map_add, map_mul, hh0, hu0]; simp
  · have h4 : ((4 : ℤ[X]) : PowerSeries ℤ) = 4 := map_ofNat coeToPowerSeries.ringHom 4
    rw [hQ, coe_add, coe_mul, coe_pow, h4]
    linear_combination (4 * u ^ 2) * hh + (4 * (V : PowerSeries ℤ) * (u * ui + 1)) * hu

/-- Let $f \in \mathbb{Z}[[X]]$ with $f^2 = Q$ for a polynomial $Q \in \mathbb{Z}[X]$. If $q f = p$
in $\mathbb{Q}[[X]]$ for polynomials $p, q \in \mathbb{Q}[X]$ with $q(0) \ne 0$, then $f$ is a
polynomial. -/
theorem exists_polynomial_of_sq_eq_of_rational (f : PowerSeries ℤ) (Q : ℤ[X])
    (hf : f ^ 2 = (Q : PowerSeries ℤ)) (p q : ℚ[X]) (hq : q.coeff 0 ≠ 0)
    (h : (q : PowerSeries ℚ) * PowerSeries.map (Int.castRingHom ℚ) f = (p : PowerSeries ℚ)) :
    ∃ S : ℤ[X], f = (S : PowerSeries ℤ) := by
  set φ := Int.castRingHom ℚ
  set F := PowerSeries.map φ f
  have hq0 : q ≠ 0 := fun h0 => hq (by simp [h0])
  have hF2 : F ^ 2 = ((Q.map φ : ℚ[X]) : PowerSeries ℚ) := by
    rw [← map_pow, hf, Polynomial.polynomial_map_coe]
  have hp2 : p ^ 2 = q ^ 2 * Q.map φ := by
    apply Polynomial.coe_injective ℚ
    simp only [coe_pow, coe_mul, ← h, ← hF2]
    ring
  obtain ⟨s, hs⟩ : q ∣ p := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 ⟨_, hp2⟩
  have hFs : F = (s : PowerSeries ℚ) := by
    apply mul_left_cancel₀ (show (q : PowerSeries ℚ) ≠ 0 by simpa using hq0)
    rw [h, hs, coe_mul]
  refine ⟨PowerSeries.trunc (s.natDegree + 1) f, ?_⟩
  ext n
  rw [coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hn
  · rfl
  · have h1 := congrArg (PowerSeries.coeff n) hFs
    rw [PowerSeries.coeff_map, coeff_coe, coeff_eq_zero_of_natDegree_lt (by omega)] at h1
    simpa [φ] using h1

end MathlibExt.NumberTheory.SchinzelZassenhaus
