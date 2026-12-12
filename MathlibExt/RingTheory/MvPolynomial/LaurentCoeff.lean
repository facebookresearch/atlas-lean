/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Laurent coefficients of multivariate polynomials

For a finite type `σ`, an integer vector `a : σ → ℤ` and a polynomial `p` in the variables `σ`,
the Laurent coefficient `MvPolynomial.laurentCoeff a p` is the coefficient of `p` at the monomial
`x^a` when `a ≥ 0`, and `0` otherwise. It reads a polynomial as a Laurent polynomial, which is how
the fractions `p / x^c` in a localization at a monomial are compared coefficientwise: multiplying
by `x^c` shifts the Laurent coefficients by `c` (`MvPolynomial.laurentCoeff_monomial_mul`).
-/

@[expose] public section

namespace MvPolynomial

variable {σ : Type*}

section LaurentCoeff

variable [Fintype σ] {R : Type*} [CommSemiring R]

/-- The exponent vector `(max(a_v, 0))_v` of an integer vector `a`. -/
noncomputable def toNatExp (a : σ → ℤ) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (a v).toNat

/-- The entries of `toNatExp a` are `max(a_v, 0)`. -/
@[simp] theorem toNatExp_apply (a : σ → ℤ) (v : σ) : toNatExp a v = (a v).toNat := by
  simp [toNatExp]

/-- **Laurent coefficient.** For an integer vector `a` and a polynomial `p` over a commutative
semiring `R`, the coefficient of `p` at the monomial `x^a` when `a ≥ 0`, and `0` otherwise. -/
noncomputable def laurentCoeff (a : σ → ℤ) (p : MvPolynomial σ R) : R :=
  if 0 ≤ a then p.coeff (toNatExp a) else 0

/-- Laurent coefficients are additive. -/
theorem laurentCoeff_add (a : σ → ℤ) (p q : MvPolynomial σ R) :
    laurentCoeff a (p + q) = laurentCoeff a p + laurentCoeff a q := by
  unfold laurentCoeff; split_ifs <;> simp

/-- Laurent coefficients are `R`-linear. -/
theorem laurentCoeff_C_mul (a : σ → ℤ) (c : R) (p : MvPolynomial σ R) :
    laurentCoeff a (C c * p) = c * laurentCoeff a p := by
  unfold laurentCoeff; split_ifs <;> simp [coeff_C_mul]

/-- The Laurent coefficients of `0` vanish. -/
theorem laurentCoeff_zero (a : σ → ℤ) : laurentCoeff a (0 : MvPolynomial σ R) = 0 := by
  unfold laurentCoeff; split_ifs <;> simp

/-- Laurent coefficients commute with finite sums. -/
theorem laurentCoeff_sum {α : Type*} (s : Finset α) (a : σ → ℤ) (p : α → MvPolynomial σ R) :
    laurentCoeff a (∑ j ∈ s, p j) = ∑ j ∈ s, laurentCoeff a (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentCoeff_zero]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, laurentCoeff_add, ih]

/-- The Laurent coefficient at a vector with a negative entry is `0`. -/
theorem laurentCoeff_of_not_nonneg {a : σ → ℤ} (ha : ¬ 0 ≤ a) (p : MvPolynomial σ R) :
    laurentCoeff a p = 0 := by
  simp [laurentCoeff, ha]

/-- At a natural exponent vector `b`, the Laurent coefficient is the coefficient at `x^b`. -/
theorem laurentCoeff_natCast (b : σ →₀ ℕ) (p : MvPolynomial σ R) :
    laurentCoeff (fun v => (b v : ℤ)) p = p.coeff b := by
  have h0 : (0 : σ → ℤ) ≤ fun v => (b v : ℤ) := fun v => by simp
  rw [laurentCoeff, ite_eq_left h0]
  congr 1
  ext v
  simp

/-- Multiplying by the monomial `x^c` shifts Laurent coefficients by `c`. -/
theorem laurentCoeff_monomial_mul (a : σ → ℤ) (c : σ →₀ ℕ) (p : MvPolynomial σ R) :
    laurentCoeff (a + fun v => (c v : ℤ)) (monomial c 1 * p) = laurentCoeff a p := by
  unfold laurentCoeff
  by_cases ha : 0 ≤ a
  · have hac : 0 ≤ a + fun v => (c v : ℤ) := fun v => by
      have := ha v; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢; omega
    rw [ite_eq_left ha, ite_eq_left hac, coeff_monomial_mul']
    have hle : c ≤ toNatExp (a + fun v => (c v : ℤ)) := fun v => by
      have := ha v; simp only [toNatExp_apply, Pi.add_apply, Pi.zero_apply] at this ⊢; omega
    rw [ite_eq_left hle, one_mul]
    congr 1
    ext v
    have := ha v
    simp only [Finsupp.coe_tsub, Pi.sub_apply, toNatExp_apply, Pi.add_apply,
      Pi.zero_apply] at this ⊢
    omega
  · rw [ite_eq_right ha]
    split_ifs with hac
    · rw [coeff_monomial_mul', ite_eq_right]
      intro hle
      apply ha
      intro v
      have h1 := hle v
      have h2 := hac v
      simp only [toNatExp_apply, Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      omega
    · rfl

/-- The Laurent coefficients of the monomial `x^b`: `1` at `b` and `0` elsewhere. -/
theorem laurentCoeff_monomial (a : σ → ℤ) (b : σ →₀ ℕ) :
    laurentCoeff a (monomial b (1 : R)) = if a = (fun v => (b v : ℤ)) then 1 else 0 := by
  classical
  unfold laurentCoeff
  split_ifs with ha hab hab
  · rw [coeff_monomial, ite_eq_left]
    ext v; simp [hab]
  · rw [coeff_monomial, ite_eq_right]
    intro he
    apply hab
    funext v
    have := ha v
    have h2 := congrArg (· v) he
    simp only [toNatExp_apply, Pi.zero_apply] at this h2
    omega
  · exact absurd (hab ▸ fun v => by simp) ha
  · rfl

end LaurentCoeff

end MvPolynomial
