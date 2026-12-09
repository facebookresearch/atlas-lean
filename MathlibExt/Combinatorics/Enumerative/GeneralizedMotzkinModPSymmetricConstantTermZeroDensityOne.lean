/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.GeneralizedMotzkinCentralTrinomial
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import MathlibExt.NumberTheory.ConstantTermZeroDensity

/-!
# Density-one zeros of shifted central trinomial combinations

For integers `α`, `β` with `α ≠ 0`, a prime `p`, a natural number `h < p`, and integer
coefficients `c`, if a central trinomial coefficient vanishes modulo `p`, then the finite
shifted combination vanishes modulo `p` with natural density one. The proof expresses the
combination as a constant term and applies the density theorem for Laurent polynomial powers.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers Modulo p*,
INTEGERS 26 (2026), Article A22, Lemma 2.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Density one for zeros of shifted combinations of central trinomial coefficients.** Let
$\alpha$ and $\beta$ be integers with $\alpha \neq 0$, and write $a_r$ for the generalized central
trinomial coefficient with parameters $\alpha, \beta$, the constant term of
$(\alpha x^{-1} + \beta + \alpha x)^r$. Let $p$ be a prime, let $h < p$ be a natural number, let
$(c_i)_{i \ge 0}$ be a sequence of integers, and set $b_r = \sum_{i=0}^{h} c_i a_{r+i}$ for
$r \in \mathbb{N}$. If $a_r \equiv 0 \pmod p$ for some $r \in \mathbb{N}$, then the set of
$r \in \mathbb{N}$ with $b_r \equiv 0 \pmod p$ has natural density $1$.

Source: Nadav Kohen, *Density and Symmetry in the Generalized Motzkin Numbers
Modulo p*, INTEGERS 26 (2026), Article A22, Lemma 2. -/
public theorem symmetricConstantTerm_zero_density_one
    (α β : ℤ) (hα : α ≠ 0) (c : ℕ → ℤ) (h p : ℕ)
    (hp : p.Prime) (hph : h < p)
    (hzero : ∃ r : ℕ, centralTrinomial α β r ≡ 0 [ZMOD p]) :
    let b := fun r : ℕ =>
      ∑ i ∈ Finset.range (h + 1), c i * centralTrinomial α β (r + i)
    ({r | b r ≡ 0 [ZMOD p]} : Set ℕ).HasDensity 1
    := by
  have _ := hα
  have _ := hph
  let P := trinomialLaurent α β
  let Q := ∑ i ∈ Finset.range (h + 1), LaurentPolynomial.C (c i) * P ^ i
  have hQ (r : ℕ) : (P ^ r * Q).coeff 0 =
      ∑ i ∈ Finset.range (h + 1), c i * centralTrinomial α β (r + i) := by
    dsimp only [Q]
    rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_left_comm, ← pow_add, ← LaurentPolynomial.single_eq_C,
      AddMonoidAlgebra.coeff_single_zero_mul]
    rfl
  let e := AddMonoidAlgebra.mapDomainRingEquiv ℤ
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ)).symm
  have hcoeff (F : LaurentPolynomial ℤ) : (e F).coeff 0 = F.coeff 0 := by
    simp [e]
  obtain ⟨r, hr⟩ := hzero
  have hP : ∃ n, (p : ℤ) ∣ (e P ^ n).coeff 0 := by
    refine ⟨r, ?_⟩
    rw [← map_pow, hcoeff]
    exact Int.modEq_zero_iff_dvd.mp hr
  simpa only [← map_pow, ← map_mul, hcoeff, hQ, Int.modEq_zero_iff_dvd]
    using (constantTerm_zero_density_mod_prime hp (e P) hP (e Q)).1

end

end MetaMathlibExt
