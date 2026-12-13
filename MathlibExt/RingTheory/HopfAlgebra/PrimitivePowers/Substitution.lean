/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PrimitivePowers.PrimeField
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# Formal substitution in Frobenius coordinates
-/

@[expose] public noncomputable section
open Polynomial
namespace Polynomial.PrimitivePowers
variable {K : Type*} [Field K]

def linearize (p : ℕ) : K[X] →ₗ[K] K[X] :=
  (assemble p).comp (basisMonomials K).repr.toLinearMap

lemma linearize_monomial (p n : ℕ) (a : K) :
    linearize p (monomial n a) = monomial (p ^ n) a := by
  apply (basisMonomials K).repr.injective
  change Finsupp.mapDomain (p ^ ·) (.single n a) = .single (p ^ n) a
  exact Finsupp.mapDomain_single

lemma linearize_injective (p : ℕ) [Fact p.Prime] : Function.Injective (linearize (K := K) p) :=
  (assemble_injective p).comp (basisMonomials K).repr.injective

lemma linearize_powers (p : ℕ) [Fact p.Prime] (g : K[X]) :
    ∀ n, (linearize p g).coeff n ≠ 0 → ∃ i : ℕ, n = p ^ i :=
  (range_assemble p _).mp ⟨_, rfl⟩

/-- **Composition of primitive polynomials over the prime field multiplies their coordinates.**
Encode $g=\sum a_iT^i$ by $P_g(x)=\sum a_ix^{p^i}$. Then $P_{gh}=P_g\circ P_h$ as
formal polynomials over $\mathbb F_p$. The product on the left is ordinary polynomial
multiplication; the operation on the right is substitution, not ordinary multiplication.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 7, printed p. 291 (prime field), in the ordinary tensor-product case: even-degree
generator or characteristic two, as distinguished in Example 3C.1, printed p. 284. This substitution
formula in Frobenius coordinates is derived here. -/
lemma linearize_mul (p : ℕ) [Fact p.Prime] (f g : (ZMod p)[X]) :
    linearize p (f * g) = (linearize p f).comp (linearize p g) := by
  induction f using Polynomial.induction_on' with
  | add f h hf hh => rw [add_mul, map_add, map_add, add_comp, hf, hh]
  | monomial i a =>
    induction g using Polynomial.induction_on' with
    | add g h hg hh =>
      rw [mul_add, map_add, map_add, comp_eq_aeval, eval_add_of_powers p (linearize_powers p _),
        ← comp_eq_aeval, ← comp_eq_aeval, ← hg, ← hh]
    | monomial j b =>
      rw [monomial_mul_monomial, linearize_monomial, linearize_monomial, linearize_monomial,
        monomial_comp, monomial_pow, C_mul_monomial, ZMod.pow_card_pow, pow_add]
      rw [Nat.mul_comm (p ^ i) (p ^ j)]

lemma linearize_one (p : ℕ) : linearize (K := K) p 1 = X := by
  rw [← monomial_zero_one, linearize_monomial, pow_zero, monomial_one_one_eq_X]

/-- **Primitive substitutions over the prime field commute as formal polynomials.**
If $f$ and $g$ both have primitive coproduct for the additive generator over $\mathbb F_p$,
then $f\circ g=g\circ f$ in the polynomial ring. The prime-field hypothesis matters:
in a larger field Frobenius need not fix the coefficients.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 7, printed p. 291 (prime field), in the ordinary tensor-product case: even-degree
generator or characteristic two, as distinguished in Example 3C.1, printed p. 284.
Commutativity under substitution over the prime field is derived here. -/
lemma primitive_comp_comm (p : ℕ) [Fact p.Prime] {f g : (ZMod p)[X]}
    (hf : Bialgebra.IsPrimitiveElem (ZMod p) (rankOne (ZMod p) f))
    (hg : Bialgebra.IsPrimitiveElem (ZMod p) (rankOne (ZMod p) g)) : f.comp g = g.comp f := by
  obtain ⟨a, ha⟩ := ((primeField p f).mp hf).exists
  obtain ⟨b, hb⟩ := ((primeField p g).mp hg).exists
  let E := (basisMonomials (ZMod p)).repr
  have he (v : ℕ →₀ ZMod p) : linearize p (E.symm v) = assemble p v := by
    change assemble p (E (E.symm v)) = _; rw [E.apply_symm_apply]
  rw [← ha, ← hb, ← he a, ← he b, ← linearize_mul, ← linearize_mul, mul_comm]

end Polynomial.PrimitivePowers
