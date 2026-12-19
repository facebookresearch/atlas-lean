/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Combinatorics.Perm.EulerianElements
public import MathlibExt.Combinatorics.Perm.IntegralConvolution

/-!
# Integral convolution and Eulerian composition

For every natural alphabet size `m`, the canonical integral convolution element
`integralConvolutionElement ℚ n m` equals the rational Eulerian value `Λ_n(m)`.
The comparison follows from the integral coefficient formula and evaluation of the
Eulerian descent polynomial. The empty word and the empty alphabet are included.

The natural-parameter identity `Λ_n(a)Λ_n(b)=Λ_n(a*b)` is the canonical integral
convolution multiplication law transported through this comparison.

References: Stanley, *Enumerative Combinatorics*, Volume 1; Loday, *Cyclic Homology*.
-/

@[expose] public section
noncomputable section

open scoped BigOperators

namespace Equiv.Perm

/-- For `n,m : ℕ`, the integral stable-sort convolution in `ℚ[S_n]` equals
`Λ_n(m) = ∑ σ, P_(n,descentNumber σ)(m) sign(σ) [σ]`, where
`P_(n,d)(X) = (1/n!)∏_(j=0)^(n-1)(X+j-d)`. -/
theorem integralConvolutionElement_eq_eulerianLambda (n m : ℕ) :
    integralConvolutionElement ℚ n m = eulerianLambda n (m : ℚ) := by
  classical
  cases n with
  | zero =>
    let _ : Unique (Perm (Fin 0)) :=
      { default := 1, uniq := fun σ => Subsingleton.elim _ _ }
    rw [integralConvolutionElement_degree_zero, eulerianLambda, Fintype.sum_unique]
    simp [descentBinomialPolynomial, MonoidAlgebra.one_def]
  | succ n =>
    ext σ
    rw [integralConvolutionElement_coefficient_succ]
    simp only [eulerianLambda, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    congr 1
    cases m with
    | zero =>
      simp only [Nat.cast_zero, Nat.add_zero]
      rw [← Polynomial.coeff_zero_eq_eval_zero,
        descentBinomialPolynomial_coeff_zero _ _ (by omega) (descentNumber_lt σ (by omega)),
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    | succ m =>
      have he := descentBinomialPolynomial_eval_succ (n + 1) (descentNumber σ) m
        (by omega) (descentNumber_lt σ (by omega))
      have hdegree : n + (m + 1) = n + 1 + m := by omega
      have he₂ : (descentBinomialPolynomial (n + 1) (descentNumber σ)).eval
          (((m + 1 : ℕ) : ℚ)) =
            (((n + (m + 1) - descentNumber σ).choose (n + 1)) : ℚ) := by
        simpa only [Nat.cast_succ, hdegree] using he
      exact he₂.symm

/-- For `n : ℕ`, let `Λ_n(t)` be the sign-weighted descent-polynomial family in
`ℚ[S_n]`. For all `a,b : ℕ`, including zero parameters and the empty word,
`Λ_n(a) * Λ_n(b) = Λ_n(a*b)`, with natural parameters coerced to `ℚ`. -/
theorem eulerianLambda_mul_nat (n a b : ℕ) :
    eulerianLambda n (a : ℚ) * eulerianLambda n (b : ℚ) = eulerianLambda n ((a * b : ℕ) : ℚ) := by
  simpa only [integralConvolutionElement_eq_eulerianLambda] using
    integralConvolutionElement_mul ℚ n a b

end Equiv.Perm
