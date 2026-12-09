/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.Germ.Specialization

@[expose] public section

open Filter Topology Polynomial

namespace MathlibExtTest.SeveralComplexVariables

open MathlibExt.SeveralComplexVariables holomorphicGerms

/-! Near the origin, the germ `Q(z₁)` is computed by specializing `Q` at `w` and evaluating at
`z₁`. -/

example {n : ℕ} (Q : Polynomial (holomorphicGerms n)) :
    ∀ᶠ z in 𝓝 (0 : Fin (n + 1) → ℂ),
      analyticRep (polyEmbed Q) z = (specAt Q (Fin.tail z)).eval (z 0) :=
  eventually_analyticRep_polyEmbed Q

/-! Specialization commutes with products and resultants near the origin. -/

example {n : ℕ} (A B : Polynomial (holomorphicGerms n)) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), specAt (A * B) w = specAt A w * specAt B w :=
  eventually_specAt_mul A B

example {n : ℕ} (A B : Polynomial (holomorphicGerms n)) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), analyticRep (A.resultant B) w =
      (specAt A w).resultant (specAt B w) A.natDegree B.natDegree :=
  eventually_analyticRep_resultant A B _ _

/-! The roots of the specializations of `z₁² + a(w)`, with `a(0) = 0`, are eventually smaller than
`1 / 2`. -/

example {n : ℕ} {a : holomorphicGerms n} (ha : evalAtZero a = 0) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), ∀ ξ : ℂ,
      (specAt (X ^ 2 + C a) w).eval ξ = 0 → ‖ξ‖ < 1 / 2 := by
  refine eventually_norm_lt_of_eval_specAt_eq_zero (k := 2) ?_ (by norm_num)
  refine isWeierstrassPolynomial_iff.2 ⟨monic_X_pow_add (degree_C_le.trans_lt (by
    exact_mod_cast (by norm_num : 0 < 2))), ?_, fun j hj => ?_⟩
  · rw [natDegree_add_C, natDegree_X_pow]
  · interval_cases j <;> simp [coeff_X_pow, coeff_C, ha]

/-! The fibre lemma: over every small point of `Z(J)` lies a small common root. -/

example {n k m N : ℕ} {P : Polynomial (holomorphicGerms n)} (hP : IsWeierstrassPolynomial P k)
    (R : Fin m → Polynomial (holomorphicGerms n)) (hN : ∀ i, (R i).natDegree ≤ N)
    {J : Ideal (holomorphicGerms n)}
    (hJ : ∀ t : ℕ,
      P.resultant (∑ i : Fin m, C ((t : holomorphicGerms n) ^ (i : ℕ)) * R i) k N ∈ J) :
    ∀ᶠ w in 𝓝 (0 : Fin n → ℂ), w ∈ zeroSet J →
      ∃ ξ : ℂ, ‖ξ‖ < 1 ∧ (specAt P w).eval ξ = 0 ∧ ∀ i, (specAt (R i) w).eval ξ = 0 :=
  exists_fiber_point hP R hN hJ one_pos

end MathlibExtTest.SeveralComplexVariables
