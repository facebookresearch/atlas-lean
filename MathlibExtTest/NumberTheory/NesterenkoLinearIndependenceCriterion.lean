/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NesterenkoLinearIndependenceCriterion
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# A two-number consequence of Nesterenko's criterion

The theorem applies Nesterenko's criterion to two numbers at fixed, nontrivial growth
and decay rates.

## Main results

* `MathlibExtTest.NumberTheory.NesterenkoLinearIndependenceCriterion.two_numbers_linearIndependent`
  derives rational linear independence from coefficient-root limsup at most `2` and
  an exact evaluated-form-root limit of `1 / 2`.

## References

Sources: Yu. V. Nesterenko, "On the linear independence of numbers",
Vestnik Moskovskogo Universiteta, Seriya I, Matematika, Mekhanika (1985), no. 1,
pp. 46–49; Moscow University Mathematics Bulletin 40 (1985), no. 1, pp. 69–74.
K. Ball and T. Rivoal, "Irrationalité d'une infinité de valeurs de la fonction zêta
aux entiers impairs", Inventiones Mathematicae 146 (2001), pp. 193–207, Proposition 1,
https://doi.org/10.1007/s002220100168.
S. Fischler, "Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)",
Séminaire Bourbaki 910 (2002–2003), Astérisque 294 (2004), pp. 27–62, Théorème 6,
https://arxiv.org/abs/math/0303066v1.
-/

public section

namespace MathlibExtTest.NumberTheory.NesterenkoLinearIndependenceCriterion

/--
`MathlibExtTest.NumberTheory.NesterenkoLinearIndependenceCriterion.two_numbers_linearIndependent`
applies Nesterenko's criterion at coefficient growth `2` and exact form decay `1 / 2`.
-/
public theorem two_numbers_linearIndependent
    (θ : Fin 2 → ℝ) (p : ℕ → Fin 2 → ℤ)
    (hp : ∀ j : Fin 2,
      Filter.limsup (fun n : ℕ =>
        ((|(p n j : ℝ)| ^ (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) Filter.atTop ≤
          (2 : EReal))
    (hℓ : Filter.Tendsto (fun n : ℕ =>
      |∑ j : Fin 2, (p n j : ℝ) * θ j| ^ (1 / ((n : ℝ) + 1)))
        Filter.atTop (nhds (1 / 2))) : LinearIndependent ℚ θ := by
  have hdim := MetaMathlibExt.nesterenko_linear_independence_criterion
    2 (by decide) θ (1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) p hp hℓ
  have hlog : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hlog, neg_div, div_self hlog_ne] at hdim
  norm_num at hdim
  apply linearIndependent_iff_card_le_finrank_span.mpr
  change 2 ≤ Module.finrank ℚ (Submodule.span ℚ (Set.range θ))
  exact_mod_cast hdim

end MathlibExtTest.NumberTheory.NesterenkoLinearIndependenceCriterion
