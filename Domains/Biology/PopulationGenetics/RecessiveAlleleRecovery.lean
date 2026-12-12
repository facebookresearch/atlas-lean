/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exponents in the recovery of a recessive allele

Bovier, Coquille and Neukirch study a three-allele Mendelian diploid population with dominance order
`a < A < B`, phenotype-dependent natural death rates `D + Δ`, `D`, `D − Δ`, common fertility `f`
and logistic competition `c`. A resident `AA` population carries the unfit recessive allele `a` at
order `ε` in heterozygotes, a dominant mutant `B` enters at order `ε³`, and the recessive
homozygote `aa` eventually reinvades and coexists with `BB`.

This module formalizes the monomorphic equilibria and the exponent arithmetic behind the
time scales of that result:

* `deathRate`, `monoEq`: the phenotype death rates and the monomorphic equilibrium densities
  `(f − D_u)/c`, with `monoEq_isEquilibrium` (each solves the monomorphic logistic equation) and
  `monoEq_pos_ordered` (all three are positive and ordered `a < A < B` when `f > D + Δ`).
* `erosion_exponent`: with `Σ = ε (1 + t)^(−Δ)` at the leading order `t = ε^(−1/(1 − Δ))`, the
  remaining amount of `a` is `ε^(1 + Δ/(1 − Δ))`; and `printed_exponent_lt` shows the printed
  exponent `1 + Δ/(1 + Δ)` is strictly smaller for `0 < Δ < 1`.
* `bracket_le` and `bracket_lt`: the two exponents of the second-phase duration bracket satisfy
  `ε^(−1/(1 + η n̄ − Δ)) ≤ ε^(−1/(1 + η n̄/4 − Δ))` for `0 < ε < 1`, strictly when `η n̄ > 0`, so
  they coincide only when `η = 0`.
* `growth_threshold_iff`: the lower growth rate `η n̄/4 − Δ` of the allele-`a` sum is positive iff
  `η > 4Δ/n̄`.

The ordinary differential equation with its Mendelian birth rates, the four-phase convergence to
the coexistence state, the time bracket itself and the non-hyperbolic stability of that state need
an analysis of the full system that this module does not contain; they are left as follow-up work
and are not stated here.

## References

* A. Bovier, L. Coquille and R. Neukirch, "The recovery of a recessive allele in a Mendelian
  diploid model", J. Math. Biol. 77 (2018) 971–1033 (preprint arXiv:1703.02459v3), Section 2,
  Theorem 3.1 and the proof of Theorem 4.19.
-/

open Real

namespace Domains.Biology.PopulationGenetics.RecessiveAlleleRecovery

/-- The three phenotypes, in dominance order `a < A < B`.

Source: A. Bovier, L. Coquille and R. Neukirch, "The recovery of a recessive allele in a Mendelian
diploid model", J. Math. Biol. 77 (2018) 971–1033, arXiv:1703.02459v3 Section 2 (the
phenotypes). -/
inductive Phenotype
  | a
  | A
  | B
  deriving DecidableEq

/-- The natural death rate of each phenotype: `D + Δ` for `a`, `D` for `A` and `D − Δ` for `B`.

Source: A. Bovier, L. Coquille and R. Neukirch, J. Math. Biol. 77 (2018) 971–1033,
arXiv:1703.02459v3 Section 2 (the natural death rates). -/
def deathRate (D Δ : ℝ) : Phenotype → ℝ
  | .a => D + Δ
  | .A => D
  | .B => D - Δ

/-- The monomorphic equilibrium density `(f − D_u)/c` of a population consisting only of the
homozygote of phenotype `u`.

Source: A. Bovier, L. Coquille and R. Neukirch, J. Math. Biol. 77 (2018) 971–1033,
arXiv:1703.02459v3 Section 2 (the monomorphic equilibrium `n̄_u`). -/
noncomputable def monoEq (f D Δ c : ℝ) (u : Phenotype) : ℝ := (f - deathRate D Δ u) / c

/-- The monomorphic equilibrium solves the monomorphic logistic equation
`f n − (D_u + c n) n = 0`.

Source: A. Bovier, L. Coquille and R. Neukirch, J. Math. Biol. 77 (2018) 971–1033,
arXiv:1703.02459v3 Section 2 (the monomorphic equilibrium `n̄_u`). -/
theorem monoEq_isEquilibrium {f D Δ c : ℝ} (hc : c ≠ 0) (u : Phenotype) :
    f * monoEq f D Δ c u - (deathRate D Δ u + c * monoEq f D Δ c u) * monoEq f D Δ c u = 0 := by
  unfold monoEq
  field_simp
  ring

/-- With `c > 0`, `Δ > 0` and `f > D + Δ`, the three monomorphic equilibria are positive and
ordered `n̄_a < n̄_A < n̄_B`.

Derived here. -/
theorem monoEq_pos_ordered {f D Δ c : ℝ} (hc : 0 < c) (hΔ : 0 < Δ) (hf : D + Δ < f) :
    0 < monoEq f D Δ c .a ∧ monoEq f D Δ c .a < monoEq f D Δ c .A ∧
      monoEq f D Δ c .A < monoEq f D Δ c .B := by
  unfold monoEq deathRate
  refine ⟨div_pos (by linarith) hc, ?_, ?_⟩ <;>
    exact div_lt_div_of_pos_right (by linarith) hc

/-! ### Exponents -/

/-- **The erosion exponent.** For `ε > 0` and `0 < Δ < 1`, the leading-order remaining amount
`ε · t^(−Δ)` of allele `a` at the leading-order end `t = ε^(−1/(1 − Δ))` of the second phase is
`ε^(1 + Δ/(1 − Δ))`.

Derived here, as the leading-order computation in the proof of Theorem 4.19.

Source: A. Bovier, L. Coquille and R. Neukirch, J. Math. Biol. 77 (2018) 971–1033,
arXiv:1703.02459v3, the proof of Theorem 4.19 (`Σ_{aA,aB}(T₂) = Θ(ε^(1 + Δ/(1 − Δ)))`) and
Theorem 3.1(1). -/
theorem erosion_exponent {ε Δ : ℝ} (hε : 0 < ε) (hΔ1 : Δ < 1) :
    ε * (ε ^ (-(1 / (1 - Δ)))) ^ (-Δ) = ε ^ (1 + Δ / (1 - Δ)) := by
  have h1 : (1 : ℝ) - Δ ≠ 0 := by linarith
  rw [← Real.rpow_mul hε.le, Real.rpow_add hε, Real.rpow_one]
  congr 2
  field_simp

/-- **The printed exponent is smaller.** For `0 < Δ < 1`, the exponent `1 + Δ/(1 + Δ)` printed in
Theorem 3.1(1) is strictly smaller than the exponent `1 + Δ/(1 − Δ)` that its proof establishes.

Derived here.

Source: A. Bovier, L. Coquille and R. Neukirch, J. Math. Biol. 77 (2018) 971–1033,
arXiv:1703.02459v3 Theorem 3.1(1) and the proof of Theorem 4.19. -/
theorem printed_exponent_lt {Δ : ℝ} (hΔ : 0 < Δ) (hΔ1 : Δ < 1) :
    1 + Δ / (1 + Δ) < 1 + Δ / (1 - Δ) := by
  have h1 : 0 < 1 - Δ := by linarith
  have h2 : 1 - Δ < 1 + Δ := by linarith
  have := div_lt_div_of_pos_left hΔ h1 h2
  linarith

/-- **The two ends of the duration bracket.** For `0 < ε < 1`, `η n̄ ≥ 0`, and
`1 + η n̄/4 − Δ > 0`, the lower end `ε^(−1/(1 + η n̄ − Δ))` of the bracket is at most its upper end
`ε^(−1/(1 + η n̄/4 − Δ))`.

Derived here.

Source: A. Bovier, L. Coquille and R. Neukirch, J. Math. Biol. 77 (2018) 971–1033,
arXiv:1703.02459v3, the proof of Theorem 4.19, Eq. (4.219) (the bracket on the second-phase
duration). -/
theorem bracket_le {ε η n Δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hηn : 0 ≤ η * n)
    (hpos : 0 < 1 + η * n / 4 - Δ) :
    ε ^ (-(1 / (1 + η * n - Δ))) ≤ ε ^ (-(1 / (1 + η * n / 4 - Δ))) := by
  apply Real.rpow_le_rpow_of_exponent_ge hε hε1.le
  have hle : 1 + η * n / 4 - Δ ≤ 1 + η * n - Δ := by linarith
  have := one_div_le_one_div_of_le hpos hle
  linarith

/-- The two ends of the bracket differ when `η n̄ > 0`: the lower end is then strictly smaller, so a
single `Θ` time scale does not follow for `η > 0`.

Derived here.

Source: A. Bovier, L. Coquille and R. Neukirch, J. Math. Biol. 77 (2018) 971–1033,
arXiv:1703.02459v3, the proof of Theorem 4.19, Eq. (4.219), and Theorem 3.1. -/
theorem bracket_lt {ε η n Δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hηn : 0 < η * n)
    (hpos : 0 < 1 + η * n / 4 - Δ) :
    ε ^ (-(1 / (1 + η * n - Δ))) < ε ^ (-(1 / (1 + η * n / 4 - Δ))) := by
  apply Real.rpow_lt_rpow_of_exponent_gt hε hε1
  have hlt : 1 + η * n / 4 - Δ < 1 + η * n - Δ := by linarith
  have := one_div_lt_one_div_of_lt hpos hlt
  linarith

/-- **The growth threshold.** For `n̄ > 0`, the lower bound `η n̄/4 − Δ` on the growth rate of the
allele-`a` sum, obtained from `n_BB ≥ n̄/4`, is positive iff `η > 4Δ/n̄`.

Derived here.

Source: A. Bovier, L. Coquille and R. Neukirch, J. Math. Biol. 77 (2018) 971–1033,
arXiv:1703.02459v3 Theorem 3.1(2) and the proof of Theorem 4.19, Eq. (4.216). -/
theorem growth_threshold_iff {η n Δ : ℝ} (hn : 0 < n) :
    0 < η * n / 4 - Δ ↔ 4 * Δ / n < η := by
  rw [div_lt_iff₀ hn]
  constructor <;> intro h <;> linarith

end Domains.Biology.PopulationGenetics.RecessiveAlleleRecovery
