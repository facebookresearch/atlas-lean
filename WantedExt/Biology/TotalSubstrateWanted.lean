/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Total-substrate reformulation and total QSSA of Michaelis–Menten kinetics

With total substrate `s̄ = s + c` and conserved total enzyme `e₀ = e + c > 0`, the
Michaelis–Menten mass-action system becomes `d s̄/dt = -k₂ c`,
`dc/dt = k₁ ((e₀ - c)(s̄ - c) - K_M c)`. Its complex nullcline is the quadratic
`c² - (e₀ + K_M + s̄) c + e₀ s̄ = 0` (Ciliberto et al., Eq. (1)); for `s̄ ≥ 0` the total
QSSA complex `c_tQSS(s̄)` is its lower root
`(e₀ + K_M + s̄ - √((e₀ + K_M + s̄)² - 4 e₀ s̄))/2`, and the reduced substrate equation is
`d s̄/dt = -k₂ c_tQSS(s̄)` (Eq. (2)). `K_M > 0` follows from `k₁, k₂ > 0`, `k₋₁ ≥ 0`.

Sources: J. A. M. Borghans, R. J. de Boer and L. A. Segel, *Extending the quasi-steady state
approximation by changing variables*, Bull. Math. Biol. 58 (1996) 43–63; C. Ciliberto,
F. Capuani and J. J. Tyson, *Modeling networks of coupled enzymatic reactions using the total
quasi-steady state approximation*, PLoS Comput. Biol. 3(3) (2007), e45, Eqs. (1)–(2).
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace WantedExt.Biology.TotalSubstrateWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- The total substrate concentration `s̄ = s + c`. -/
def totalSubstrate (s c : ℝ) : ℝ :=
  s + c

/-- The mass-action rate of the total substrate, `s̄' = -k₂ c`. -/
def totalSubstrateRate (k₂ c : ℝ) : ℝ :=
  -k₂ * c

/-- The mass-action rate of the complex in total-substrate coordinates,
`c' = k₁ ((e₀ - c) (s̄ - c) - K_M c)`. -/
def totalComplexRate (k₁ e₀ KM sbar c : ℝ) : ℝ :=
  k₁ * ((e₀ - c) * (sbar - c) - KM * c)

/-- The total QSSA complex concentration
`c_tQSS(s̄) = (e₀ + K_M + s̄ - √((e₀ + K_M + s̄)² - 4 e₀ s̄)) / 2`. -/
noncomputable def tqssComplex (e₀ KM sbar : ℝ) : ℝ :=
  ((e₀ + KM + sbar) - Real.sqrt ((e₀ + KM + sbar) ^ 2 - 4 * e₀ * sbar)) / 2

/-- The right-hand side of the total QSSA reduced substrate ODE, `s̄' = -k₂ c_tQSS(s̄)`. -/
noncomputable def tqssRate (k₂ e₀ KM sbar : ℝ) : ℝ :=
  -k₂ * tqssComplex e₀ KM sbar

/-- **Total-substrate reformulation and total QSSA** (Borghans–de Boer–Segel; Ciliberto et
al., Eqs. (1)–(2)): for `k₁, k₂ > 0`, `kb ≥ 0`, `e₀ > 0` with `K_M = (kb + k₂)/k₁`, every
`IsSolution` with `e + c = e₀` satisfies the transformed rates `s̄' = -k₂ c`,
`c' = k₁ ((e₀ - c)(s̄ - c) - K_M c)`; the complex nullcline is the quadratic
`c² - (e₀ + K_M + s̄) c + e₀ s̄ = 0`; for `s̄ ≥ 0` the discriminant is nonnegative and
`tqssComplex` is its lower root; on `c = c_tQSS(s̄)` the substrate rate is the reduced rate
`s̄' = -k₂ c_tQSS(s̄)`.

Source: Ciliberto, Capuani and Tyson (2007), Eqs. (1)–(2), after Borghans, de Boer and Segel
(1996). -/
public theorem_wanted transform_tqss (k₁ kb k₂ e₀ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hkb : 0 ≤ kb) (he₀ : 0 < e₀) :
    (∀ s c e p t, IsSolution k₁ kb k₂ s c e p → 0 ≤ t → e t + c t = e₀ →
      HasDerivAt (fun t ↦ totalSubstrate (s t) (c t)) (totalSubstrateRate k₂ (c t)) t ∧
      HasDerivAt c (totalComplexRate k₁ e₀ (michaelisConstant k₁ kb k₂)
        (totalSubstrate (s t) (c t)) (c t)) t) ∧
    (∀ sbar c, totalComplexRate k₁ e₀ (michaelisConstant k₁ kb k₂) sbar c = 0 ↔
      c ^ 2 - (e₀ + michaelisConstant k₁ kb k₂ + sbar) * c + e₀ * sbar = 0) ∧
    (∀ sbar, 0 ≤ sbar →
      0 ≤ (e₀ + michaelisConstant k₁ kb k₂ + sbar) ^ 2 - 4 * e₀ * sbar ∧
      (tqssComplex e₀ (michaelisConstant k₁ kb k₂) sbar) ^ 2 -
        (e₀ + michaelisConstant k₁ kb k₂ + sbar) *
          tqssComplex e₀ (michaelisConstant k₁ kb k₂) sbar +
        e₀ * sbar = 0 ∧
      ∀ c, c ^ 2 - (e₀ + michaelisConstant k₁ kb k₂ + sbar) * c + e₀ * sbar = 0 →
        tqssComplex e₀ (michaelisConstant k₁ kb k₂) sbar ≤ c) ∧
    ∀ s c e p t, IsSolution k₁ kb k₂ s c e p → 0 ≤ t → e t + c t = e₀ →
      c t = tqssComplex e₀ (michaelisConstant k₁ kb k₂) (totalSubstrate (s t) (c t)) →
      HasDerivAt (fun t ↦ totalSubstrate (s t) (c t))
        (tqssRate k₂ e₀ (michaelisConstant k₁ kb k₂) (totalSubstrate (s t) (c t))) t

end WantedExt.Biology.TotalSubstrateWanted
