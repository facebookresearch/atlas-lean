/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.ConstantInputRelaxation

namespace WantedExt.Physics

open MathlibExt.Biology.Biophysics.CompartmentKinetics (amount steadyAmount halfLife)

/-- **Decay and recovery under constant supply.** A product supplied at a constant rate `q ≥ 0` and
decaying at rate `k > 0` has equilibrium amount `Ninf = q / k`. After removing `a ≥ 0` and retaining
`r ≥ 0`, the existing constant-input relaxation functions with inputs zero and `q` are the unique
differentiable solutions on all real times, with values `a * exp (-k * t)` and
`Ninf + (r - Ninf) * exp (-k * t)`.

Write `Ns` for the removed amount and `Nr` for the retained amount. For `t₁ ≤ t₂`, put
`G = Nr t₂ - Nr t₁` and `L = Ns t₁ - Ns t₂`. Then `a * G = (Ninf - r) * L`. If `a > 0` and
`r < Ninf`, `G / (Ninf - r)` and `L / a` both equal `exp (-k * t₁) - exp (-k * t₂)`. Both equal one
half on `[0, halfLife k]`, where `halfLife k = log 2 / k`. If `a + r = Ninf`, total amount is `Ninf`
and total activity, with each activity defined as `k` times amount, is `q` at every real time.

Historical references for the model, not proofs cited for the full statement above:

Source: E. Rutherford and F. Soddy, "The cause and nature of radioactivity. Part I" (1902), §IV, pp.
379–382, Eqs. (1)–(2), https://doi.org/10.1080/14786440209462856.

Source: E. Rutherford and F. Soddy, "Radioactive change" (1903), §5, pp. 581–583,
https://doi.org/10.1080/14786440309462960.

Source: E. Rutherford, "A radio-active substance emitted from thorium compounds" (1900), pp. 1–14,
https://doi.org/10.1080/14786440009463821. -/
public theorem_wanted decayRecovery_constantSupply {q k a r : ℝ}
    (hq : 0 ≤ q) (hk : 0 < k) (ha : 0 ≤ a) (hr : 0 ≤ r) :
    let Ninf := steadyAmount k q
    let Ns := amount k 0 a
    let Nr := amount k q r
    (Ns 0 = a ∧ Nr 0 = r ∧
      ∀ t : ℝ, HasDerivAt Ns (-k * Ns t) t ∧ HasDerivAt Nr (q - k * Nr t) t) ∧
    (∀ S : ℝ → ℝ, S 0 = a → (∀ t : ℝ, HasDerivAt S (-k * S t) t) → S = Ns) ∧
    (∀ R : ℝ → ℝ, R 0 = r → (∀ t : ℝ, HasDerivAt R (q - k * R t) t) → R = Nr) ∧
    (∀ t : ℝ, Ns t = a * Real.exp (-k * t) ∧
      Nr t = Ninf + (r - Ninf) * Real.exp (-k * t)) ∧
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
      a * (Nr t₂ - Nr t₁) = (Ninf - r) * (Ns t₁ - Ns t₂)) ∧
    (0 < a → r < Ninf →
      (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        (Nr t₂ - Nr t₁) / (Ninf - r) = Real.exp (-k * t₁) - Real.exp (-k * t₂) ∧
        (Ns t₁ - Ns t₂) / a = Real.exp (-k * t₁) - Real.exp (-k * t₂)) ∧
      (Nr (halfLife k) - Nr 0) / (Ninf - r) = (1 / 2 : ℝ) ∧
      (Ns 0 - Ns (halfLife k)) / a = (1 / 2 : ℝ)) ∧
    (a + r = Ninf → ∀ t : ℝ,
      Ns t + Nr t = Ninf ∧ k * Ns t + k * Nr t = q)

end WantedExt.Physics
