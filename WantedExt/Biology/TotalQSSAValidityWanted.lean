/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Defs.Filter

/-!
# Tzafriri's validity parameter of the total QSSA

For the Michaelis–Menten mechanism with rate constants `k₁, k₂ > 0`, `kb ≥ 0` (the source's
`k₋₁`) and Michaelis constant `K_M = (kb + k₂)/k₁` (`michaelisConstant`), total enzyme `e₀` and
total substrate `s_T = s(0) + c(0)`, Ciliberto, Capuani and Tyson write Tzafriri's parameter as
`ε(e₀, s_T) = (k₂ / (2 k₁ s_T)) ((1 - r)^(-1/2) - 1)` with
`r = 4 e₀ s_T / (K_M + e₀ + s_T)²` (`tzafririParameter`), the quantity in Tzafriri's validity
condition `ε ≪ 1` for the total quasi-steady-state approximation (their Eq. (3)). They state
Tzafriri's bound `ε(e₀, s_T) ≤ ε(K_M, 0) = (1/4)(1 + kb/k₂)⁻¹` (their Eq. (4)), where
`ε(K_M, 0)` is the limit of `ε(K_M, s_T)` as `s_T → 0⁺` (`tzafririParameter_le`).

Source: C. Ciliberto, F. Capuani and J. J. Tyson, *Modeling networks of coupled enzymatic
reactions using the total quasi-steady state approximation*, PLoS Comput. Biol. 3(3) (2007),
e45, section "The Total QSSA for Enzyme-Catalyzed Reactions", Eqs. (3)–(4).
-/

@[expose] public section

namespace WantedExt.Biology.TotalQSSAValidityWanted

open Filter Topology
open MathlibExt.Biology.Dynamics.MichaelisMenten (michaelisConstant)

/-- **Tzafriri's parameter of the total QSSA.** For rate constants `k₁`, `kb`, `k₂`, with
Michaelis constant `K_M = (kb + k₂)/k₁`, total enzyme `e₀` and total substrate `s_T`,
$$\varepsilon(e_0, s_T) = \frac{k_2}{2 k_1 s_T}\left(\frac{1}{\sqrt{1 - r}} - 1\right),$$
where $r = 4 e_0 s_T / (K_M + e_0 + s_T)^2$: the quantity in Tzafriri's validity condition
$\varepsilon \ll 1$ for the total quasi-steady-state approximation. It is meaningful for
`k₁, k₂ > 0`, `kb ≥ 0`, `e₀ > 0` and `s_T > 0`, where `0 < 1 - r`.

Source: C. Ciliberto, F. Capuani and J. J. Tyson, *Modeling networks of coupled enzymatic
reactions using the total quasi-steady state approximation*, PLoS Comput. Biol. 3(3) (2007),
e45, section "The Total QSSA for Enzyme-Catalyzed Reactions", Eq. (3). -/
noncomputable def tzafririParameter (k₁ kb k₂ e₀ sT : ℝ) : ℝ :=
  k₂ / (2 * k₁ * sT) *
    ((Real.sqrt (1 - 4 * e₀ * sT / (michaelisConstant k₁ kb k₂ + e₀ + sT) ^ 2))⁻¹ - 1)

/-- **Tzafriri's validity parameter of the total QSSA.** Let `k₁, k₂ > 0` and `kb ≥ 0` be the
rate constants of the Michaelis–Menten mechanism (`kb`, the dissociation rate constant of the
complex, is the source's `k₋₁`), with Michaelis constant `K_M = (kb + k₂)/k₁`, and let
`ε(e₀, s_T)` be Tzafriri's parameter (`tzafririParameter`) for total enzyme `e₀` and total
substrate `s_T`. Then for all `e₀ > 0` and `s_T > 0`,
$$\varepsilon(e_0, s_T) \le \varepsilon(K_M, 0) = \tfrac{1}{4}\left(1 + k_b/k_2\right)^{-1},$$
where $\varepsilon(K_M, 0)$ is the limit of $\varepsilon(K_M, s_T)$ as $s_T \to 0^+$: the
parameter is bounded by a constant that depends on neither the enzyme nor the substrate
concentration.

Source: C. Ciliberto, F. Capuani and J. J. Tyson, *Modeling networks of coupled enzymatic
reactions using the total quasi-steady state approximation*, PLoS Comput. Biol. 3(3) (2007),
e45, section "The Total QSSA for Enzyme-Catalyzed Reactions", Eq. (4), stated there as a
result of Tzafriri. -/
public theorem_wanted tzafririParameter_le {k₁ kb k₂ : ℝ} (hk₁ : 0 < k₁) (hkb : 0 ≤ kb)
    (hk₂ : 0 < k₂) :
    (∀ e₀ sT : ℝ, 0 < e₀ → 0 < sT →
      tzafririParameter k₁ kb k₂ e₀ sT ≤ 1 / 4 * (1 + kb / k₂)⁻¹) ∧
    Tendsto (fun sT => tzafririParameter k₁ kb k₂ (michaelisConstant k₁ kb k₂) sT)
      (𝓝[>] 0) (𝓝 (1 / 4 * (1 + kb / k₂)⁻¹))

end WantedExt.Biology.TotalQSSAValidityWanted
