/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.FiniteDurationLockdown

/-!
# Optimal onset of a fixed-duration lockdown in the SIR model

The controlled SIR system `S' = -u(t) β S I`, `I' = u(t) β S I - γ I`, its lockdown inputs
`U_{α,T,T+D}`, the bang-bang inputs `u_{T,T+D}`, the switching function `ψ` and the optimal final
susceptible fraction `S*_∞` are defined, with the first-integral identities they rest on, in
`Domains.Biology.Epidemiology.FiniteDurationLockdown`. The statement below collects Theorems 1
and 2 of P.-A. Bliman and M. Duprez, *How best can finite-time social distancing reduce epidemic
final size?*, Journal of Theoretical Biology 511 (2021) 110557, doi:10.1016/j.jtbi.2020.110557
(open access as PMC7833531).

The characterization of the optimal onset by the sign of `ψ` is stated for partial lockdowns,
`0 < α < 1`, as in Step 3 of Section 4.4 of the source. For complete lockdown, `α = 0`, the
switching function vanishes for every onset (in the proved module,
`IsSolution.switchingFunction_eq_zero_of_complete_lockdown`), and the onset is characterized as
in Step 4 of Section 4.4: it is the time at which the uncontrolled trajectory reaches
`S = S_herd` when `S₀ > S_herd`, and `0` when `S₀ ≤ S_herd`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.FiniteDurationLockdownWanted

open Domains.Biology.Epidemiology.FiniteDurationLockdown
open Set Filter MeasureTheory
open scoped Topology

/-- **Optimal onset of a fixed-duration lockdown in the SIR model** (Bliman–Duprez 2021,
Theorems 1 and 2). Let `γ > 0` and `R₀ = β / γ > 1`, and let `S_herd = γ / β`
(`herdImmunity β γ`). For a maximal lockdown intensity `α ∈ [0, 1)` and a duration `D > 0`,
`U_{α,T,T+D}` (`lockdownInputs α T (T + D)`) is the set of measurable inputs with
`α ≤ u ≤ 1` on `[T, T + D]` and `u = 1` elsewhere, and `u_{T,T+D}` (`bangBang α T (T + D)`) is
the input equal to `α` on `[T, T + D)` and to `1` elsewhere. Solutions of the controlled SIR
system `S' = -u β S I`, `I' = u β S I - γ I` are taken in the sense of `IsSolution`. Then:

1. (Theorem 1) Let `0 < S₀`, `0 < I₀`, `S₀ + I₀ ≤ 1`, and for every onset `T ≥ 0` let
   `(S_T, I_T)` (`ST T`, `IT T`) be a solution under `u_{T,T+D}` with `S_T(0) = S₀` and
   `I_T(0) = I₀`; let
   `ψ(T) = 1 - I_T(T+D)/I_T(T) + (α - 1) γ ∫_T^{T+D} I_T(T+D)/I_T(t) dt`
   (`switchingFunction γ α D (IT T) T`). There is an onset `T* ≥ 0` such that:
   the optimal value `S*_∞ = sup_{T ≥ 0} sup_{u ∈ U_{α,T,T+D}} S_∞(u)`
   (`optimalFinalSusceptible β γ α D S₀ I₀`) is the greatest attainable limit of `S` and the
   bang-bang input `u_{T*,T*+D}` attains it (`IsOptimalOnset`); for every onset `T ≥ 0`, every
   `u ∈ U_{α,T,T+D}` and every solution `(S, I)` under `u` with `S(0) = S₀` and `I(0) = I₀`,
   `S(t)` converges, and if its limit is `S*_∞` then `u = u_{T*,T*+D}` almost everywhere on
   `[0, ∞)`; if `0 < α`, then `T* = 0` when `ψ(0) ≥ 0`, while when `ψ(0) < 0`, `T* > 0` is the
   unique root of `ψ`, with `ψ < 0` on `(0, T*)` and `ψ > 0` on `(T*, ∞)`, and `T* > 0` implies
   `S_{T*}(T*) > S_herd` (partial lockdown begins before the epidemic peak); if `α = 0`, then
   `T* = 0` when `S₀ ≤ S_herd`, while when `S₀ > S_herd`, `T* > 0` and `S_{T*}(T*) = S_herd`
   (complete lockdown begins exactly at the epidemic peak).
2. (Theorem 1, last claim) For `S_herd < S₀ < 1`, the optimal onset tends to `+∞` as the
   initial infectious fraction vanishes: for every `M`, for all sufficiently small `I₀ > 0`,
   every optimal onset `T` from `(S₀, I₀)` (`IsOptimalOnset β γ α D S₀ I₀ T`) satisfies
   `T > M`.
3. (Theorem 2) For `0 < S₀`, `0 < I₀` and `S₀ + I₀ ≤ 1`, the optimal value
   `S*_∞(α, D)` is strictly increasing in `D ∈ (0, ∞)` for every `α ∈ [0, 1)`, and strictly
   decreasing in `α ∈ [0, 1)` for every `D > 0`.

Maximizing the limit `S_∞` of the susceptible fraction minimizes the attack ratio
`S₀ - S_∞`, the fraction of the population infected during the outbreak.

Source: P.-A. Bliman and M. Duprez, "How best can finite-time social distancing reduce epidemic
final size?", Journal of Theoretical Biology 511 (2021) 110557, Section 2, Eqs. (1)–(6),
Theorems 1 and 2, and Section 4.4, Steps 3 and 4 (open access as PMC7833531). -/
theorem_wanted optimal_onset_of_fixed_duration_lockdown {β γ : ℝ} (hγ : 0 < γ)
    (hR₀ : 1 < β / γ) :
    (∀ α D S₀ I₀ : ℝ, 0 ≤ α → α < 1 → 0 < D → 0 < S₀ → 0 < I₀ → S₀ + I₀ ≤ 1 →
      ∀ ST IT : ℝ → ℝ → ℝ, (∀ T, 0 ≤ T →
        IsSolution β γ (bangBang α T (T + D)) (ST T) (IT T) ∧ ST T 0 = S₀ ∧ IT T 0 = I₀) →
      ∃ Tstar : ℝ, IsOptimalOnset β γ α D S₀ I₀ Tstar ∧
        IsGreatest (finalSusceptibles β γ α D S₀ I₀) (optimalFinalSusceptible β γ α D S₀ I₀) ∧
        (∀ T, 0 ≤ T → ∀ u ∈ lockdownInputs α T (T + D), ∀ S I : ℝ → ℝ,
          IsSolution β γ u S I → S 0 = S₀ → I 0 = I₀ → ∃ L, Tendsto S atTop (𝓝 L) ∧
            (L = optimalFinalSusceptible β γ α D S₀ I₀ →
              u =ᵐ[volume.restrict (Ici 0)] bangBang α Tstar (Tstar + D))) ∧
        (0 < α →
          (0 ≤ switchingFunction γ α D (IT 0) 0 → Tstar = 0) ∧
          (switchingFunction γ α D (IT 0) 0 < 0 → 0 < Tstar ∧
            switchingFunction γ α D (IT Tstar) Tstar = 0 ∧
            (∀ T ∈ Ioo 0 Tstar, switchingFunction γ α D (IT T) T < 0) ∧
            ∀ T, Tstar < T → 0 < switchingFunction γ α D (IT T) T) ∧
          (0 < Tstar → herdImmunity β γ < ST Tstar Tstar)) ∧
        (α = 0 →
          (S₀ ≤ herdImmunity β γ → Tstar = 0) ∧
          (herdImmunity β γ < S₀ → 0 < Tstar ∧ ST Tstar Tstar = herdImmunity β γ))) ∧
    (∀ α D S₀ : ℝ, 0 ≤ α → α < 1 → 0 < D → herdImmunity β γ < S₀ → S₀ < 1 → ∀ M : ℝ,
      ∀ᶠ I₀ in 𝓝[>] 0, ∀ T, IsOptimalOnset β γ α D S₀ I₀ T → M < T) ∧
    (∀ S₀ I₀ : ℝ, 0 < S₀ → 0 < I₀ → S₀ + I₀ ≤ 1 →
      (∀ α ∈ Ico (0 : ℝ) 1,
        StrictMonoOn (fun D => optimalFinalSusceptible β γ α D S₀ I₀) (Ioi 0)) ∧
      ∀ D : ℝ, 0 < D →
        StrictAntiOn (fun α => optimalFinalSusceptible β γ α D S₀ I₀) (Ico 0 1))

end WantedExt.Biology.Epidemiology.FiniteDurationLockdownWanted
