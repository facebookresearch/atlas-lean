/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import WantedExt.Biology.FickAlveolarCapillaryDiffusionWanted

/-! # Perfusion-versus-diffusion limitation criterion -/

@[expose] public section

namespace WantedExt.Biology.PerfusionDiffusionLimitationWanted

open Set

/-- **Piiper–Scheid equilibration law (perfusion-versus-diffusion limitation criterion).**
In the linear-solubility specialization (`C = β * P`, `β > 0`) of the Fick
alveolar–capillary diffusion model with blood flow `Q > 0`, diffusing capacity `DL > 0`,
alveolar pressure `PA > 0` and mixed-venous pressure `Pv` with `PA > Pv ≥ 0`, write
`Y = DL / (β * Q) > 0` for the dimensionless diffusion–perfusion conductance ratio.
On normalized axial distance `x ∈ [0, 1]`, the unique pressure profile `P` with
`IsFickCapillarySolution Q DL PA Cv s Φ Ψ (fun x => β * P x)` and `MapsTo P (Icc 0 1) s`
is `P x = PA - (PA - Pv) * Real.exp (-Y * x)`; hence the fractional end-capillary
disequilibrium is `(PA - P 1) / (PA - Pv) = Real.exp (-Y)` and total uptake is
`Q * β * (P 1 - Pv) = β * Q * (PA - Pv) * (1 - Real.exp (-Y))`. For fixed `PA - Pv > 0`,
`1 - Real.exp (-Y) → 1` as `Y → ∞` (perfusion-limited, proportional to `Q`) and
`(1 - Real.exp (-Y)) / Y → 1` as `Y → 0⁺` (diffusion-limited, proportional to `DL`),
with the uptake ratios `(Q * β * (P 1 - Pv)) / (β * Q * (PA - Pv)) = 1 - Real.exp (-Y)`
and `(Q * β * (P 1 - Pv)) / (DL * (PA - Pv)) = (1 - Real.exp (-Y)) / Y`.
We add the explicit domain hypothesis that the equilibration curve stays in `s`
(holds for `s = Set.univ` or `Icc Pv PA ⊆ s`).

Sources: J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with
special reference to O₂ uptake in hypoxia", Respiration Physiology 46(3) (1981),
193–208, Section 2, https://doi.org/10.1016/0034-5687(81)90121-3;
J. Keener and J. Sneyd, Mathematical Physiology II: Systems Physiology, 2nd ed.,
Springer (2009), Chapter 14, https://doi.org/10.1007/978-0-387-79388-7. -/
public theorem_wanted perfusion_diffusion_limitation_criterion
    (Q DL PA Cv Pv β : ℝ) (s : Set ℝ) (Φ Ψ : ℝ → ℝ)
    (hQ : 0 < Q) (hDL : 0 < DL) (hPA : 0 < PA)
    (hCv : 0 ≤ Cv) (hPv : Pv < PA) (hPv_nonneg : 0 ≤ Pv)
    (hPv_mem : Pv ∈ s) (hPA_mem : PA ∈ s) (hCv_eq : Cv = Φ Pv)
    (hΦ_mono : StrictMonoOn Φ s) (hΦ_smooth : ContDiffOn ℝ 1 Φ s)
    (hInv : LeftInvOn Ψ Φ s)
    (hβ : 0 < β) (hΦ_lin : ∀ p ∈ s, Φ p = β * p)
    (hCurve : ∀ x ∈ Icc (0:ℝ) 1, PA - (PA - Pv) * Real.exp (-(DL/(β*Q)) * x) ∈ s) :
    0 < DL/(β*Q) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      (FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) ↔
        ∀ x ∈ Icc (0:ℝ) 1, P x = PA - (PA - Pv) * Real.exp (-(DL/(β*Q)) * x))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) →
        (PA - P 1) / (PA - Pv) = Real.exp (-(DL/(β*Q)))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) →
        Q * β * (P 1 - Pv) = β * Q * (PA - Pv) * (1 - Real.exp (-(DL/(β*Q))))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) →
        (Q * β * (P 1 - Pv)) / (β * Q * (PA - Pv)) = 1 - Real.exp (-(DL/(β*Q)))) ∧
    (∀ P : ℝ → ℝ, MapsTo P (Icc (0:ℝ) 1) s →
      FickAlveolarCapillaryDiffusionWanted.IsFickCapillarySolution
        Q DL PA Cv s Φ Ψ (fun x => β * P x) →
        (Q * β * (P 1 - Pv)) / (DL * (PA - Pv)) =
          (1 - Real.exp (-(DL/(β*Q)))) / (DL/(β*Q))) ∧
    Filter.Tendsto (fun Y => 1 - Real.exp (-Y)) Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun Y => (1 - Real.exp (-Y)) / Y)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)

end WantedExt.Biology.PerfusionDiffusionLimitationWanted
