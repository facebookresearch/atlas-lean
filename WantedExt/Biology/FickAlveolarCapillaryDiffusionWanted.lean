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
public import Mathlib.Data.Set.Function
public import Mathlib.Order.Interval.Set.Basic
public import WantedExt.Biology.BloodOxygenContentWanted

/-! # Fick alveolar–capillary diffusion model -/

@[expose] public section

namespace WantedExt.Biology.FickAlveolarCapillaryDiffusionWanted

open Set

/-- A content profile `C` solves the Fick alveolar–capillary diffusion model (Bohr integration
equation) with blood flow `Q`, diffusing capacity `DL`, alveolar partial pressure `PA`,
mixed-venous entry content `Cv`, pressure domain `s`, dissociation law `Φ` and a function `Ψ`
used as its inverse when `C` maps `[0, 1]` into `Φ '' s`, `C 0 = Cv`, and at every
`x ∈ [0, 1]` the function `C` has derivative `DL * (PA - Ψ (C x)) / Q` within `[0, 1]`
(one-sided at the endpoints), where `a / 0 = 0`, so the derivative is `0` when `Q = 0`. No
relation between `Ψ` and `Φ` and no sign condition is assumed. -/
def IsFickCapillarySolution (Q DL PA Cv : ℝ) (s : Set ℝ) (Φ Ψ C : ℝ → ℝ) : Prop :=
  MapsTo C (Icc 0 1) (Φ '' s) ∧ C 0 = Cv ∧
    ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt C (DL * (PA - Ψ (C x)) / Q) (Icc 0 1) x

/-- **Flux form of the Fick capillary model and its Henry's-law reduction.**
The Fick alveolar–capillary diffusion model (Bohr integration equation) for
constant pulmonary blood flow `Q > 0`, constant alveolar partial pressure `PA > 0`,
and uniform membrane diffusing capacity `DL > 0` is
`Q * C'(x) = DL * (PA - Ψ (C x))`, with `C(0) = Cv`, on normalized axial distance
`x ∈ [0, 1]` from venous entry `0` to arterial exit `1`. The mixed-venous content
`Cv ≥ 0` corresponds to tension `Pv < PA` through `Cv = Φ Pv`.

The strictly increasing C¹ dissociation law `Φ` is stated on an explicit pressure
domain `s` containing `Pv` and `PA`. The condition `LeftInvOn Ψ Φ s` makes `Ψ` its
inverse on `Φ '' s`; admissible content profiles take values in this image.
No differentiability of the inverse is required. The first equivalence states the
flux form of the model, with an actual derivative within `[0, 1]` at every point.

For physically dissolved inert gas, or a linearized uptake regime, Henry's law
`Φ p = β * p` on `s`, with constant blood solubility `β > 0`, gives exactly the
pressure equation `β * Q * P'(x) = DL * (PA - P x)` and `P(0) = Pv`, for pressure
profiles taking values in `s`. This is a characterization of the model and its
linear refinement; it asserts no existence or uniqueness of solutions.

Sources: J. Piiper and P. Scheid, "Model for capillary-alveolar equilibration with
special reference to O₂ uptake in hypoxia", Respiration Physiology 46(3) (1981),
193–208, Section 2, https://doi.org/10.1016/0034-5687(81)90121-3;
J. B. West, Respiratory Physiology: The Essentials, 9th ed., Lippincott Williams
& Wilkins (2012), Chapter 3. -/
public theorem_wanted fick_alveolar_capillary_diffusion_model
    (Q DL PA Cv Pv : ℝ) (s : Set ℝ) (Φ Ψ : ℝ → ℝ)
    (hQ : 0 < Q) (hDL : 0 < DL) (hPA : 0 < PA)
    (hCv : 0 ≤ Cv) (hPv : Pv < PA)
    (hPv_mem : Pv ∈ s) (hPA_mem : PA ∈ s) (hCv_eq : Cv = Φ Pv)
    (hΦ_mono : StrictMonoOn Φ s) (hΦ_smooth : ContDiffOn ℝ 1 Φ s)
    (hInv : LeftInvOn Ψ Φ s) :
    (∀ C : ℝ → ℝ,
      IsFickCapillarySolution Q DL PA Cv s Φ Ψ C ↔
        MapsTo C (Icc 0 1) (Φ '' s) ∧ C 0 = Cv ∧
          ∀ x ∈ Icc (0 : ℝ) 1, ∃ c' : ℝ,
            HasDerivWithinAt C c' (Icc 0 1) x ∧
              Q * c' = DL * (PA - Ψ (C x))) ∧
    (∀ β : ℝ, 0 < β → (∀ p ∈ s, Φ p = β * p) →
      ∀ P : ℝ → ℝ, MapsTo P (Icc 0 1) s →
        (IsFickCapillarySolution Q DL PA Cv s Φ Ψ (fun x => β * P x) ↔
          P 0 = Pv ∧ ∀ x ∈ Icc (0 : ℝ) 1, ∃ p' : ℝ,
            HasDerivWithinAt P p' (Icc 0 1) x ∧
              β * Q * p' = DL * (PA - P x)))

end WantedExt.Biology.FickAlveolarCapillaryDiffusionWanted
