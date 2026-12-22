/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# The Marcus rate and the inverted region

With a fixed prefactor `A`, reorganization energy `λ` and thermal energy `k_B T`, the Marcus
rate `k(ΔG°) = A exp(-(ΔG° + λ)² / (4 λ k_B T))` rises with the driving force `-ΔG°` up to its
maximum `A` at `-ΔG° = λ` and falls beyond it.

## References

* A. Tokmakoff, *Time-Dependent Quantum Mechanics and Spectroscopy*, Chemistry LibreTexts
  edition, §19.4, Eq. 19.4.6.
* I. Bertini, H. B. Gray, S. J. Lippard and J. S. Valentine, *Bioinorganic Chemistry*,
  Chemistry LibreTexts edition, §6.8, Eq. 6.21 and Fig. 6.23.
* R. A. Marcus, *Electron transfer reactions in chemistry: theory and experiment*, Nobel
  Lecture (1992), the discussion of the inverted region after Eq. (5b).
-/

@[expose] public section

namespace WantedExt.Chemistry.MarcusInvertedRegionWanted

open Set

/-- **The Marcus rate and the inverted region.** Let `A > 0`, `λ > 0` (the argument `lam`) and
`k_B T > 0` (the argument `kT`), and let `k(ΔG°) = A exp(-(ΔG° + λ)² / (4 λ k_B T))` be the
electron-transfer rate constant as a function of the standard free energy change, and
`k_drive(D) = k(-D) = A exp(-(λ - D)² / (4 λ k_B T))` the same rate as a function of the
driving force `D = -ΔG°`. Then

* `k_drive` is strictly increasing on `(-∞, λ]` (the normal region);
* `k_drive(λ) = A`, and `k_drive(D) < A` for every `D ≠ λ` (activationless transfer at `D = λ`);
* `k_drive` is strictly decreasing on `[λ, ∞)` (the inverted region);
* `k(-λ + s) = k(-λ - s)` and `k_drive(λ + s) = k_drive(λ - s)` for every real `s`;
* `ln k(ΔG°) = ln A - (ΔG° + λ)² / (4 λ k_B T)` for every real `ΔG°`.

Sources: Tokmakoff, §19.4, Eq. 19.4.6 and the discussion of the maximum at `-ΔG° = λ`;
Bertini, Gray, Lippard and Valentine, §6.8, Eq. 6.21 and Fig. 6.23. -/
public theorem_wanted marcus_inverted_region {A lam kT : ℝ} (hA : 0 < A) (hlam : 0 < lam)
    (hkT : 0 < kT) :
    let k : ℝ → ℝ := fun ΔG => A * Real.exp (-(ΔG + lam) ^ 2 / (4 * lam * kT))
    let kDrive : ℝ → ℝ := fun D => k (-D)
    StrictMonoOn kDrive (Iic lam) ∧
    kDrive lam = A ∧ (∀ D : ℝ, D ≠ lam → kDrive D < A) ∧
    StrictAntiOn kDrive (Ici lam) ∧
    (∀ s : ℝ, k (-lam + s) = k (-lam - s)) ∧ (∀ s : ℝ, kDrive (lam + s) = kDrive (lam - s)) ∧
    ∀ ΔG : ℝ, Real.log (k ΔG) = Real.log A - (ΔG + lam) ^ 2 / (4 * lam * kT)

end WantedExt.Chemistry.MarcusInvertedRegionWanted
