/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Topology.Order.Basic
public import PhyslibExt.Chemistry.BohrCircularOrbits

open Asymptotics Filter Topology

namespace WantedExt.Physics

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

/-- Correspondence limit of Bohr transition frequencies. For positive real Rydberg energy
`R` and Planck constant `h`, put `E n = hydrogenEnergy 1 R n = -R / n²` and
`f n = 2 * R / (h * n³)`, with positive principal indices `n : ℕ+`. For natural
`k` with `1 ≤ k < n`, the emitted frequency is `ν n k = (E n - E (n-k)) / h`.
The total function `ν` is extended by zero when `k ≥ n`.

1. `ν n k = (R / h) * k * (2*n-k) / (n² * (n-k)²)`.
2. `ν n k / (k * f n) = n * (2*n-k) / (2 * (n-k)²) > 1`. For each fixed
   positive natural `k`, this ratio tends to `1` along `atTop` on `ℕ+`, and its
   difference from `1 + 3*k/(2*n)` is `O(n⁻²)`.
3. For `n ≥ 2`, `f n < ν n 1 < f (n-1)`.
4. For `c > 0`, consider any family of positive-radius, positive-speed circular
   Coulomb orbits of mass `m > 0` and coupling `q > 0`, satisfying
   `m * v n² / r n = q / r n²` and the modified rule
   `-(m * v n² / 2 - q / r n) = c * n * h * (v n / (2 * π * r n))`.
   With `R = m * q² / (2 * (h / (2 * π))²)` and `R_c = R / (4*c²)`, their
   energies are `hydrogenEnergy 1 R_c n = -R_c / n²`, and their orbital frequencies
   are `f_c n = R_c / (c * h * n³)`. For their energy-difference frequencies,
   `ν_c n 1 / f_c n → 2*c`; this ratio tends to `1` exactly when `c = 1/2`.

The circular-orbit conventions are those of `PhyslibExt.Physics.bohr_circular_orbits`.
Emission is modeled as the energy difference divided by `h`.

Source: N. Bohr, "On the constitution of atoms and molecules", Philosophical Magazine,
Series 6, 26 (1913), Part I, §3, pp. 12–14, https://doi.org/10.1080/14786441308634955,
for large-index correspondence and the choice of the factor one half. The strict finite-index
bounds and the explicit first-order remainder are algebraic refinements of the model;
they are not attributed here to that passage.

Source: `QuantumMechanics.HydrogenAtom.transitionFrequency_eq`,
https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/QuantumMechanics/Hydrogen/Rydberg.lean#L274,
for the Rydberg transition-frequency identity, not the asymptotic or modified-orbit claims. -/
public theorem_wanted bohr_transition_correspondence {R h : ℝ} (hR : 0 < R) (hh : 0 < h) :
    let N : ℕ+ → ℝ := fun n => ((n : ℕ) : ℝ)
    let E : ℕ+ → ℝ := hydrogenEnergy 1 R
    let f : ℕ+ → ℝ := fun n => 2 * R / (h * N n ^ 3)
    let ν : ℕ+ → ℕ → ℝ := fun n k =>
      if hk : k < (n : ℕ) then
        (E n - E ⟨(n : ℕ) - k, Nat.sub_pos_of_lt hk⟩) / h
      else 0
    (∀ (n : ℕ+) (k : ℕ) (hk : 1 ≤ k) (hkn : k < (n : ℕ)),
      ν n k = R / h * ((k : ℝ) * (2 * N n - k)) /
        (N n ^ 2 * (N n - k) ^ 2)) ∧
    ((∀ (n : ℕ+) (k : ℕ) (hk : 1 ≤ k) (hkn : k < (n : ℕ)),
      ν n k / ((k : ℝ) * f n) = N n * (2 * N n - k) / (2 * (N n - k) ^ 2) ∧
      1 < ν n k / ((k : ℝ) * f n)) ∧
      ∀ (k : ℕ) (hk : 1 ≤ k),
        Tendsto (fun n : ℕ+ => ν n k / ((k : ℝ) * f n)) atTop (𝓝 1) ∧
        ((fun n : ℕ+ => ν n k / ((k : ℝ) * f n) - 1 - 3 * k / (2 * N n))
          =O[atTop] fun n : ℕ+ => 1 / N n ^ 2)) ∧
    (∀ (n : ℕ+) (hn : 2 ≤ (n : ℕ)),
      f n < ν n 1 ∧
        ν n 1 < f ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hn)⟩) ∧
    (∀ (c m q : ℝ) (hc : 0 < c) (hm : 0 < m) (hq : 0 < q)
      (hmodel : R = m * q ^ 2 / (2 * (h / (2 * Real.pi)) ^ 2))
      (r v : ℕ+ → ℝ)
      (horbits : ∀ n : ℕ+,
        0 < r n ∧ 0 < v n ∧ m * v n ^ 2 / r n = q / r n ^ 2)
      (hrule : ∀ n : ℕ+, -(m * v n ^ 2 / 2 - q / r n) =
        c * N n * h * (v n / (2 * Real.pi * r n))),
        let R_c : ℝ := R / (4 * c ^ 2)
        let E_c : ℕ+ → ℝ := fun n => m * v n ^ 2 / 2 - q / r n
        let f_c : ℕ+ → ℝ := fun n => v n / (2 * Real.pi * r n)
        let ν_c : ℕ+ → ℕ → ℝ := fun n k =>
          if hk : k < (n : ℕ) then
            (E_c n - E_c ⟨(n : ℕ) - k, Nat.sub_pos_of_lt hk⟩) / h
          else 0
        (∀ n : ℕ+, E_c n = hydrogenEnergy 1 R_c n ∧
          f_c n = R_c / (c * h * N n ^ 3)) ∧
        Tendsto (fun n : ℕ+ => ν_c n 1 / f_c n) atTop (𝓝 (2 * c)) ∧
        (Tendsto (fun n : ℕ+ => ν_c n 1 / f_c n) atTop (𝓝 1) ↔ c = 1 / 2))

end WantedExt.Physics
