/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TuringPatterns
public import Mathlib.Data.Set.Card

/-!
# Critical domain size and unstable Neumann mode count

On a one-dimensional domain `[0, L]` with homogeneous Neumann boundary conditions, the
non-constant Neumann modes are `cos (n π x / L)` with `n ≥ 1`, of squared wavenumber
`(n π / L)²` (`MathlibExt.Biology.Dynamics.TuringPatterns.neumannWavenumber`). When the
continuous Turing instability band is the open interval `(k₋², k₊²)` with `0 < k₋ < k₊`,
the count of unstable non-constant Neumann modes is the number of `n ≥ 1` with
`k₋² < (n π / L)² < k₊²`. No mode fits when `L ≤ π / k₊`; at least one fits once
`L > π / (k₊ - k₋)`; and the count grows like `(k₊ - k₋) L / π`.
-/

@[expose] public section

namespace WantedExt.Biology.CriticalDomainSizeWanted

open MathlibExt.Biology.Dynamics.TuringPatterns

/-- The count `N(L)` of unstable non-constant Neumann modes on `[0, L]`: the number of
`n ≥ 1` whose squared Neumann wavenumber `(n π / L)²` lies in the open instability band
`(k₋², k₊²)`. -/
noncomputable def unstableNeumannModeCount (kminus kplus L : ℝ) : ℕ :=
  {n : ℕ | 1 ≤ n ∧ kminus ^ 2 < (neumannWavenumber L n) ^ 2 ∧
    (neumannWavenumber L n) ^ 2 < kplus ^ 2}.ncard

/-- **Murray 1D critical domain size and mode count** (Murray 2003, ch. 2, §§2.4–2.5).
Consider a two-component reaction–diffusion system on `[0, L]` (`L > 0`) with homogeneous
Neumann boundary conditions, linearized spatial eigenvalues `(n π / L)²` (`n ≥ 1`, via
`neumannWavenumber`), and continuous Turing instability band the open interval `(k₋², k₊²)`
with `0 < k₋ < k₊`. Let `N(L) = unstableNeumannModeCount k₋ k₊ L` be the count of unstable
non-constant Neumann modes. Since `k₋ < n π / L < k₊ ↔ k₋ L / π < n < k₊ L / π`, `N(L)` is
the number of positive integers in the open interval `(k₋ L / π, k₊ L / π)`, and:

1. *Minimum domain length:* for every `L ∈ (0, π / k₊]`, `N(L) = 0`.
2. *Exact mode-count bounds:* for every `L > 0`,
   `(k₊ - k₋) / π * L - 1 ≤ N(L) ≤ (k₊ - k₋) / π * L + 1`.
3. *Guaranteed patterning and asymptotic growth:* whenever `L > π / (k₊ - k₋)`, `N(L) ≥ 1`;
   moreover `N(L) / L → (k₊ - k₋) / π` as `L → ∞`.

Source: J. D. Murray, *Mathematical Biology II: Spatial Models and Biomedical
Applications*, 3rd ed., Springer (2003), Ch. 2, §§2.4–2.5,
https://doi.org/10.1007/b98869. -/
public theorem_wanted critical_domain_size_neumann_mode_count {kminus kplus : ℝ}
    (hlo : 0 < kminus) (hlt : kminus < kplus) :
    (∀ L : ℝ, 0 < L → L ≤ Real.pi / kplus →
      unstableNeumannModeCount kminus kplus L = 0) ∧
    (∀ L : ℝ, 0 < L →
      (kplus - kminus) / Real.pi * L - 1 ≤ (unstableNeumannModeCount kminus kplus L : ℝ) ∧
      (unstableNeumannModeCount kminus kplus L : ℝ) ≤ (kplus - kminus) / Real.pi * L + 1) ∧
    (∀ L : ℝ, Real.pi / (kplus - kminus) < L →
      1 ≤ unstableNeumannModeCount kminus kplus L) ∧
    Filter.Tendsto (fun L : ℝ => (unstableNeumannModeCount kminus kplus L : ℝ) / L)
      Filter.atTop (nhds ((kplus - kminus) / Real.pi))

end WantedExt.Biology.CriticalDomainSizeWanted
