/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.TuringPatterns

@[expose] public section

namespace WantedExt.Biology.GeometricStripeToSpotWanted

open MathlibExt.Biology.Dynamics.TuringPatterns

noncomputable def rectangularNeumannWavenumberSq (Lx Ly : ℝ) (n m : ℕ) : ℝ :=
  (neumannWavenumber Lx n) ^ 2 + (neumannWavenumber Ly m) ^ 2

noncomputable def rectangularNeumannMode (Lx Ly : ℝ) (n m : ℕ) (x y : ℝ) : ℝ :=
  Real.cos (neumannWavenumber Lx n * x) * Real.cos (neumannWavenumber Ly m * y)

/-- **Murray geometric stripe-versus-spot constraint.** On the rectangle
`[0, Lx] × [0, Ly]`, with `Lx, Ly > 0` and homogeneous Neumann boundary conditions,
the spatial factors are `cos (n π x / Lx) cos (m π y / Ly)`, for `n, m : ℕ`.
Their squared wavenumbers are
`q(n,m) = rectangularNeumannWavenumberSq Lx Ly n m = π² (n²/Lx² + m²/Ly²)`.
For `0 < kminus < kplus`, instability means `q(n,m) ∈ (kminus², kplus²)`.

If `Ly ≤ π/kplus`, every mode with `m ≥ 1` satisfies
`q(n,m) ≥ π²/Ly² ≥ kplus²` and is outside the open band. Consequently every
unstable mode has `m = 0`, and its spatial factor equals `cos (n π x / Lx)`
throughout the rectangle, independently of `y`. The equality case is included.

If an unstable mode has `n, m ≥ 1`, then the fundamental mixed mode satisfies
`q(1,1) < kplus²`, and `1/Lx² + 1/Ly² < kplus²/π²`. This is a necessary
condition for a mixed unstable mode; it does not assert nonlinear pattern selection.

Sources: J. D. Murray, "A Pre-pattern formation mechanism for animal coat markings",
Journal of Theoretical Biology 88(1) (1981), 161–199, §§3–4,
https://doi.org/10.1016/0022-5193(81)90334-9; J. D. Murray,
Mathematical Biology II: Spatial Models and Biomedical Applications, 3rd ed.,
Springer (2003), Ch. 3, §3.2, https://doi.org/10.1007/b98869. -/
theorem_wanted geometric_stripe_to_spot_constraint (Lx Ly kminus kplus : ℝ)
    (hLx : 0 < Lx) (hLy : 0 < Ly) (hlo : 0 < kminus) (hlt : kminus < kplus) :
    (Ly ≤ Real.pi / kplus →
      (∀ n m : ℕ, 1 ≤ m →
        Real.pi ^ 2 / Ly ^ 2 ≤ rectangularNeumannWavenumberSq Lx Ly n m ∧
        kplus ^ 2 ≤ Real.pi ^ 2 / Ly ^ 2 ∧
        rectangularNeumannWavenumberSq Lx Ly n m ∉ Set.Ioo (kminus ^ 2) (kplus ^ 2)) ∧
      (∀ n m : ℕ,
        rectangularNeumannWavenumberSq Lx Ly n m ∈ Set.Ioo (kminus ^ 2) (kplus ^ 2) →
        m = 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) Lx, ∀ y ∈ Set.Icc (0 : ℝ) Ly,
          rectangularNeumannMode Lx Ly n m x y = Real.cos (neumannWavenumber Lx n * x))) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
      rectangularNeumannWavenumberSq Lx Ly n m ∈ Set.Ioo (kminus ^ 2) (kplus ^ 2) →
      rectangularNeumannWavenumberSq Lx Ly 1 1 < kplus ^ 2 ∧
      1 / Lx ^ 2 + 1 / Ly ^ 2 < kplus ^ 2 / Real.pi ^ 2)

end WantedExt.Biology.GeometricStripeToSpotWanted
