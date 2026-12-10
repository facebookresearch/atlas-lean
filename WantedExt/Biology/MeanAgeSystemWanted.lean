/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Matrix.Mul

/-! # Mean ages and transit times in nonautonomous compartmental systems -/

@[expose] public section

namespace WantedExt.Biology.MeanAgeSystemWanted

open MeasureTheory Set Matrix

/-- The pool mean ages, computed from the first moments of the age densities. -/
noncomputable def meanAge {d : ℕ} (p : Fin d → ℝ → ℝ → ℝ)
    (x : ℝ → Fin d → ℝ) (t : ℝ) : Fin d → ℝ :=
  fun i => (∫ a in Ioi 0, a * p i a t) / x t i

/-- The coefficient matrix `A(t, z)` of the mean-age equation `ā' = A ā + 1`: the off-diagonal entry
`(i, j)` is `B t i j * z j / z i` and the diagonal entry `(i, i)` is
`(-s t i - ∑ k ≠ i, B t i k * z k) / z i` (division by the receiving pool mass `z i`). -/
noncomputable def meanAgeMatrix {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → Fin d → ℝ) (t : ℝ) (z : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => if i = j then
    (-s t i - ∑ k ∈ Finset.univ.erase i, B t i k * z k) / z i
  else B t i j * z j / z i

/-- The vector field of the joint mass and mean-age system at time `t`:
`(z, v) ↦ (B t z + s t, A(t, z) v + 1)`, where `A(t, z) = meanAgeMatrix B s t z`. -/
noncomputable def compartmentRhs {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ → Fin d → ℝ) (t : ℝ) (z v : Fin d → ℝ) :
    (Fin d → ℝ) × (Fin d → ℝ) :=
  (B t *ᵥ z + s t, meanAgeMatrix B s t z *ᵥ v + fun _ => 1)

/-- The loss rate of pool `j` at time `t`, the rate at which material leaves the system from pool
`j`: minus the `j`-th column sum of `B t`, `-∑ i, B t i j`. -/
noncomputable def lossRate {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (j : Fin d) : ℝ := -∑ i, B t i j

/-- The outgoing age density, before normalisation by the total exit flux. -/
noncomputable def exitDensity {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : Fin d → ℝ → ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∑ j, lossRate B t j * p j a t

/-- Transit time is the mean age of the outgoing age distribution. It has this
interpretation only when the integral in the denominator is positive. -/
noncomputable def transitTime {d : ℕ} (B : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (p : Fin d → ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ a in Ioi 0, a * exitDensity B p a t) / ∫ a in Ioi 0, exitDensity B p a t

/-- **Mean age system of a nonautonomous compartmental system.** For `B(t)` bounded and continuous
on `(t₀, ∞)` with `b_ii(t) < 0`, `b_ij(t) ≥ 0` for `i ≠ j` and column sums `∑ i, b_ij(t) ≤ 0`, and
inputs `s(t) ≥ 0` bounded and continuous on `(t₀, ∞)`, a positive solution `x` of
`x' = B(t) x + s(t)` and its age densities `p_i(·, t) ≥ 0`, integrable with total mass `x_i(t)`,
have the componentwise mean-age ODE and the equivalent matrix ODE. Their joint evolution is a skew
product: its mass component is independent of age, and its age component has a linear homogeneous
part for a prescribed mass trajectory. In particular, differences of age solutions satisfy the
homogeneous linear ODE. The mean of the outgoing age distribution is the loss-flux-weighted mean of
the pool ages.

The McKendrick–von Foerster equation is imposed in its weak age formulation `htransport`,
using compactly supported continuously differentiable probes. The boundary value is
`hboundary`. This formulation accommodates transported initial densities without requiring
classical derivatives across characteristics. `hfirstMoment` explicitly requires the finite
first moments needed for mean ages. The transit-time interpretation is restricted to positive
exit flux; zero exit flux is allowed by the compartment assumptions.

Source: M. Rasmussen et al., "Transit times and mean ages for nonautonomous and autonomous
compartmental systems", Journal of Mathematical Biology 73 (2016), 1379–1398, Sections 3–5,
Definition 1, Eqs. (13)–(16), and Definition 2. https://doi.org/10.1007/s00285-016-0990-8. -/
public theorem_wanted hasDerivAt_meanAge_system (d : ℕ) (t₀ : ℝ)
    (B : ℝ → Matrix (Fin d) (Fin d) ℝ) (s x : ℝ → Fin d → ℝ)
    (p : Fin d → ℝ → ℝ → ℝ)
    (hBcont : ∀ i j, ContinuousOn (fun t => B t i j) (Ioi t₀))
    (hBbdd : ∃ C : ℝ, ∀ t > t₀, ∀ i j, |B t i j| ≤ C)
    (hdiag : ∀ t > t₀, ∀ i, B t i i < 0)
    (hoffdiag : ∀ t > t₀, ∀ i j, i ≠ j → 0 ≤ B t i j)
    (hcolumns : ∀ t > t₀, ∀ j, ∑ i, B t i j ≤ 0)
    (hscont : ContinuousOn s (Ioi t₀))
    (hsbdd : ∃ C : ℝ, ∀ t > t₀, ∀ i, |s t i| ≤ C)
    (hsnonneg : ∀ t > t₀, ∀ i, 0 ≤ s t i)
    (hxpositive : ∀ t > t₀, ∀ i, 0 < x t i)
    (hmassODE : ∀ t > t₀, HasDerivAt x (B t *ᵥ x t + s t) t)
    (hpnonneg : ∀ t > t₀, ∀ i, ∀ a ≥ 0, 0 ≤ p i a t)
    (hboundary : ∀ t > t₀, ∀ i, p i 0 t = s t i)
    (hpintegrable : ∀ t > t₀, ∀ i, IntegrableOn (fun a => p i a t) (Ioi 0))
    (hfirstMoment : ∀ t > t₀, ∀ i, IntegrableOn (fun a => a * p i a t) (Ioi 0))
    (hmass : ∀ t > t₀, ∀ i, ∫ a in Ioi 0, p i a t = x t i)
    (htransport : ∀ (φ : ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∀ t > t₀, ∀ i,
        HasDerivAt (fun u => ∫ a in Ioi 0, φ a * p i a u)
          (φ 0 * s t i + (∫ a in Ioi 0, deriv φ a * p i a t) +
            ∑ j, B t i j * ∫ a in Ioi 0, φ a * p j a t) t) :
    ∀ t > t₀,
      (∀ i, HasDerivAt (fun u => meanAge p x u i)
        (1 + ((∑ j, (meanAge p x t j - meanAge p x t i) * B t i j * x t j) -
          meanAge p x t i * s t i) / x t i) t) ∧
      HasDerivAt (meanAge p x)
        (meanAgeMatrix B s t (x t) *ᵥ meanAge p x t + fun _ => 1) t ∧
      HasDerivAt (fun u => (x u, meanAge p x u))
        (compartmentRhs B s t (x t) (meanAge p x t)) t ∧
      (∀ α : ℝ → Fin d → ℝ,
        (∀ u > t₀, HasDerivAt (fun v => (x v, α v))
          (compartmentRhs B s u (x u) (α u)) u) ↔
        (∀ u > t₀, HasDerivAt α
          (meanAgeMatrix B s u (x u) *ᵥ α u + fun _ => 1) u)) ∧
      (∀ α β : ℝ → Fin d → ℝ,
        (∀ u > t₀, HasDerivAt α
          (meanAgeMatrix B s u (x u) *ᵥ α u + fun _ => 1) u) →
        (∀ u > t₀, HasDerivAt β
          (meanAgeMatrix B s u (x u) *ᵥ β u + fun _ => 1) u) →
        HasDerivAt (fun u => α u - β u)
          (meanAgeMatrix B s t (x t) *ᵥ (α t - β t)) t) ∧
      (∀ j, 0 ≤ lossRate B t j) ∧
      IntegrableOn (fun a => exitDensity B p a t) (Ioi 0) ∧
      IntegrableOn (fun a => a * exitDensity B p a t) (Ioi 0) ∧
      (∀ a ≥ 0, 0 ≤ exitDensity B p a t) ∧
      (∫ a in Ioi 0, exitDensity B p a t) = ∑ j, lossRate B t j * x t j ∧
      (0 < ∑ j, lossRate B t j * x t j →
        0 < (∫ a in Ioi 0, exitDensity B p a t) ∧
        transitTime B p t =
          (∑ j, meanAge p x t j * lossRate B t j * x t j) /
            ∑ j, lossRate B t j * x t j)

end WantedExt.Biology.MeanAgeSystemWanted
