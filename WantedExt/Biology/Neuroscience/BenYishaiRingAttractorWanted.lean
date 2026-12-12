/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Ben-Yishai–Bar-Or–Sompolinsky continuous ring attractor model

The model is a threshold-linear evolution of a nonnegative firing-rate profile on the circle.
-/

namespace WantedExt.Biology.Neuroscience.BenYishaiRingAttractor

open MeasureTheory
open scoped NNReal

/-- **Ben-Yishai–Bar-Or–Sompolinsky ring equation.** Angles are in `ℝ / (2πℤ)` and integration
uses Haar measure of mass one, equivalently `dθ / (2π)` on `[-π, π)`. Fix a time constant
`τ > 0`, a uniform inhibitory strength `J₀ ≥ 0`, a cosine modulation `J₂ > 0`, and a real input
`external θ t`. These inequalities specify the model's parameter regime, not existence of a
trajectory.

A nonnegative profile `m` satisfies the equation when each angular slice `m · t` is integrable,
each time trace `m θ ·` has a derivative at `t`, and `τ` times that derivative equals `-m θ t`
plus `max (recurrent θ t + external θ t) 0`. The recurrent input integrates
`(-J₀ + J₂ * cos (θ - η)) * m η t` against the normalized circle measure.

The order parameters are the mean `m₀ t` and the first complex moment `z t = m₁(t) exp(i ψ(t))`,
obtained by integrating `m η t` and `m η t * exp(i η)` respectively. The recurrent input
reduces to `-J₀ * m₀ t + J₂ * Re (exp(-i θ) * z t)`, the recurrent part of Hansel and
Sompolinsky's Eq. (13.15) in doubled angles and with the inhibitory sign convention above.
For spatially uniform input (which may vary in time), shifts `θ ↦ θ + a` and reflections
`θ ↦ a - θ` preserve and reflect satisfaction of the equation. These equivalences express
the `O(2)` symmetry and are derived here from the kernel and circle measure.

Sources:
* R. Ben-Yishai, R. L. Bar-Or, and H. Sompolinsky, *Theory of orientation tuning in visual
  cortex*, PNAS 92(9) (1995), 3844–3848, Eqs. (1)–(4) and the gain after Eq. (4) (p. 3845),
  <https://doi.org/10.1073/pnas.92.9.3844>. The gain in that paper saturates at 1.
* D. Hansel and H. Sompolinsky, *Modeling feature selectivity in local cortical circuits*,
  in *Methods in Neuronal Modeling*, 2nd ed., MIT Press (1998), ch. 13, “One-Population Rate
  Model,” pp. 507–508. Eqs. (13.11)–(13.12) give the threshold-linear rate equation with
  gain `[I − T]₊`. Eqs. (13.13)–(13.17) give the kernel, stimulus, input reduction, and
  time-dependent order parameters.

Both sources use orientations modulo `π` with measure `dθ′/π`, a kernel in `cos 2(θ − θ′)`,
and a stimulus `C (1 − ε + ε cos 2(θ − θ₀))`. Derived here: double the angle and absorb the
threshold into the general external input `external θ t`, leaving the gain `max h 0`. -/
def_wanted satisfiesRingEquation (τ J₀ J₂ : ℝ) (_hτ : 0 < τ) (_hJ₀ : 0 ≤ J₀)
    (_hJ₂ : 0 < J₂) (external : AddCircle (2 * Real.pi) → ℝ → ℝ) :
    let Ring := AddCircle (2 * Real.pi)
    let Profile := Ring → ℝ → ℝ≥0
    letI : Fact (0 < 2 * Real.pi) := ⟨mul_pos two_pos Real.pi_pos⟩
    let μ : Measure Ring := AddCircle.haarAddCircle
    let wave : Ring → ℂ := fun θ => fourier (T := 2 * Real.pi) 1 θ
    let kernel : Ring → ℝ := fun θ => -J₀ + J₂ * (wave θ).re
    let rate := fun (m : Profile) (θ : Ring) (t : ℝ) => (m θ t : ℝ)
    let mean := fun (m : Profile) (t : ℝ) => ∫ θ, rate m θ t ∂μ
    let firstMode := fun (m : Profile) (t : ℝ) => ∫ θ, (rate m θ t : ℂ) * wave θ ∂μ
    let recurrent := fun (m : Profile) (θ : Ring) (t : ℝ) =>
      ∫ η, kernel (θ - η) * rate m η t ∂μ
    { satisfies : Profile → Prop //
      (∀ m, satisfies m ↔
        (∀ t, Integrable (fun θ => rate m θ t) μ) ∧
        ∀ θ t, ∃ d : ℝ, HasDerivAt (fun s => rate m θ s) d t ∧
          τ * d = -rate m θ t + max (recurrent m θ t + external θ t) 0) ∧
      (∀ (m : Profile) t, Integrable (fun θ => rate m θ t) μ → ∀ θ,
        recurrent m θ t = -J₀ * mean m t + J₂ * (star (wave θ) * firstMode m t).re) ∧
      ((∀ θ t, external θ t = external 0 t) → ∀ (m : Profile) a,
        (satisfies (fun θ => m (θ + a)) ↔ satisfies m) ∧
        (satisfies (fun θ => m (a - θ)) ↔ satisfies m)) }

end WantedExt.Biology.Neuroscience.BenYishaiRingAttractor
