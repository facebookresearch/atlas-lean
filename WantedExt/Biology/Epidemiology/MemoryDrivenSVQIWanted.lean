/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.MemoryDrivenSVQI

/-!
# Well-posedness, endemic stability and crossing direction for the memory-driven SVQI model

The SVQI model with memory-driven isolation and vaccination, its solutions, equilibria, the
uniform kernel, the characteristic function and the function `K` are those of
`Domains.Biology.Epidemiology.MemoryDrivenSVQI`, which also proves nonnegativity and boundedness
of solutions, the invariance of `Γ`, the equilibrium count, the stability results at the
disease-free state and the characterization of purely imaginary roots. The statements below
record the existence and uniqueness part of Theorem 1, the stability of the endemic equilibrium
for small behavioral sensitivities (Proposition 5) and for fast return from isolation with small
`q₂` (Theorem 6), the form of the characteristic function of the linearization at an endemic
equilibrium with the uniform kernel, and the crossing direction of purely imaginary roots
(Proposition 8) of Bouziane, Bercisse, Chekroun and Girel.

## Conventions

* Stability is meant for the solutions of the model with the parameters at hand, as in
  `MathlibExt.Dynamics.DelayEquilibriumStability`.
* The crossing direction is stated for a differentiable branch `ζ(T)` of roots through `i w`.

Source: M. Bouziane, S. Bercisse, A. Chekroun and S. Girel, *How delay, isolation and vaccination
shape epidemic waves: a bifurcation approach in mathematical epidemiology*, arXiv:2603.24107v1
(2026), Theorem 1, Proposition 5, Theorem 6, (6) with the kernel (7), and Proposition 8.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted

open Set Filter
open scoped Topology
open Domains.Biology.Epidemiology.MemoryDrivenSVQI
open MathlibExt.Dynamics.DelayEquilibriumStability

/-- **Existence and uniqueness of solutions of the memory-driven SVQI model.** For admissible
parameters, a memory kernel `f` with window `τ` and a history `φ` that is continuous and
nonnegative on `[-τ, 0]`, there is a solution equal to `φ` on `[-τ, 0]`, and every solution equal
to `φ` on `[-τ, 0]` agrees with it on `[-τ, ∞)`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 2, Theorem 1. -/
theorem_wanted existsUnique_isSolution {P : Params} (hP : P.Admissible) {f : ℝ → ℝ} {τ : ℝ}
    (hf : IsMemoryKernel f τ) {φ : ℝ → Fin 4 → ℝ} (hφ : ContinuousOn φ (Icc (-τ) 0))
    (hφ0 : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ φ s i) :
    ∃ u, IsSolution P f τ u ∧ EqOn u φ (Icc (-τ) 0) ∧
      ∀ v, IsSolution P f τ v → EqOn v φ (Icc (-τ) 0) → EqOn v u (Ici (-τ))

/-- **Stability of the endemic equilibrium for small behavioral sensitivities.** For admissible
parameters with `R₀ > 1` and a memory kernel `f` with window `τ`, there is `η > 0` such that for
all `q₁, q₂ ∈ (0, η)` the model with these sensitivities has exactly one endemic equilibrium,
and it is locally asymptotically stable for the solutions of that model.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 5, Proposition 5. -/
theorem_wanted exists_isLocallyAsymptoticallyStable_endemic {P : Params} (hP : P.Admissible)
    (hR : 1 < reproductionNumber P) {f : ℝ → ℝ} {τ : ℝ} (hf : IsMemoryKernel f τ) :
    ∃ η > 0, ∀ q₁ q₂ : ℝ, 0 < q₁ → q₁ < η → 0 < q₂ → q₂ < η →
      ∃ x, {y | IsEndemicEquilibrium { P with q₁ := q₁, q₂ := q₂ } y} = {x} ∧
        IsLocallyAsymptoticallyStable (IsSolution { P with q₁ := q₁, q₂ := q₂ } f τ) x

/-- **Stability of the endemic equilibrium for fast return from isolation.** For admissible
parameters with `R₀ > 1` and a memory kernel `f` with window `τ`, there are `δ₀ > 0` and `η > 0`
such that for all `δ > δ₀` and `q₂ ∈ (0, η)` the model with these rates has exactly one endemic
equilibrium, and it is locally asymptotically stable for the solutions of that model.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 5, Theorem 6. -/
theorem_wanted exists_isLocallyAsymptoticallyStable_endemic_of_large_δ {P : Params}
    (hP : P.Admissible) (hR : 1 < reproductionNumber P) {f : ℝ → ℝ} {τ : ℝ}
    (hf : IsMemoryKernel f τ) :
    ∃ δ₀ > 0, ∃ η > 0, ∀ δ q₂ : ℝ, δ₀ < δ → 0 < q₂ → q₂ < η →
      ∃ x, {y | IsEndemicEquilibrium { P with δ := δ, q₂ := q₂ } y} = {x} ∧
        IsLocallyAsymptoticallyStable (IsSolution { P with δ := δ, q₂ := q₂ } f τ) x

/-- **The characteristic function of the linearization at an endemic equilibrium.** For admissible
parameters and an endemic equilibrium `x`, let `J` be the Jacobian of `field P (x 3)` at `x` and
`b = ∂ field P m x / ∂ m` at `m = x 3`. There are real coefficients `c`, independent of `L` and
`T`, such that `charFun c L T ζ = det (ζ - J - k(ζ) b e₃ᵀ)` for all `L`, `T` and `ζ`, where
`k(ζ) = (1 - e^(-ζ L)) / (ζ L) · e^(-ζ T)`, which for `L > 0`, `T ≥ 0` and `ζ ≠ 0` is the Laplace
transform of the uniform kernel, and `b e₃ᵀ` is the matrix whose prevalence column is `b` and whose
other entries vanish.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, (6) with the kernel (7). -/
theorem_wanted exists_charFun_eq_det_linearization {P : Params} (hP : P.Admissible)
    {x : Fin 4 → ℝ} (hx : IsEndemicEquilibrium P x) :
    ∃ c : CharCoeffs, ∀ L T : ℝ, ∀ ζ : ℂ,
      charFun c L T ζ = Matrix.det (ζ • (1 : Matrix (Fin 4) (Fin 4) ℂ) -
        Matrix.of (fun i j => ((fderiv ℝ (field P (x 3)) x (Pi.single j 1) i : ℝ) : ℂ)) -
        ((1 - Complex.exp (-ζ * L)) / (ζ * L) * Complex.exp (-ζ * T)) •
          Matrix.of (fun i j => if j = 3 then ((deriv (fun m => field P m x) (x 3) i : ℝ) : ℂ)
            else 0))

/-- **Crossing direction of purely imaginary roots.** For `L > 0`, `w > 0` and
`(B₂ (i w)² + B₁ (i w) + B₀) (1 - e^(-i w L)) ≠ 0`, let `ζ` be differentiable at `T₀` with
derivative `ζ'`, with `ζ(T₀) = i w` and `ζ(T)` a root of `charFun c L T` for every `T` near `T₀`.
If `K'(w²) > 0` then `Re ζ' > 0`, and if `K'(w²) < 0` then `Re ζ' < 0`.

Source: Bouziane et al., arXiv:2603.24107v1 (2026), Section 6, Proposition 8. -/
theorem_wanted re_deriv_root_sign (c : CharCoeffs) {L w T₀ : ℝ} (hL : 0 < L) (hw : 0 < w)
    (hB : (c.B₂ * (w * Complex.I) ^ 2 + c.B₁ * (w * Complex.I) + c.B₀) *
      (1 - Complex.exp (-(w * Complex.I) * L)) ≠ 0)
    {ζ : ℝ → ℂ} {ζ' : ℂ} (hζ : HasDerivAt ζ ζ' T₀)
    (hroot : ∀ᶠ T in 𝓝 T₀, charFun c L T (ζ T) = 0) (hζ₀ : ζ T₀ = w * Complex.I) :
    (0 < deriv (crossingFun c L) (w ^ 2) → 0 < ζ'.re) ∧
      (deriv (crossingFun c L) (w ^ 2) < 0 → ζ'.re < 0)

end WantedExt.Biology.Epidemiology.MemoryDrivenSVQIWanted
