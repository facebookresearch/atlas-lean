/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Control.ControlBarrierFunction
public import Mathlib.Topology.Order.MonotoneContinuity

open Set
open scoped Topology

namespace WantedExt.Physics

/-- **Input-to-state safety for a zeroing control barrier function.** On an open domain `D` in a
finite-dimensional real inner product space, let `f`, `g`, and the feedback `k` be locally Lipschitz
and `h` be continuously differentiable. An extended class-𝒦∞ function is represented by an order
isomorphism `α : ℝ ≃o ℝ` fixing zero; this includes continuity and unboundedness in both directions.
The function `ι` is continuous and strictly increasing on `[0, ∞)`, with `ι 0 = 0`, representing a
class-𝒦 function without imposing unboundedness. Assume, for every `x ∈ D` and `‖μ‖ ≤ dbar`,
`Dh(x)(f(x) + g(x)k(x)) + Dh(x)(g(x)μ) ≥ -α(h(x)) - ι(‖μ‖)`.

Write `β r = -α (-r)`, `γ r = -α.symm (-ι r) = β⁻¹(ι r)`, and let `δ` be the actual supremum of
`‖d t‖` over all real times for a disturbance bounded pointwise by `dbar`. Then `γ` is nonnegative
on `[0, ∞)`, fixes zero, and tends to zero as its nonnegative argument tends to zero. The enlarged
safe set `Cd = {x ∈ D | 0 ≤ h x + γ δ}` contains the original safe set and is forward invariant
along every classical integral curve of `ẋ = f(x) + g(x)(k(x) + d(t))`, for nonnegative times while
the curve exists in `D`. The supremum is pointwise, and the equation is required at every time of
the interval; no assertion of global existence is made. If `α r = λ * r` with `λ > 0`, the same
invariant set is `{x ∈ D | 0 ≤ h x + ι δ / λ}`.

Sources: S. Kolathaya and A. D. Ames, *Input-to-State Safety With Control Barrier Functions*,
IEEE Control Systems Letters 3(1) (2019), 108–113, Definition 4, Theorem 1 and Remark 4 of
arXiv:1803.03035v3, https://doi.org/10.1109/LCSYS.2018.2853698;
A. D. Ames, X. Xu, J. W. Grizzle and P. Tabuada, *Control Barrier Function Based Quadratic Programs
for Safety Critical Systems*, IEEE Transactions on Automatic Control 62(8) (2017), 3861–3876,
https://doi.org/10.1109/TAC.2016.2638961. -/
public theorem_wanted zeroing_cbf_input_to_state_safety
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {D : Set E} (hD : IsOpen D) (f : E → E) (g : E → U →L[ℝ] E) (k : E → U)
    (hf : LocallyLipschitzOn D f) (hg : LocallyLipschitzOn D g)
    (hk : LocallyLipschitzOn D k) (h : E → ℝ) (hh : ContDiffOn ℝ 1 h D)
    (α : ℝ ≃o ℝ) (hα₀ : α 0 = 0) (ι : ℝ → ℝ)
    (hι : ContinuousOn ι (Ici 0)) (hιmono : StrictMonoOn ι (Ici 0)) (hι₀ : ι 0 = 0)
    (dbar : ℝ) (hdbar : 0 ≤ dbar)
    (hISS : ∀ x ∈ D, ∀ μ : U, ‖μ‖ ≤ dbar →
      -α (h x) - ι ‖μ‖ ≤
        fderiv ℝ h x (f x + g x (k x)) + fderiv ℝ h x (g x μ))
    (d : ℝ → U) (hd : ∀ t : ℝ, ‖d t‖ ≤ dbar) :
    let β : ℝ → ℝ := fun r => -α (-r)
    let γ : ℝ → ℝ := fun r => -α.symm (-ι r)
    let δ : ℝ := sSup (range fun t : ℝ => ‖d t‖)
    let Cd : Set E := {x ∈ D | 0 ≤ h x + γ δ}
    (∀ r s : ℝ, β s = ι r ↔ s = γ r) ∧
    (∀ r ∈ Ici (0 : ℝ), 0 ≤ γ r) ∧
    γ 0 = 0 ∧
    Filter.Tendsto γ (𝓝[Ici 0] 0) (𝓝 0) ∧
    {x ∈ D | 0 ≤ h x} ⊆ Cd ∧
    (∀ (I : Set ℝ), OrdConnected I → 0 ∈ I → ∀ q : ℝ → E,
      IsIntegralCurveOn q (fun t x => f x + g x (k x + d t)) I → MapsTo q I D →
      q 0 ∈ Cd → MapsTo q (I ∩ Ici 0) Cd) ∧
    (∀ lam : ℝ, 0 < lam → (∀ r : ℝ, α r = lam * r) →
      (∀ r : ℝ, γ r = ι r / lam) ∧ Cd = {x ∈ D | 0 ≤ h x + ι δ / lam})

end WantedExt.Physics
