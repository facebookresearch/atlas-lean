/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.MaximalSolution
public import MathlibExt.Dynamics.LaSalle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Wanted: forward invariance of compact sublevel sets and LaSalle's principle

For an ODE `x' = f(t, x)` on an open set `D` of a real Banach space with a `C¹`
Lyapunov-like function `V` satisfying `DV(x)[f(t, x)] ≤ 0`, every maximal solution starting in
a compact sublevel set `K = {x ∈ D : V x ≤ c}` exists for all later times, keeps `V`
nonincreasing, and stays in `K`. In the autonomous case the solutions form a continuous
semiflow on `K` and LaSalle's invariance principle applies: every ω-limit set is nonempty and
lies in the largest forward-invariant subset of the set where `V` is constant along orbits,
which attracts every orbit (Sontag, *Mathematical Control Theory*, 2nd ed., Springer, 1998,
Appendix C.3, Proposition C.3.6 and Section 5.7, Lemma 5.7.8; the nonautonomous invariance
argument, the Banach-space form and the semiflow construction are derived on the ATLAS page).
-/

open Filter Set
open scoped NNReal omegaLimit

@[expose] public section

namespace MathlibExt.Analysis.ODE.CompactSublevelLaSalleWanted

/-- **Forward invariance of compact sublevel sets and LaSalle's principle** (E. D. Sontag,
*Mathematical Control Theory*, 2nd ed., Springer, 1998, Appendix C.3, Proposition C.3.6
(p. 481) and Section 5.7, Lemma 5.7.8 (p. 226)). Let `E` be a real Banach space, `D ⊆ E`
open, and `f : ℝ × E → E` continuous on `ℝ × D` and locally Lipschitz in the state,
uniformly in time.
Let `V : D → ℝ` be `C¹` (encoded as `V : E → ℝ` with `ContDiffOn ℝ 1 V D`), `c ∈ ℝ`, and
suppose the sublevel set `K = {x ∈ D : V x ≤ c}` is compact. Fix `t₀ ∈ ℝ` with
`DV(x)[f(t, x)] ≤ 0` for all `t ≥ t₀` and `x ∈ D`. Then (1) for every `x₀ ∈ K` the maximal
solution of `x' = f(t, x)`, `x(t₀) = x₀`, in `ℝ × D` exists on all of `[t₀, ∞)`,
`t ↦ V(x(t))` is nonincreasing there, and `x(t) ∈ K` for all `t ≥ t₀`; (2) if moreover `f`
is autonomous and Lipschitz on `K`, then for `t₀ = 0` the time-`t` maps form a continuous
semiflow `ϕ` on `K` with `V` nonincreasing along orbits, and for every `x₀ ∈ K` the ω-limit
set of `x₀` is nonempty and contained in `M` (the largest forward-invariant subset of
`Z`, the set of `y ∈ K` with `V` constant along the orbit of `y`), with the orbit eventually
entering every open neighbourhood of `M` in `K`. -/
theorem_wanted compact_sublevel_forward_invariance_lasalle
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D)
    (f : ℝ × E → E) (hf : ContinuousOn f (univ ×ˢ D))
    (hlip : ∀ p ∈ univ ×ˢ D, ∃ C : NNReal, ∃ s ∈ nhds p,
      ∀ t : ℝ, ∀ u w : E, (t, u) ∈ s ∩ (univ ×ˢ D) → (t, w) ∈ s ∩ (univ ×ˢ D) →
        dist (f (t, u)) (f (t, w)) ≤ C * dist u w)
    (V : E → ℝ) (hV : ContDiffOn ℝ 1 V D)
    (c : ℝ) (K : Set E) (hK : K = {x ∈ D | V x ≤ c}) (hKc : IsCompact K)
    (t₀ : ℝ)
    (hVdot : ∀ t ∈ Ici t₀, ∀ x ∈ D, (fderiv ℝ V x) (f (t, x)) ≤ 0) :
    (∀ x₀ ∈ K, ∃ x : ℝ → E, x t₀ = x₀ ∧
      (∀ t ∈ Ici t₀, (t, x t) ∈ univ ×ˢ D ∧ HasDerivAt x (f (t, x t)) t) ∧
      AntitoneOn (fun t => V (x t)) (Ici t₀) ∧
      ∀ t ∈ Ici t₀, x t ∈ K) ∧
    ∀ g : E → E, (∀ (t : ℝ) (x : E), f (t, x) = g x) →
      ∀ L : NNReal, LipschitzOnWith L g K → t₀ = 0 →
      ∃ ϕ : Flow ℝ≥0 ↥K,
        (∀ x₀ : ↥K, ∀ t : ℝ≥0, ∃ x : ℝ → E, x 0 = ↑x₀ ∧
          (∀ s ∈ Ici (0 : ℝ), (s, x s) ∈ univ ×ˢ D ∧ HasDerivAt x (f (s, x s)) s) ∧
          ↑(ϕ t x₀) = x ↑t) ∧
        (∀ x₀ : ↥K, Antitone fun t : ℝ≥0 => V ↑(ϕ t x₀)) ∧
        ∀ x₀ : ↥K, (ω⁺ ϕ {x₀}).Nonempty ∧
          ω⁺ ϕ {x₀} ⊆ {y : ↥K | ∀ t : ℝ≥0,
            ϕ t y ∈ {z : ↥K | ∀ s : ℝ≥0, V ↑(ϕ s z) = V ↑z}} ∧
          ∀ U : Set ↥K, IsOpen U →
            {y : ↥K | ∀ t : ℝ≥0,
              ϕ t y ∈ {z : ↥K | ∀ s : ℝ≥0, V ↑(ϕ s z) = V ↑z}} ⊆ U →
            ∀ᶠ t in atTop, ϕ t x₀ ∈ U

end MathlibExt.Analysis.ODE.CompactSublevelLaSalleWanted
