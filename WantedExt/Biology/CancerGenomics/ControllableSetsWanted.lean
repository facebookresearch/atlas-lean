/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CoevolvingResistance
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Topology.Inside

/-!
# Controllable sets in cancer models with co-evolving resistance

Thomsen and Dubbeldam's theorems on the cancer therapy models with co-evolving resistance of
`Domains.Biology.CancerGenomics.CoevolvingResistance`: for a hyperbolic input range of doses
`[a₋, a₊]` (here `Icc aMin aMax`) and a small evolutionary rate `ε`, each connected component of
feasible equilibria is enclosed by a simple closed curve `Ωⱼ`, built from orbits and stable and
unstable manifolds of the reduced fields at the extreme doses, whose inside `enc Ωⱼ` is a
controllable set (Theorems 1.1–1.3), and every solution that starts at a state from which cure is
unattainable converges to the closure of one of these sets (Theorem 2).

`enc Ω`, the bounded component of `ℝ² \ Ω` for a simple closed curve `Ω` (Definition 3), is
`Set.inside Ω`, the points off `Ω` whose connected component in the complement is bounded: by the
Jordan curve theorem the two agree for a simple closed curve. A simple closed curve is the range of
a continuous injective map from the circle.

## References

* F. J. Thomsen and J. L. A. Dubbeldam, "Controllability in a class of cancer therapy models with
  co-evolving resistance", *Discrete Contin. Dyn. Syst. Ser. B* 32 (2026), 40–64,
  <https://doi.org/10.3934/dcdsb.2025121>, Section 4 and Appendix A. Results are numbered as in
  the preprint, arXiv:2503.07533v1: Definitions 3 and 4, Theorems 1.1–1.3 and 2, Remark 3 and
  Figure 6 of Section 4, and Theorem 2 restated in Appendix A. The published article numbers
  results within sections; its Theorems 4.3, 4.5 and 4.7 are Theorems 1.1–1.3.
-/

open Set Filter Topology Metric
open MathlibExt.Analysis.Control Domains.Biology.CancerGenomics.CoevolvingResistance

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.ControllableSetsWanted

/-- **Controllable sets in cancer models with co-evolving resistance** (Thomsen and Dubbeldam,
Theorems 1.1–1.3 and 2). Let `M` satisfy the hypotheses H1–H4 (`Model.Hypotheses`), and let the
dose range `[a₋, a₊]` (`Icc aMin aMax`, with `0 ≤ a₋ < a₊`) be hyperbolic. Then for every small
enough evolutionary rate `ε > 0` there is, for each connected component `[u₁, u₂]` (`u₁ < u₂`) of
the feasible traits `{u | a⋆(u) ∈ [a₋, a₊]}`, a simple closed curve `Ω = Ω u₁ u₂`, whose inside
`enc Ω` (`Set.inside`) is described by the type of the component's endpoints, the equilibria
`(uᵢ, h⋆(uᵢ))` (`Model.equilibrium`) at the doses `a⋆(uᵢ)`, each a stable node (`a⋆'(uᵢ) > 0`) or
a saddle (`a⋆'(uᵢ) < 0`). Write `Γ̃(x)` and `Γ(x)` for the reachable sets of the reduced fields
`f̃(·, a)` and of the full fields `f(·, a)`, `a ∈ [a₋, a₊]` (`reachableSet`), and `E` for the
cemetery line `{n = 0}`. The full system lives on `X = ℝ × [0, ∞)`, so its statements are made
for curves `Ω` that lie in `n > 0`, the source's condition that `Ω` avoid `E`: `enc Ω` then lies
in `n > 0` too, where `k(n) > 0` and the full fields are the reduced ones up to a change of time
(below `E`, `k(n) < 0` reverses it).

1. **Node type.** If both endpoints are stable nodes, `(p₋, a₋)` with `p₋ = (u₁, h⋆(u₁))` and
   `(p₊, a₊)` with `p₊ = (u₂, h⋆(u₂))`, then `Ω` is the curve formed by the forward orbit of `p₋`
   under `f̃(·, a₊)` and that of `p₊` under `f̃(·, a₋)` (`forwardOrbit`), and `Γ̃(x) = enc Ω` for
   every `x ∈ enc Ω`: `enc Ω` is controllable, and forward invariant (once entered it cannot be
   left under any schedule). If `Ω` lies in `n > 0`, then also `Γ(x) = enc Ω` for every
   `x ∈ enc Ω`.
2. **Saddle type.** If both endpoints are saddles, `(p₊, a₊)` with `p₊ = (u₁, h⋆(u₁))` and
   `(p₋, a₋)` with `p₋ = (u₂, h⋆(u₂))`, then `Ω` lies in the union of the stable and unstable
   manifolds of `p₊` under `f̃(·, a₊)` and of `p₋` under `f̃(·, a₋)` (`stableSet`, `unstableSet`),
   `enc Ω` is controllable for the reduced fields (`IsControllableSet`), and trajectories can
   leave it: some `x ∈ enc Ω` has `Γ̃(x) ⊄ enc Ω` (Remark 3 and Figure 6 of the source). If `Ω`
   lies in `n > 0`, the same holds for the full fields.
3. **Composition type.** If one endpoint is a stable node and the other a saddle for the same
   extreme dose: for `a₋`, the stable node is `p = (u₁, h⋆(u₁))` and the saddle
   `q = (u₂, h⋆(u₂))`, and `Ω` lies in the union of the forward orbit of `p` under `f̃(·, a₊)` and
   the stable and unstable manifolds of `q` under `f̃(·, a₋)`; for `a₊`, the saddle is
   `q = (u₁, h⋆(u₁))` and the stable node `p = (u₂, h⋆(u₂))`, and the same holds with `a₋` and
   `a₊` interchanged. In both cases `enc Ω` is controllable for the reduced fields, and, if `Ω`
   lies in `n > 0`, for the full fields.

Moreover (**limit sets**), every solution `x` of the full system under a piecewise-constant dose
schedule `α` with values in `[a₋, a₊]` (`IsPiecewiseConstantTrajectory`, with the schedule given by
its right-continuous step function; its values at the switching times do not change the
trajectory) that starts at a state `x 0 ∈ X = ℝ × [0, ∞)` outside the set `S` of curable states
(`Model.curableSet`) converges to the closure of the inside of one of these curves in Hausdorff
semi-distance:
`infDist (x t) (closure (enc Ω u₁ u₂)) → 0` as `t → ∞` for some component `[u₁, u₂]`.

The endpoint types are the source's: for a hyperbolic range every component of the feasible
traits is an interval `[u₁, u₂]` with `u₁ < u₂` whose endpoints are of one of these types, and the
signs of `a⋆'` at the endpoints follow from the doses there. The curves `Ω` of the saddle and
composition types are given by existence, as in the source, and the limit-set statement refers to
the same curves. Orbits, stable and unstable manifolds and reachable sets are taken over all
solutions (`MathlibExt.Analysis.Control`); under the hypotheses, solutions of the full and of the
reduced system are unique (see the conventions of the model's module), so these are the source's
flow-based objects. -/
public theorem_wanted controllableSets_and_limitSets (M : Model) (hM : M.Hypotheses)
    {aMin aMax : ℝ} (haMin : 0 ≤ aMin) (haMinMax : aMin < aMax)
    (hA : M.IsHyperbolicRange aMin aMax) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → ∃ Ω : ℝ → ℝ → Set (ℝ × ℝ),
      (∀ u₁ u₂ : ℝ, u₁ < u₂ → connectedComponentIn (M.feasibleTraits aMin aMax) u₁ = Icc u₁ u₂ →
        (∃ γ : Circle → ℝ × ℝ, Continuous γ ∧ Function.Injective γ ∧ range γ = Ω u₁ u₂) ∧
        -- 1. node type
        (M.criticalDose u₁ = aMin → M.criticalDose u₂ = aMax →
          0 < deriv M.criticalDose u₁ → 0 < deriv M.criticalDose u₂ →
          Ω u₁ u₂ = forwardOrbit (M.reducedField ε aMax) (M.equilibrium u₁) ∪
            forwardOrbit (M.reducedField ε aMin) (M.equilibrium u₂) ∧
          (∀ x ∈ (Ω u₁ u₂).inside,
            reachableSet (M.reducedField ε) (Icc aMin aMax) x = (Ω u₁ u₂).inside) ∧
          ((∀ y ∈ Ω u₁ u₂, 0 < y.2) → ∀ x ∈ (Ω u₁ u₂).inside,
            reachableSet (M.field ε) (Icc aMin aMax) x = (Ω u₁ u₂).inside)) ∧
        -- 2. saddle type
        (M.criticalDose u₁ = aMax → M.criticalDose u₂ = aMin →
          deriv M.criticalDose u₁ < 0 → deriv M.criticalDose u₂ < 0 →
          Ω u₁ u₂ ⊆ stableSet (M.reducedField ε aMax) (M.equilibrium u₁) ∪
              unstableSet (M.reducedField ε aMax) (M.equilibrium u₁) ∪
              stableSet (M.reducedField ε aMin) (M.equilibrium u₂) ∪
              unstableSet (M.reducedField ε aMin) (M.equilibrium u₂) ∧
          IsControllableSet (M.reducedField ε) (Icc aMin aMax) (Ω u₁ u₂).inside ∧
          (∃ x ∈ (Ω u₁ u₂).inside,
            ¬ reachableSet (M.reducedField ε) (Icc aMin aMax) x ⊆ (Ω u₁ u₂).inside) ∧
          ((∀ y ∈ Ω u₁ u₂, 0 < y.2) →
            IsControllableSet (M.field ε) (Icc aMin aMax) (Ω u₁ u₂).inside ∧
            ∃ x ∈ (Ω u₁ u₂).inside,
              ¬ reachableSet (M.field ε) (Icc aMin aMax) x ⊆ (Ω u₁ u₂).inside)) ∧
        -- 3. composition type, both endpoints at the dose `a₋`
        (M.criticalDose u₁ = aMin → M.criticalDose u₂ = aMin →
          0 < deriv M.criticalDose u₁ → deriv M.criticalDose u₂ < 0 →
          Ω u₁ u₂ ⊆ forwardOrbit (M.reducedField ε aMax) (M.equilibrium u₁) ∪
              stableSet (M.reducedField ε aMin) (M.equilibrium u₂) ∪
              unstableSet (M.reducedField ε aMin) (M.equilibrium u₂) ∧
          IsControllableSet (M.reducedField ε) (Icc aMin aMax) (Ω u₁ u₂).inside ∧
          ((∀ y ∈ Ω u₁ u₂, 0 < y.2) →
            IsControllableSet (M.field ε) (Icc aMin aMax) (Ω u₁ u₂).inside)) ∧
        -- 3. composition type, both endpoints at the dose `a₊`
        (M.criticalDose u₁ = aMax → M.criticalDose u₂ = aMax →
          deriv M.criticalDose u₁ < 0 → 0 < deriv M.criticalDose u₂ →
          Ω u₁ u₂ ⊆ forwardOrbit (M.reducedField ε aMin) (M.equilibrium u₂) ∪
              stableSet (M.reducedField ε aMax) (M.equilibrium u₁) ∪
              unstableSet (M.reducedField ε aMax) (M.equilibrium u₁) ∧
          IsControllableSet (M.reducedField ε) (Icc aMin aMax) (Ω u₁ u₂).inside ∧
          ((∀ y ∈ Ω u₁ u₂, 0 < y.2) →
            IsControllableSet (M.field ε) (Icc aMin aMax) (Ω u₁ u₂).inside))) ∧
      -- limit sets
      ∀ (α : ℝ → ℝ) (x : ℝ → ℝ × ℝ), (∀ t, 0 ≤ t → α t ∈ Icc aMin aMax) →
        IsPiecewiseConstantTrajectory (M.field ε) α x → 0 ≤ (x 0).2 →
        x 0 ∉ M.curableSet ε aMin aMax →
        ∃ u₁ u₂ : ℝ, u₁ < u₂ ∧
          connectedComponentIn (M.feasibleTraits aMin aMax) u₁ = Icc u₁ u₂ ∧
          Tendsto (fun t => infDist (x t) (closure (Ω u₁ u₂).inside)) atTop (𝓝 0)

end WantedExt.Biology.CancerGenomics.ControllableSetsWanted
