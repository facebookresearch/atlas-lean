/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz

@[expose] public section

namespace WantedExt.Dynamics.CuckerSmaleFlockingModel

open Filter
open scoped Topology

/-- Positions of `N` agents in `ℝ^d`, as `Fin N → EuclideanSpace ℝ (Fin d)`. -/
abbrev Positions (N d : ℕ) := Fin N → EuclideanSpace ℝ (Fin d)

/-- Full Cucker–Smale state: positions and velocities of all `N` agents. -/
abbrev CSState (N d : ℕ) := Positions N d × Positions N d

/-- A Cucker–Smale communication weight: `ψ` maps `[0, ∞)` to `(0, ∞)` and is
bounded above, nonincreasing, and locally Lipschitz there. -/
def IsCommunicationWeight (ψ : ℝ → ℝ) : Prop :=
  (∀ r ∈ Set.Ici (0 : ℝ), 0 < ψ r) ∧
  (∃ M, ∀ r ∈ Set.Ici (0 : ℝ), ψ r ≤ M) ∧
  AntitoneOn ψ (Set.Ici (0 : ℝ)) ∧
  LocallyLipschitzOn (Set.Ici (0 : ℝ)) ψ

/-- A Cucker–Smale-type communication weight `ψ(r) = 1 / (1 + r^2)^(β/2)`,
for real `β`. With exponent `β/2` this is the weight `α/(1 + r²)^β` of
Ha and Liu (2009, Section 4) with `α = 1` and `β` replaced by `β/2`. -/
noncomputable def canonicalWeight (β : ℝ) (r : ℝ) : ℝ :=
  1 / (1 + r ^ 2) ^ (β / 2)

/-- The average `(1/N) ∑ i, y i` of `N` vectors of `ℝ^d`. -/
noncomputable def mean (N d : ℕ) (y : Positions N d) :
    EuclideanSpace ℝ (Fin d) :=
  (N : ℝ)⁻¹ • ∑ i, y i

/-- `L^2` fluctuation norm `(∑ i, ‖y_i(t) - ȳ(t)‖^2)^(1/2)` of `N` vectors
of `ℝ^d` about their mean. -/
noncomputable def fluctuation (N d : ℕ) (y : ℝ → Positions N d)
    (t : ℝ) : ℝ :=
  Real.sqrt (∑ i, ‖y t i - mean N d (y t)‖ ^ 2)

/-- A trajectory pair exhibits **asymptotic flocking** when the velocities align
(`V(t) → 0` as `t → ∞`, where `V` is the fluctuation of `v`) and the spatial
configuration stays uniformly bounded (`X(t) ≤ M` for all `t ≥ 0`, for some `M`,
where `X` is the fluctuation of `x`). -/
def IsAsymptoticallyFlocking (N d : ℕ) (x v : ℝ → Positions N d) : Prop :=
  Tendsto (fluctuation N d v) atTop (𝓝 0) ∧
  ∃ M, ∀ t ∈ Set.Ici (0 : ℝ), fluctuation N d x t ≤ M

/-- **Continuous-time Cucker–Smale system.** For `N ≥ 2` agents in `ℝ^d`
(`d ≥ 1`), a communication weight `ψ` and coupling strength `λ > 0`, the
Cucker–Smale vector field on `(ℝ^d)^N × (ℝ^d)^N` is the map sending `((x, v))`
to `((v, a))` with `a_i = (λ/N) ∑ j, ψ(‖x_j - x_i‖) (v_j - v_i)`: positions
follow velocities while each velocity is pulled toward the others through the
symmetric distance-dependent weights `ψ(‖x_j - x_i‖₂)`. Along solutions of the
system the mean velocity is conserved and the center of mass moves linearly
(Ha and Liu 2009, Section 2, after (2.3)); this declaration does not state that.

Source: F. Cucker and S. Smale, "Emergent behavior in flocks", IEEE
Transactions on Automatic Control 52 (2007), no. 5, 852–862, Section I–II;
S.-Y. Ha and J.-G. Liu, "A simple proof of the Cucker–Smale flocking dynamics
and mean-field limit", Communications in Mathematical Sciences 7 (2009), no. 2,
297–325, Section 2. -/
public def_wanted cuckerSmaleField (N d : ℕ) (hN : 2 ≤ N) (hd : 1 ≤ d)
    (ψ : ℝ → ℝ) (hψ : IsCommunicationWeight ψ)
    (lam : ℝ) (hlam : 0 < lam) :
    { F : CSState N d → CSState N d //
      ∀ (x v : Positions N d) (i : Fin N),
        (F (x, v)).1 i = v i ∧
        (F (x, v)).2 i =
          (lam / (N : ℝ)) • ∑ j, ψ ‖x j - x i‖ • (v j - v i) }

end WantedExt.Dynamics.CuckerSmaleFlockingModel
