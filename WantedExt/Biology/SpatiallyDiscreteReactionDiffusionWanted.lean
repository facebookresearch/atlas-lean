/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.ODE.Basic

@[expose] public section

namespace WantedExt.Biology.SpatiallyDiscreteReactionDiffusionWanted

open Filter Topology
open scoped BigOperators

/-- The closed nonnegative concentration quadrant. -/
def quadrant : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}

/-- The partial derivative `∂ᵤW(u, v)` of `W` in its first coordinate, taken within the
half-line `u ≥ 0` (Mathlib's `derivWithin`): a right derivative at `u = 0`, and `0` where that
derivative does not exist. -/
noncomputable def partialU (W : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  derivWithin (fun x => W (x, v)) (Set.Ici 0) u

/-- The partial derivative `∂ᵥW(u, v)` of `W` in its second coordinate, taken within the
half-line `v ≥ 0` (Mathlib's `derivWithin`): a right derivative at `v = 0`, and `0` where that
derivative does not exist. -/
noncomputable def partialV (W : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  derivWithin (fun y => W (u, y)) (Set.Ici 0) v

/-- The mixed partial derivative, including the quadrant boundary. -/
noncomputable def partialUV (W : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ :=
  derivWithin (fun y => partialU W u y) (Set.Ici 0) v

/-- `W` is a Lyapunov-like function for the reactions `f` and `g` (Wentz–Bortz, Definition 2.2,
properties (P1)–(P5)). `W` is a real-valued map on `ℝ × ℝ`; `∂ᵤW` and `∂ᵥW` are `partialU W`
and `partialV W`, the second derivatives `∂ᵤᵤW`, `∂ᵥᵥW` are taken the same way, and `∂ᵤᵥW` is
`partialUV W`, all within the nonnegative coordinate half-lines (right derivatives at zero).
The conditions are:

* `W` is `C²` and nonnegative on the closed nonnegative quadrant;
* (P1) there is `K > 0` with `∂ᵤW(u, v) f(u, v) + ∂ᵥW(u, v) g(u, v) ≤ 0` for all `u, v ≥ 0`
  with `u + v ≥ K`;
* (P2) `∂ᵤᵤW > 0`, `∂ᵥᵥW > 0` and `∂ᵤᵥW ≥ 0` at every point of the quadrant;
* (P3) for every `M` there is `R ≥ 0` with `M ≤ W(u, v)` for all `u, v ≥ 0` with `u + v ≥ R`;
* (P4) there are `u₀, v₀ ≥ 0` such that `∂ᵤW(u, v) > 0` for `u ≥ u₀`, `v ≥ 0`,
  `∂ᵥW(u, v) > 0` for `u ≥ 0`, `v ≥ v₀`, `|∂ᵤW(u, v) / ∂ᵥW(u, v)|` is bounded over `v ≥ v₀`
  for each `u ≥ 0`, and `|∂ᵥW(u, v) / ∂ᵤW(u, v)|` is bounded over `u ≥ u₀` for each `v ≥ 0`;
* (P5) for each `v ≥ 0`, either `∂ᵤW(u, v) → ∞` as `u → ∞`, or both `∂ᵤW(u, v)` and
  `∂ᵤᵥW(u, v)` have finite limits as `u → ∞`; and for each `u ≥ 0`, either `∂ᵥW(u, v) → ∞`
  as `v → ∞`, or both `∂ᵥW(u, v)` and `∂ᵤᵥW(u, v)` have finite limits as `v → ∞`.

Source: Wentz–Bortz, arXiv:1903.09680, Section 2. -/
structure IsLyapunovLike (f g W : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 W quadrant
  nonnegative : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → 0 ≤ W (u, v)
  p1 : ∃ K : ℝ, 0 < K ∧ ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → K ≤ u + v →
    partialU W u v * f (u, v) + partialV W u v * g (u, v) ≤ 0
  p2 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v →
    0 < derivWithin (fun x => partialU W x v) (Set.Ici 0) u ∧
    0 < derivWithin (fun y => partialV W u y) (Set.Ici 0) v ∧
    0 ≤ partialUV W u v
  p3 : ∀ M : ℝ, ∃ R : ℝ, 0 ≤ R ∧
    ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → R ≤ u + v → M ≤ W (u, v)
  p4 : ∃ u₀ v₀ : ℝ, 0 ≤ u₀ ∧ 0 ≤ v₀ ∧
    (∀ u v : ℝ, u₀ ≤ u → 0 ≤ v → 0 < partialU W u v) ∧
    (∀ u v : ℝ, 0 ≤ u → v₀ ≤ v → 0 < partialV W u v) ∧
    (∀ u : ℝ, 0 ≤ u → ∃ C : ℝ, ∀ v : ℝ, v₀ ≤ v →
      |partialU W u v / partialV W u v| ≤ C) ∧
    (∀ v : ℝ, 0 ≤ v → ∃ C : ℝ, ∀ u : ℝ, u₀ ≤ u →
      |partialV W u v / partialU W u v| ≤ C)
  p5 : (∀ v : ℝ, 0 ≤ v →
    Tendsto (fun u : ℝ => partialU W u v) atTop atTop ∨
      ∃ L M : ℝ, Tendsto (fun u : ℝ => partialU W u v) atTop (𝓝 L) ∧
        Tendsto (fun u : ℝ => partialUV W u v) atTop (𝓝 M)) ∧
    (∀ u : ℝ, 0 ≤ u →
      Tendsto (fun v : ℝ => partialV W u v) atTop atTop ∨
        ∃ L M : ℝ, Tendsto (fun v : ℝ => partialV W u v) atTop (𝓝 L) ∧
          Tendsto (fun v : ℝ => partialUV W u v) atTop (𝓝 M))

/-- Homogeneous Neumann second differences; for one compartment this is zero. -/
def neumannDiffusion (n : ℕ) (z : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, if i.val + 1 = j.val ∨ j.val + 1 = i.val then z j - z i else 0

/-- The vector field of the spatially discrete reaction–diffusion system on `n` compartments
of width `h = 1/n`: at the state `(u, v)`, its `u`-component in compartment `i` is
`γ f(uᵢ, vᵢ) + n² (D u)ᵢ` and its `v`-component is `γ g(uᵢ, vᵢ) + d n² (D v)ᵢ`, where
`D` is `neumannDiffusion n` and `n² = 1/h²`. -/
def reactionDiffusionField (n : ℕ) (γ d : ℝ) (f g : ℝ × ℝ → ℝ)
    (x : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (fun i => γ * f (x.1 i, x.2 i) + (n : ℝ) ^ 2 * neumannDiffusion n x.1 i,
   fun i => γ * g (x.1 i, x.2 i) + d * (n : ℝ) ^ 2 * neumannDiffusion n x.2 i)

/-- Boundedness and forward global existence for the spatially discrete two-species
reaction–diffusion system admitting a Lyapunov-like function. The number of compartments
is positive, and the one-compartment Neumann operator is zero. Reactions are `C¹` on the
closed nonnegative quadrant; all derivatives of the `C²` function `W` are within that
quadrant. The bound may depend on the initial data, reactions, LLF and discretization.
There is a global nonnegative solution, and the same bound holds for every nonnegative
solution with those initial data on every finite forward interval. Time derivatives at
interval endpoints are taken within the interval. Concentration means `u + v`.

Source: Jacqueline M. Wentz and David M. Bortz, "Boundedness of a Class of Spatially
Discrete Reaction-Diffusion Systems", SIAM Journal on Applied Mathematics 81 (2021),
1870–1892, https://doi.org/10.1137/20m131850x; arXiv:1903.09680, Sections 2–3. -/
public theorem_wanted spatially_discrete_reaction_diffusion_bounded
    (n : ℕ) (hn : 0 < n) (γ d : ℝ) (hγ : 0 < γ) (hd : 0 < d)
    (f g W : ℝ × ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f quadrant) (hg : ContDiffOn ℝ 1 g quadrant)
    (hf_boundary : ∀ v : ℝ, 0 ≤ v → 0 ≤ f (0, v))
    (hg_boundary : ∀ u : ℝ, 0 ≤ u → 0 ≤ g (u, 0))
    (hW : IsLyapunovLike f g W)
    (x₀ : (Fin n → ℝ) × (Fin n → ℝ))
    (hx₀ : ∀ i : Fin n, 0 ≤ x₀.1 i ∧ 0 ≤ x₀.2 i) :
    ∃ B : ℝ, 0 < B ∧
      (∃ x : ℝ → (Fin n → ℝ) × (Fin n → ℝ), x 0 = x₀ ∧
        IsIntegralCurveOn x (fun _ => reactionDiffusionField n γ d f g) (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ i : Fin n,
          0 ≤ (x t).1 i ∧ 0 ≤ (x t).2 i ∧ (x t).1 i + (x t).2 i ≤ B) ∧
      ∀ T : ℝ, 0 < T → ∀ y : ℝ → (Fin n → ℝ) × (Fin n → ℝ),
        y 0 = x₀ →
        IsIntegralCurveOn y (fun _ => reactionDiffusionField n γ d f g) (Set.Icc 0 T) →
        (∀ t ∈ Set.Icc 0 T, ∀ i : Fin n, 0 ≤ (y t).1 i ∧ 0 ≤ (y t).2 i) →
        ∀ t ∈ Set.Icc 0 T, ∀ i : Fin n, (y t).1 i + (y t).2 i ≤ B

end WantedExt.Biology.SpatiallyDiscreteReactionDiffusionWanted
