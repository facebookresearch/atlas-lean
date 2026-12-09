/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Defs
public import MathlibExt.Combinatorics.SimpleGraph.SpectralExpander

@[expose] public section

namespace MathlibExt.Geometry.ExpanderEuclideanDistortionLowerBoundWanted

open MathlibExt.Combinatorics.SpectralExpander

noncomputable def expansion {V : Type*} (G : SimpleGraph V)
    (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)) : ℝ :=
  sSup {x : ℝ | ∃ u v : V, u ≠ v ∧ x = ‖f u - f v‖ / (G.dist u v : ℝ)}

noncomputable def contraction {V : Type*} (G : SimpleGraph V)
    (f : V → ↥(lp (fun _ : ℕ => ℝ) 2)) : ℝ :=
  sSup {x : ℝ | ∃ u v : V, u ≠ v ∧ x = (G.dist u v : ℝ) / ‖f u - f v‖}

/-- **Logarithmic distortion lower bound for expander graphs in `ℓ₂`.** Fix an integer degree
`d ≥ 3` and a spectral parameter `λ ∈ [0, 1)`. Then there is `c = c(d, λ) > 0` such that every
connected `d`-regular `λ`-spectral expander `G` on `n ≥ 2` vertices, with shortest-path metric
`d_G`, satisfies: every injective `f : V → ℓ₂` has
`(max_{u≠v} ‖f u - f v‖ / d_G u v) (max_{u≠v} d_G u v / ‖f u - f v‖) ≥ c log n`.
The maxima are `sSup` over the pairs `u ≠ v` (equal to the maximum since `V` is finite);
`ℓ₂ = ↥(lp (fun _ : ℕ => ℝ) 2)`; `n = Fintype.card V`; `d_G = SimpleGraph.dist`; regularity and
spectral expansion are `IsSpectralExpander`. `Fintype V` supplies the page's finiteness;
`DecidableEq V` and `DecidableRel G.Adj` are computability instances.

Source: N. Linial, E. London and Y. Rabinovich, *The geometry of graphs and some of its algorithmic
applications*, Combinatorica 15(2) (1995), 215–245, §4, https://doi.org/10.1007/bf01200757.

Source: J. Matoušek, *Lectures on Discrete Geometry*, Springer GTM 212 (2002), Ch. 15, §15.5,
https://doi.org/10.1007/978-1-4613-0039-7. -/
public theorem_wanted expanderEuclideanDistortionLowerBound :
    ∀ (d : ℕ) (lam : ℝ), 3 ≤ d → 0 ≤ lam → lam < 1 →
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card V →
      IsSpectralExpander G d lam →
      ∀ f : V → ↥(lp (fun _ : ℕ => ℝ) 2), Function.Injective f →
      expansion G f * contraction G f ≥ c * Real.log (Fintype.card V : ℝ)

end MathlibExt.Geometry.ExpanderEuclideanDistortionLowerBoundWanted
