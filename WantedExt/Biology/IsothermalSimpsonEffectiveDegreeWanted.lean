/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Simpson degree and effective degree of an isothermal graph

Let `G` be a connected weighted graph on `N` vertices with symmetric weights
`w_{ij} = w_{ji} ≥ 0`, no self-loops (`w_{ii} = 0`), isothermal with
`∑_j w_{ij} = 1` for every vertex `i`. The Simpson degree of `i` is
`κ_i = (∑_j w_{ij}^2)^{-1}`. Let `τ_i = 1 + ∑_j w_{ij} τ_{ij}` with
`τ_{ii} = 0` and `τ_{ij} = 1 + ½ ∑_k (w_{ik} τ_{jk} + w_{jk} τ_{ik})` for
`i ≠ j`. The effective degree is
`κ̃ = ∑_i τ_i / ∑_i τ_i κ_i^{-1} = N^2 / ∑_i τ_i κ_i^{-1}`, using
`∑_i τ_i = N^2`.

Recorded here: the Simpson and effective definitions, the coalescence and
remeeting equations as hypotheses, and the Simpson bounds, `∑ τ = N^2`, and
the effective second form as conclusions. Not recorded here: the unweighted
`k`-regular example (`κ_i = k`, `κ̃ = k`), and the probabilistic reading of
`τ` as expected meeting times, which the equations define.

Finiteness is the page's "N vertices" (`Fintype V`); nonemptiness follows from
connectedness. `DecidableEq V` supports the neighbour count.

Sources: B. Allen, G. Lippner, M. A. Nowak, "Evolutionary games on isothermal
graphs", Nature Communications 10 (2019) 5107, Eqs. (1) and (3),
https://doi.org/10.1038/s41467-019-13006-7
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Symmetric

@[expose] public section

namespace WantedExt.Biology.IsothermalSimpsonEffectiveDegreeWanted

open Finset

/-- **Simpson degree.** `κ_i = (∑_j w_{ij}^2)^{-1}` for weights `W` at vertex `i`.

Source: Allen, Lippner and Nowak (2019), Eq. (1). -/
noncomputable def simpsonDegree {V : Type*} [Fintype V] (W : Matrix V V ℝ) (i : V) : ℝ :=
  (∑ j, W i j ^ 2)⁻¹

/-- **Effective degree.** `κ̃ = ∑_i τ_i / ∑_i τ_i κ_i^{-1}`, the `τ`-weighted
harmonic average of the Simpson degrees, for weights `W` and remeeting times `τ`.

Source: Allen, Lippner and Nowak (2019), Eq. (3), first equality. -/
noncomputable def effectiveDegree {V : Type*} [Fintype V] (W : Matrix V V ℝ) (tau : V → ℝ) : ℝ :=
  (∑ i, tau i) / ∑ i, tau i * (simpsonDegree W i)⁻¹

/-- **Simpson degree and effective degree of an isothermal graph.** Let `W` be
weights on a finite vertex type with `w_{ij} ≥ 0`, `W` symmetric, no self-loops,
`∑_j w_{ij} = 1` for every `i`, and positive-weight edges connected. Let `τ`
and `τ_{ij}` satisfy `τ_{ii} = 0`,
`τ_{ij} = 1 + ½ ∑_k (w_{ik} τ_{jk} + w_{jk} τ_{ik})` for `i ≠ j`, and
`τ_i = 1 + ∑_j w_{ij} τ_{ij}`. Then each `κ_i` is the inverse coincidence
probability, at most the neighbour count with equality exactly for equal
weights (and strictly smaller otherwise); `∑_i τ_i = N^2`; and
`κ̃ = N^2 / ∑_i τ_i κ_i^{-1}`.

Sources: Allen, Lippner and Nowak (2019), Eqs. (1) and (3). -/
public theorem_wanted simpson_effectiveDegree
    {V : Type*} [Fintype V] [DecidableEq V]
    (W : Matrix V V ℝ) (tau : V → ℝ) (tauPair : V → V → ℝ)
    (hnonneg : ∀ i j, 0 ≤ W i j)
    (hsymm : W.IsSymm)
    (hdiag : ∀ i, W i i = 0)
    (hrow : ∀ i, ∑ j, W i j = 1)
    (hconn : (SimpleGraph.fromRel fun i j => 0 < W i j).Connected)
    (hcoal_diag : ∀ i, tauPair i i = 0)
    (hcoal_off : ∀ i j, i ≠ j →
      tauPair i j = 1 + (∑ k, (W i k * tauPair j k + W j k * tauPair i k)) / 2)
    (hremeet : ∀ i, tau i = 1 + ∑ j, W i j * tauPair i j) :
    (∀ i,
      ((simpsonDegree W i)⁻¹ = (∑ j, ∑ l, if j = l then W i j * W i l else 0)) ∧
      simpsonDegree W i ≤ #{j | 0 < W i j} ∧
      (simpsonDegree W i = #{j | 0 < W i j} ↔
        ∀ j l, 0 < W i j → 0 < W i l → W i j = W i l) ∧
      ((¬ ∀ j l, 0 < W i j → 0 < W i l → W i j = W i l) →
        simpsonDegree W i < #{j | 0 < W i j})) ∧
    (∑ i, tau i) = (Fintype.card V : ℝ) ^ 2 ∧
    effectiveDegree W tau =
      (Fintype.card V : ℝ) ^ 2 / ∑ i, tau i * (simpsonDegree W i)⁻¹

end WantedExt.Biology.IsothermalSimpsonEffectiveDegreeWanted
