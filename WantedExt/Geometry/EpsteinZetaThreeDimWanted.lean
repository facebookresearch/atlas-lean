/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import PhyslibExt.CondensedMatter.Crystallography.BravaisLattice

@[expose] public section

open scoped BigOperators

namespace MathlibExt.Geometry.EpsteinZetaThreeDimWanted

noncomputable def epsteinTerm (p : EuclideanSpace ℝ (Fin 3)) (s : ℂ) : ℂ :=
  Complex.exp (-s * Complex.log (‖p‖ : ℂ))

noncomputable def epsteinZetaSeries (Λ : Crystallography.BravaisLattice) (s : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑' p : {p : EuclideanSpace ℝ (Fin 3) // p ∈ Λ.lattice ∧ p ≠ 0},
    epsteinTerm ↑p s

/-- **Meromorphic continuation of the three-dimensional Epstein zeta function.** Let `Λ` be a
three-dimensional Bravais lattice of covolume one, so `|det B| = 1` for its basis matrix `B`.
With `|p|` the Euclidean norm and `|p| ^ (-s) = exp (-s * log |p|)` for `p ≠ 0`, the Epstein zeta
series `Z Λ s = (1 / 2) * ∑' p ∈ Λ ∖ {0}, |p| ^ (-s)` converges absolutely for `3 < s.re`. It
extends to a meromorphic function `F` on all of `ℂ`: `F` agrees with the series for `3 < s.re`,
is holomorphic on `{3}ᶜ`, and has a simple pole at `s = 3` (order `-1`). The continuation is
unique off the pole: any two such continuations agree on `{3}ᶜ`. In particular the value at
`s = 1` is the value `F 1` of the continuation.

Source: Xavier Blanc and Mathieu Lewin, *The crystallization conjecture: a review*, EMS Surv.
Math. Sci. **2** (2015), 255–306, §2.5, equations (26), (29), and (32)–(34),
https://doi.org/10.4171/EMSS/13. -/
public theorem_wanted epsteinZeta_threeDim_meromorphicContinuation
    (Λ : Crystallography.BravaisLattice) (hvol : |Λ.basisMatrix.det| = 1) :
    (∀ s : ℂ, 3 < s.re →
      Summable (fun p : {p : EuclideanSpace ℝ (Fin 3) // p ∈ Λ.lattice ∧ p ≠ 0} =>
        (1 / 2 : ℂ) * epsteinTerm ↑p s)) ∧
    ∃ F : ℂ → ℂ, MeromorphicOn F Set.univ ∧
      (∀ s : ℂ, 3 < s.re → F s = epsteinZetaSeries Λ s) ∧
      AnalyticOnNhd ℂ F {3}ᶜ ∧ meromorphicOrderAt F 3 = -1 ∧
      ∀ G : ℂ → ℂ, MeromorphicOn G Set.univ →
        (∀ s : ℂ, 3 < s.re → G s = epsteinZetaSeries Λ s) →
        AnalyticOnNhd ℂ G {3}ᶜ → Set.EqOn G F {3}ᶜ

end MathlibExt.Geometry.EpsteinZetaThreeDimWanted
