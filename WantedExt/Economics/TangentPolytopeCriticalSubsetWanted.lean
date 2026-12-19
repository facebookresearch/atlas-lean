/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import WantedExt.Economics.MenuSupportFunctionsWanted

@[expose] public section

namespace WantedExt.Economics.TangentPolytopeCriticalSubsetWanted

open scoped BigOperators

def isMenu (K : ℕ) (x : Set (Fin K → ℝ)) : Prop :=
  x.Nonempty ∧ IsClosed x ∧
    x ⊆ MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex (Fin K)

def indifference (K : ℕ) (StrictPref : Set (Fin K → ℝ) → Set (Fin K → ℝ) → Prop)
    (x y : Set (Fin K → ℝ)) : Prop :=
  ¬ StrictPref x y ∧ ¬ StrictPref y x

def isCritical (K : ℕ) (StrictPref : Set (Fin K → ℝ) → Set (Fin K → ℝ) → Prop)
    (x' z : Set (Fin K → ℝ)) : Prop :=
  x' ⊆ convexHull ℝ z ∧
    ∀ y, isMenu K y → x' ⊆ convexHull ℝ y → convexHull ℝ y ⊆ convexHull ℝ z →
      indifference K StrictPref y z

def tangentBall (K : ℕ) (c : Fin K → ℝ) (ρ : ℝ) : Set (Fin K → ℝ) :=
  {β ∈ MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex (Fin K) |
    Real.sqrt (∑ k, (β k - c k) ^ 2) ≤ ρ}

def tangentPolytope (K : ℕ) (g : (Fin K → ℝ) → (Fin K → ℝ))
    (xc : Finset (Fin K → ℝ)) : Set (Fin K → ℝ) :=
  {α ∈ MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex (Fin K) |
    ∀ β ∈ xc, ∑ k, g β k * α k ≤ ∑ k, g β k * β k}

/-- **The tangent polytope inherits the finite critical subset.** Let `K ≥ 2` and identify
`Δ(B)` with `MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex (Fin K)`
(reused at `Z = Fin K`), the probability vectors in `Fin K → ℝ`. Let `≻` (`StrictPref`)
be a binary relation on menus (`isMenu K`: nonempty closed subsets of the simplex)
satisfying weak order (`h_asymm` and `h_negTrans`: asymmetry and negative transitivity),
continuity (`h_upperOpen` and `h_lowerOpen`: the upper and lower contour sets are open in
the Hausdorff metric, stated via `Metric.hausdorffDist` balls) and independence
(`h_indep`: `x ≻ x'` implies
`MathlibExt.Economics.MenuSupportFunctionsWanted.menuMixture (Fin K) x z lam ≻
MathlibExt.Economics.MenuSupportFunctionsWanted.menuMixture (Fin K) x' z lam` for
`lam ∈ Set.Ioc 0 1`, where `menuMixture` is `λx + (1 - λ)z`); `indifference` is the
induced `~`. Let `MathlibExt.Economics.MenuSupportFunctionsWanted.tangentSphere (Fin K)`
be `S_K = {s : ∑ s = 0 ∧ ∑ s ^ 2 = 1}`. Let `tangentBall K c ρ` be the sphere `x*`
(`{β ∈ Δ(B) : ‖β - c‖ ≤ ρ}` with `ρ > 0` and centre
`c ∈ MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex (Fin K)` (`hc`),
the norm stated with `Real.sqrt` of the sum of squares), contained in the relative
interior of the simplex (`hStar_sub`, stated with `intrinsicInterior`); let `g` pick,
for each `β` on the relative boundary of `x*` (stated with `intrinsicFrontier`), the
unique `s ∈ S_K` for which `β` is the unique maximizer of `α ↦ ∑ k, s k * α k` over
`x*` (`hg`); let `xc` be a finite set on the relative boundary of `x*` (`hxc_sub`) that
is critical for `x*` (`hxc_crit`, in the sense of `isCritical`: `y ~ z` for every menu
`y` with `x' ⊆ conv(y) ⊆ conv(z)`); and let `tangentPolytope K g xc` be the polytope `x`
cut out by the hyperplanes tangent to `x*` at the points of `xc`. Then `xc` is critical
for `x`, and `x ~ x*`.

Source: E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences",
_Review of Economic Studies_ 76 (2009), 937–971,
https://doi.org/10.1111/j.1467-937X.2009.00560.x, Appendix B, pp. 958–960: the
construction of `S_K`, `σ`, `x*`, `x_c`, `g` and `S*`; equation (B1); Lemma 3 with
Claim 1 and their proofs. -/
theorem_wanted tangentPolytope_inheritsCriticalSubset
    (K : ℕ) (hK : 2 ≤ K)
    (StrictPref : Set (Fin K → ℝ) → Set (Fin K → ℝ) → Prop)
    (h_asymm : ∀ x y, isMenu K x → isMenu K y →
      StrictPref x y → ¬ StrictPref y x)
    (h_negTrans : ∀ x y z, isMenu K x → isMenu K y → isMenu K z →
      ¬ StrictPref x y → ¬ StrictPref y z → ¬ StrictPref x z)
    (h_upperOpen : ∀ x, isMenu K x → ∀ x', isMenu K x' → StrictPref x' x →
      ∃ ε > (0 : ℝ), ∀ x'', isMenu K x'' → Metric.hausdorffDist x'' x' < ε →
        StrictPref x'' x)
    (h_lowerOpen : ∀ x, isMenu K x → ∀ x', isMenu K x' → StrictPref x x' →
      ∃ ε > (0 : ℝ), ∀ x'', isMenu K x'' → Metric.hausdorffDist x'' x' < ε →
        StrictPref x x'')
    (h_indep : ∀ x x' z, isMenu K x → isMenu K x' → isMenu K z →
      StrictPref x x' → ∀ lam ∈ Set.Ioc (0 : ℝ) 1,
        StrictPref
          (MathlibExt.Economics.MenuSupportFunctionsWanted.menuMixture (Fin K) x z lam)
          (MathlibExt.Economics.MenuSupportFunctionsWanted.menuMixture (Fin K) x' z lam))
    (c : Fin K → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hc : c ∈ MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex (Fin K))
    (hStar_sub : tangentBall K c ρ ⊆
      intrinsicInterior ℝ
        (MathlibExt.Economics.MenuSupportFunctionsWanted.lotterySimplex (Fin K)))
    (g : (Fin K → ℝ) → (Fin K → ℝ))
    (hg : ∀ β ∈ intrinsicFrontier ℝ (tangentBall K c ρ),
      g β ∈ MathlibExt.Economics.MenuSupportFunctionsWanted.tangentSphere (Fin K) ∧
      β ∈ tangentBall K c ρ ∧
      (∀ α ∈ tangentBall K c ρ, ∑ k, g β k * α k ≤ ∑ k, g β k * β k) ∧
      (∀ α ∈ tangentBall K c ρ,
        ∑ k, g β k * α k = ∑ k, g β k * β k → α = β) ∧
      ∀ s ∈ MathlibExt.Economics.MenuSupportFunctionsWanted.tangentSphere (Fin K),
        (∀ α ∈ tangentBall K c ρ, ∑ k, s k * α k ≤ ∑ k, s k * β k) →
        (∀ α ∈ tangentBall K c ρ,
          ∑ k, s k * α k = ∑ k, s k * β k → α = β) →
        s = g β)
    (xc : Finset (Fin K → ℝ))
    (hxc_sub : ↑xc ⊆ intrinsicFrontier ℝ (tangentBall K c ρ))
    (hxc_crit : isCritical K StrictPref ↑xc (tangentBall K c ρ)) :
    isCritical K StrictPref ↑xc (tangentPolytope K g xc) ∧
      indifference K StrictPref (tangentPolytope K g xc) (tangentBall K c ρ)

end WantedExt.Economics.TangentPolytopeCriticalSubsetWanted
