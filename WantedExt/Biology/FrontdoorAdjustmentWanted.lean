/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.GraphicalModels.Identifiability
public import CSLibExt.MachineLearning.GraphicalModels.DoCalculus
public import WantedExt.Biology.BackdoorAdjustmentWanted

@[expose] public section

namespace WantedExt.Biology.FrontdoorAdjustmentWanted

open Cslib.MachineLearning.GraphicalModels Convexity Finset
open WantedExt.Biology.BackdoorAdjustmentWanted

open Classical in
/-- **Front-door adjustment.** In a finite causal DAG with finite nonempty node-specific
state spaces `α k`, `cpt` gives a normalized nonnegative table for every parent assignment,
including unsupported ones. Observations have the product law `G.joint` of the tagged
network `taggedBayesNet α pa cpt`; the causal intervention `do(X = x)` is
`G.intervene X ⟨X, x⟩` (the arrows into `X` are deleted and `X` has the point mass at `x`).

Let `X` and `Y` be nodes and `Z` a set of nodes containing neither (`X ≠ Y` then follows from
the interception condition below). Assume `Z` satisfies the front-door criterion
`BayesNet.FrontdoorCriterion` relative to `(X, Y)`: `Z` intercepts every directed path from
`X` to `Y`; every simple skeleton path (distinct nodes) from `X` to a node of `Z` that begins
with an arrow into `X` is blocked by `∅`; and every simple skeleton path from a node of `Z` to
`Y` that begins with an arrow into that node is blocked by `{X}`. Blocking is that of
`BayesNet.PathBlocked`: some three consecutive nodes are blocked, a noncollider by lying in
the conditioning set, a collider by neither it nor a descendant lying in it; so a path with
fewer than three nodes is never blocked. Assume positivity
`P(X = x', Z = z) > 0` for every value `x'` of `X` and every joint value `z` of `Z`. Then for
every value `x` of `X` and `y` of `Y`,
`Pᵈᵒ(X=x)(Y=y) = ∑_z P(X=x, Z=z) / P(X=x) · ∑_{x'} P(X=x', Y=y, Z=z) / P(X=x', Z=z) · P(X=x')`,
the sums running over all `z` in the product of the state spaces of `Z` (a single empty
assignment when `Z = ∅`) and over all values `x'` of `X`. Positivity makes every
denominator positive (`P(X = x) = ∑_z P(X = x, Z = z)`), so no `a / 0 = 0` convention is
used. The variables outside `{X, Y} ∪ Z` are unrestricted: they may include unobserved
confounders.

The tagged encoding assigns zero probability to incorrectly tagged configurations, both
observationally and under interventions at original states, so the sums over typed
configurations recover the original heterogeneous-state probabilities. The criterion is
that of `BayesNet.frontdoor_adjustment`.

Source: J. Pearl, "Causal diagrams for empirical research", Biometrika 82(4) (1995),
669–688, §3.2, Theorem 2 and equation (9), https://doi.org/10.1093/biomet/82.4.669. The
source states the criterion with "no back-door path between X and Z"; here it is read, as on
the page, as no unblocked such path. The positivity hypothesis is stated here for every
`x'` and `z`; the source theorem states none explicitly, and its Definition 4 refers to
positive distributions. -/
public theorem_wanted frontdoor_adjustment {n : ℕ} (α : Fin n → Type*)
    [∀ k, Fintype (α k)] [∀ k, Nonempty (α k)]
    (pa : (k : Fin n) → Finset (Fin k))
    (cpt : (k : Fin n) → ((j : pa k) → α (Fin.castLE k.2.le j.1)) →
      StdSimplex ℝ (α k))
    (X Y : Fin n) (Z : Finset (Fin n)) (hXZ : X ∉ Z) (hYZ : Y ∉ Z) :
    letI : Nonempty (Σ k, α k) := ⟨⟨X, Classical.arbitrary (α X)⟩⟩
    let G := taggedBayesNet α pa cpt
    let P := fun s : (k : Fin n) → α k => G.joint (fun k => ⟨k, s k⟩)
    ∀ (hfront : G.FrontdoorCriterion X Y Z)
      (hpos : ∀ (x' : α X) (z : (k : Z) → α k.1),
        0 < ∑ s with s X = x' ∧ (fun k : Z => s k.1) = z, P s),
    ∀ (x : α X) (y : α Y),
      (∑ s : (k : Fin n) → α k with s Y = y,
        (G.intervene X ⟨X, x⟩).joint (fun k => ⟨k, s k⟩)) =
        ∑ z : (k : Z) → α k.1,
          ((∑ s with s X = x ∧ (fun k : Z => s k.1) = z, P s) /
              ∑ s with s X = x, P s) *
            ∑ x' : α X,
              ((∑ s with s X = x' ∧ s Y = y ∧ (fun k : Z => s k.1) = z, P s) /
                  ∑ s with s X = x' ∧ (fun k : Z => s k.1) = z, P s) *
                ∑ s with s X = x', P s

end WantedExt.Biology.FrontdoorAdjustmentWanted
