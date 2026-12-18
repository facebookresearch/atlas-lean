/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.BasicEconomy
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-!
# Adapted norms and quadratic concavity in a basic economy

The candidate norm is a separating real seminorm. Its topology is not installed as the
ambient topology: in particular, the derivatives still take values in the original dual.
-/

@[expose] public section

namespace WantedExt.Economics.BasicEconomyWanted

/-- For a basic economy with utility profile `u` and endowments `e`, let `I` be the
order interval from zero to the total endowment. Fix a utility `U` on the positive cone
(represented by a total function), a subset `Y` of that cone, and a norm `p` on the
commodity space. The two predicates below are specified separately by equivalences.
In each, `D x` is a continuous linear functional for the economy's topology giving the
right derivative of `U` along every ray from `x` that stays in the cone for small
positive steps. Derivative conditions are imposed only at points of `Y`.

* `p` is adapted to `U` on `Y` when these derivatives exist, the norm topology agrees
  with the economy's topology on `I`, and there are real constants `B, C` with
  `|D x z| ≤ B p(z)` for `x ∈ Y` and all commodities `z`, and
  `|D x z - D y z| ≤ C p(x - y)` for `x, y ∈ Y` and `z ∈ I`.
* `U` is quadratically concave on `Y` relative to `p` when it is concave on the
  positive cone, these derivatives exist, and some `K > 0` gives
  `U y ≤ U x + D x (y - x) - K p(y - x)²` for every `x, y ∈ Y`.

Source: [C. Shannon and W. R. Zame, *Quadratic Concavity and Determinacy of Equilibrium*
(§2, n. 6, p. 6; §3, definitions on pp. 9–10)][shannonZame1999quadratic]. -/
def_wanted adaptedNormAndQuadraticConcavity {m : ℕ} {X : Type*} [Lattice X]
    [AddCommGroup X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [τ : TopologicalSpace X] [T2Space X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] (u : Fin m → X → ℝ) (e : Fin m → X)
    (_hbasic : (basicEconomyPredicates m X u e).IsBasic)
    (U : X → ℝ) (Y : Set X) (_hY : Y ⊆ positiveCone X)
    (p : Seminorm ℝ X) (_hp : ∀ x, p x = 0 → x = 0) :
    let I := Set.Icc (0 : X) (totalEndowment m X e)
    let incl := fun x : I => (x : X)
    let τp := p.toAddGroupSeminorm.toSeminormedAddGroup.toUniformSpace.toTopologicalSpace
    { IsAdaptedNorm : Prop // IsAdaptedNorm ↔
      TopologicalSpace.induced incl τp = TopologicalSpace.induced incl τ ∧
      ∃ (D : X → X →L[ℝ] ℝ) (B C : ℝ),
        (∀ x ∈ Y, HasPositiveConeRayDerivAt X U (D x) x) ∧
        (∀ x ∈ Y, ∀ z : X, |D x z| ≤ B * p z) ∧
        ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ I, |D x z - D y z| ≤ C * p (x - y) } ×
    { IsQuadraticallyConcave : Prop // IsQuadraticallyConcave ↔
      ConcaveOn ℝ (positiveCone X) U ∧
      ∃ (D : X → X →L[ℝ] ℝ) (K : ℝ), 0 < K ∧
        (∀ x ∈ Y, HasPositiveConeRayDerivAt X U (D x) x) ∧
        ∀ x ∈ Y, ∀ y ∈ Y, U y ≤ U x + D x (y - x) - K * p (y - x) ^ 2 }

end WantedExt.Economics.BasicEconomyWanted
