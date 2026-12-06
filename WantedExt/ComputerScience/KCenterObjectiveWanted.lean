/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.KCenterDefs
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.WithBot

@[expose] public section

open scoped NNReal

namespace MetaMathlibExt.KCenterObjective

/-- The covering radius `r(S) = max_{v ∈ V} min_{c ∈ S} d(v, c)`.
The empty demand set has radius zero; a nonempty demand set with no centers has
radius `⊤`. For nonempty finite `V` and `S`, this is the usual real-valued radius. -/
noncomputable def radius {α : Type*} (d : α → α → ℝ≥0)
    (V S : Finset α) : WithTop ℝ≥0 :=
  V.sup fun v => S.inf fun c => (d v c : WithTop ℝ≥0)

/-- The optimum `r*_k`, minimizing the radius over all `S ⊆ V` with `S.card ≤ k`. -/
noncomputable def optimum {α : Type*} (d : α → α → ℝ≥0)
    (V : Finset α) (k : ℕ) : WithTop ℝ≥0 :=
  (V.powerset.filter fun S => S.card ≤ k).inf (radius d V)

/-- The page's metric refinement: symmetry, zero diagonal, and the triangle
inequality on `V`. These are pseudometric laws, allowing distinct points at distance zero. -/
def HasPseudometricLaws {α : Type*} (d : α → α → ℝ≥0) (V : Finset α) : Prop :=
  (∀ v ∈ V, ∀ w ∈ V, d v w = d w v) ∧
    (∀ v ∈ V, d v v = 0) ∧
    ∀ v ∈ V, ∀ w ∈ V, ∀ u ∈ V, d v u ≤ d v w + d w u

/-- The k-center objective on a finite point set with nonnegative real costs and
`k ≥ 1` has a center set `S ⊆ V` of size at most `k` attaining the finite optimum
`r*_k`. The radius is the largest nearest-center distance, as defined by `radius`.
Metric k-center additionally requires `HasPseudometricLaws`; the objective does not.
The empty-set conventions in `radius` make the definitions total without requiring
nonemptiness; on nonempty `V`, a finite-radius solution necessarily has a center.

Sources: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*,
Cambridge University Press, 2011; T. F. Gonzalez, "Clustering to Minimize the Maximum
Intercluster Distance", *Theoretical Computer Science* 38, 1985. -/
public theorem_wanted exists_optimal_centers {α : Type*} (d : α → α → ℝ≥0)
    (V : Finset α) (k : ℕ) (hk : 1 ≤ k) :
    ∃ S : Finset α, S ⊆ V ∧ S.card ≤ k ∧
      radius d V S = optimum d V k ∧ optimum d V k < ⊤

end MetaMathlibExt.KCenterObjective
