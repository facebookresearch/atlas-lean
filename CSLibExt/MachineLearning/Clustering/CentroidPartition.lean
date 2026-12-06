/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.KMeans

/-! # Nonempty clusters with nearest arithmetic centroids -/

@[expose] public noncomputable section

namespace Cslib.MachineLearning.KMeans

/-- A partition of a finite index set into nonempty clusters in a real inner product space.
Each center is its members' arithmetic mean, and every point is at least as close to its
assigned center as to any other. Ties are allowed; global optimality is not required. -/
structure CentroidPartition {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : P → E) (keep : Finset P) (K : Type*) where
  /-- One label in `K` for every index in `keep`. -/
  label : {p // p ∈ keep} → K
  /-- Every label occurs at least once among the retained indices. -/
  onto : Function.Surjective label
  /-- The point representing each cluster in the ambient space. -/
  center : K → E
  /-- `center k = (∑ p ∈ Sₖ, X p) / |Sₖ|` in vector notation, where `Sₖ` is the `k`-fiber. -/
  center_eq : ∀ k, letI := Classical.decEq K
    let members := Finset.univ.filter (fun p => label p = k)
    center k = centroid (fun p => X p.val) members
  /-- `dist (X p) (center (label p)) ≤ dist (X p) (center k)` for every retained `p` and `k`. -/
  nearest : ∀ p k, dist (X p.val) (center (label p)) ≤ dist (X p.val) (center k)

/-- For labels `Fin n`, a centroid partition satisfies `KMeans.Nearest`: for every retained
point and center, its assigned-center norm distance is at most that center's distance. -/
theorem CentroidPartition.kmeansNearest {P E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : P → E} {keep : Finset P} {n : ℕ} (A : CentroidPartition X keep (Fin n)) :
    Nearest (fun p => X p.val) A.center A.label := by
  intro p k
  simpa only [dist_eq_norm] using A.nearest p k

end Cslib.MachineLearning.KMeans
