/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Neighbor distances and silhouette widths

P. J. Rousseeuw, *Silhouettes: A graphical aid to the interpretation and validation of cluster
analysis*, Journal of Computational and Applied Mathematics 20 (1987), 53–65.
-/

@[expose] public noncomputable section

namespace Cslib.MachineLearning.Clustering

/-- For a finite indexed sample in a pseudometric space and `0 < L < card P`, the sum of
the `L` smallest distances from `X p` to `X q` for `q ≠ p`, divided by `L`. Distinct indices
with identical observations contribute separate zeros; ties retain their multiplicity. -/
def localDensity {P E : Type*} [Fintype P] [PseudoMetricSpace E] (X : P → E)
    (L : {n : ℕ // 0 < n ∧ n < Fintype.card P}) (p : P) : ℝ := by
  classical
  let ds := ((Finset.univ.erase p).val.map (fun q => dist (X p) (X q))).sort (· ≤ ·)
  exact (ds.take L.val).sum / L.val

/-- For every permutation `e` of a finite sample and `0 < L < card P`, the mean of the `L`
nearest other distances at `p` in `X ∘ e` equals the corresponding mean at `e p` in `X`. -/
theorem localDensity_relabel {P E : Type*} [Fintype P] [PseudoMetricSpace E]
    (X : P → E) (e : Equiv.Perm P) (L) (p : P) :
    localDensity (X ∘ e) L p = localDensity X L (e p) := by
  classical
  have h := congrArg Finset.val (Finset.map_erase e.toEmbedding Finset.univ p)
  rw [Finset.map_univ_equiv, Finset.map_val] at h
  simp only [Equiv.toEmbedding_apply] at h
  dsimp only [localDensity, Function.comp_apply]
  rw [← h, Multiset.map_map]
  rfl

/-- Keep precisely the indices `p` for which the mean of the `L` smallest other-index
distances belongs to `cut`, for `0 < L < card P`. Thus `Set.Iio τ` keeps `D(p) < τ`, while
`Set.Iic τ` keeps `D(p) ≤ τ`. -/
def retained {P E : Type*} [Fintype P] [PseudoMetricSpace E] (X : P → E)
    (L : {n : ℕ // 0 < n ∧ n < Fintype.card P}) (cut : Set ℝ) : Finset P := by
  classical exact Finset.univ.filter fun p => localDensity X L p ∈ cut

/-- Mean distance from `X p` to the sample indexed by `s`, `(∑ q ∈ s, dist (X p) (X q)) / |s|`.
The value for `s = ∅` is zero. -/
def meanDistance {P E : Type*} [PseudoMetricSpace E] (X : P → E)
    (p : P) (s : Finset P) : ℝ := (∑ q ∈ s, dist (X p) (X q)) / s.card

/-- Row silhouette `(b − a) / max a b`: `a` is the mean distance to the *other indices* with
label `label p`, and `b` the minimum, over other occupied labels, of the mean distance to that
label's members. A singleton, a sole occupied label, and `a = b = 0` each give zero. -/
def rowSilhouette {P E K : Type*} [Fintype P] [PseudoMetricSpace E] (X : P → E)
    (label : P → K) (p : P) : ℝ := by
  classical
  let own := Finset.univ.filter fun q => label q = label p ∧ q ≠ p
  let others := (Finset.univ.image label).erase (label p)
  exact if own.Nonempty then
    if ho : others.Nonempty then
      let a := meanDistance X p own
      let b := others.inf' ho (fun k => meanDistance X p (Finset.univ.filter (label · = k)))
      (b - a) / max a b
    else 0
  else 0

/-- For `n` indexed observations with `k` occupied labels, return `some ((∑ p, s p) / n)`,
where `s p` is the row silhouette, if `2 ≤ k < n`. Return `none` otherwise. The average
weights observations equally, not clusters equally. -/
def meanSilhouette {P E K : Type*} [Fintype P] [PseudoMetricSpace E] (X : P → E)
    (label : P → K) : Option ℝ := by
  classical
  let n := (Finset.univ.image label).card
  exact if 2 ≤ n ∧ n < Fintype.card P then
    some ((∑ p, rowSilhouette X label p) / Fintype.card P) else none

end Cslib.MachineLearning.Clustering
