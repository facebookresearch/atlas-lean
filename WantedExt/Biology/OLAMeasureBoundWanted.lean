/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Logic.Embedding.Basic
public import Mathlib.Order.Lattice.Nat

/-! # The OLA measure is bounded by the rSPR distance

For two rooted binary phylogenetic trees, the minimum over leaf orderings of the
Hamming distance between their ordered leaf attachment (OLA) vectors is at most 28
times their rooted subtree prune and regraft (rSPR) distance.
-/

@[expose] public section

namespace WantedExt.Biology.OLAMeasureBoundWanted

/-- A rooted binary phylogenetic tree on the taxa `Fin n`, as a planar tree: `leaf i`
is taxon `i`, and `node l r` joins the clades `l` and `r` under their parent. The
source's root `ρ` (of out-degree one) is the implicit parent of the top node; every
`node` below it has out-degree two. Trees are unordered in the source; the planar
representative affects neither the OLA vectors nor the rSPR distance. -/
inductive PhyloTree (n : ℕ) where
  | leaf : Fin n → PhyloTree n
  | node : PhyloTree n → PhyloTree n → PhyloTree n

/-- The leaves of the tree, left to right. -/
def PhyloTree.leaves {n : ℕ} : PhyloTree n → List (Fin n)
  | .leaf i => [i]
  | .node l r => l.leaves ++ r.leaves

/-- The taxa appearing in the tree. -/
def PhyloTree.taxa {n : ℕ} : PhyloTree n → Finset (Fin n)
  | .leaf i => {i}
  | .node l r => l.taxa ∪ r.taxa

/-- The clusters (clades) of the tree: the taxa below each vertex. -/
def PhyloTree.clusters {n : ℕ} : PhyloTree n → Finset (Finset (Fin n))
  | .leaf i => {{i}}
  | .node l r => insert (l.taxa ∪ r.taxa) (l.clusters ∪ r.clusters)

/-- Every taxon in `Fin n` labels exactly one leaf. -/
def WellFormed {n : ℕ} (T : PhyloTree n) : Prop :=
  T.leaves.Nodup ∧ T.taxa = Finset.univ

/-- The restriction `T|S`: prune the leaves outside `S`, suppressing vertices left
with a single child. This is `none` when no leaf survives. -/
def PhyloTree.restrict {n : ℕ} (T : PhyloTree n) (S : Finset (Fin n)) :
    Option (PhyloTree n) :=
  match T with
  | .leaf i => if i ∈ S then some (.leaf i) else none
  | .node l r =>
    match l.restrict S, r.restrict S with
    | some l', some r' => some (.node l' r')
    | some l', none => some l'
    | none, some r' => some r'
    | none, none => none

/-- The subtree rooted at the sibling of the leaf `x`: the other child subtree of
`x`'s parent. Returns junk when `x` has no sibling in the tree. -/
def PhyloTree.siblingSubtree {n : ℕ} : PhyloTree n → Fin n → PhyloTree n
  | .leaf i, _ => .leaf i
  | .node l r, x =>
    if x ∈ l.leaves then
      match l with
      | .leaf _ => r
      | .node _ _ => l.siblingSubtree x
    else
      match r with
      | .leaf _ => l
      | .node _ _ => r.siblingSubtree x

/-- The taxa of the first `j + 1` ranks under `σ`: `σ⁻¹(0), …, σ⁻¹(j)`. -/
def prefixTaxa {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => k.val ≤ j.val)).map σ.symm.toEmbedding

/-- The least `σ`-rank among the taxa of `T`: the step at which the first leaf below
`T` is adjoined. Returns `0` when `T` has no taxa (junk case). -/
def minRank {n : ℕ} (T : PhyloTree n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((T.taxa.image (fun x => (σ x).val)).sort (· ≤ ·))[0]?.getD 0

/-- The **OLA vector** of `T` under `σ` (Algorithm 1 of the source): coordinate `0`
is `0` and coordinate `1` is `1`; for `j ≥ 2`, adjoin `σ⁻¹(j)` to
`T|{ρ, σ⁻¹(0), …, σ⁻¹(j - 1)}` and record the label of the sibling `s_j` of
`σ⁻¹(j)`: the rank of `s_j` when it is a leaf, and `-(creation step)` of `s_j`
when it is an interior vertex. An interior vertex `.node l r` first appears once
both of its child subtrees contain an adjoined leaf, so its creation step is the
larger of the two children's least ranks, `max (minRank l σ) (minRank r σ)`.
Ranks are `0`-based here (`σ x : Fin n`), where the source uses `1`-based ranks. -/
def olaVector {n : ℕ} (T : PhyloTree n) (σ : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun j =>
    if j.val = 0 then 0
    else if j.val = 1 then 1
    else
      match T.restrict (prefixTaxa σ j) with
      | none => 0
      | some R =>
        let sib := R.siblingSubtree (σ.symm j)
        match sib with
        | .leaf x => ((σ x).val : ℤ)
        | .node l r => (-(max (minRank l σ) (minRank r σ) : ℤ))

/-- The **OLA distance** `d^σ_OLA(T, T')`: the Hamming distance between the OLA
vectors of `T` and `T'` under `σ`. -/
def olaDist {n : ℕ} (σ : Equiv.Perm (Fin n)) (T T' : PhyloTree n) : ℕ :=
  hammingDist (olaVector T σ) (olaVector T' σ)

/-- The **OLA measure** `d*_OLA(T, T')`: the minimum of `d^σ_OLA(T, T')` over all
leaf orderings `σ`. -/
def olaMeasure {n : ℕ} (T T' : PhyloTree n) : ℕ :=
  (Finset.univ.image (fun σ : Equiv.Perm (Fin n) => olaDist σ T T')).min'
    (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ inferInstance ⟨1⟩))

/-- `T'` is obtained from `T` by one **rooted subtree prune and regraft**: for the
pruned clade `A` (a proper nonempty cluster of both `T` and `T'`), the pruned
subtree keeps its shape (`T|A = T'|A`) and the remaining trees agree
(`T|Aᶜ = T'|Aᶜ`), compared by their clusters. With `A` a cluster of both trees
and both restrictions agreeing, `T'` is exactly `T` with the subtree `A` pruned
and regrafted onto the component containing `ρ`. -/
def IsRSPRStep {n : ℕ} (T T' : PhyloTree n) : Prop :=
  WellFormed T ∧ WellFormed T' ∧
    ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ A ∈ T.clusters ∧
      A ∈ T'.clusters ∧
      (T.restrict A).map PhyloTree.clusters
        = (T'.restrict A).map PhyloTree.clusters ∧
      (T.restrict Aᶜ).map PhyloTree.clusters
        = (T'.restrict Aᶜ).map PhyloTree.clusters

/-- `T` is transformed into a tree with the clusters of `T'` by `k` rSPR moves. -/
def RSPRReachIn {n : ℕ} (k : ℕ) (T T' : PhyloTree n) : Prop :=
  ∃ f : Fin (k + 1) → PhyloTree n,
    f 0 = T ∧ (f (Fin.last k)).clusters = T'.clusters ∧
      ∀ i : Fin k, IsRSPRStep (f i.castSucc) (f i.succ)

/-- The **rSPR distance** `d_rSPR(T, T')`: the least number of rSPR moves transforming
`T` into `T'`. -/
noncomputable def rsprDist {n : ℕ} (T T' : PhyloTree n) : ℕ :=
  sInf {k | RSPRReachIn k T T'}

/-- For any two rooted binary phylogenetic trees `T`, `T'` on `n ≥ 1` taxa (singletons
included) there is a leaf ordering `σ` with `d^σ_OLA(T, T') ≤ 28 * d_rSPR(T, T')`,
and hence the OLA measure satisfies `d*_OLA(T, T') ≤ 28 * d_rSPR(T, T')`. Whether
the constant 28 can be lowered is open (Problem 2 of the source).

Source: S. Linz, K. St. John, C. Semple and K. Wicke, "Order-dependent
dissimilarity measures on phylogenetic trees", Journal of Mathematical Biology
92(4) (2026), 53, Theorem 1, Theorem 3, Lemmas 2 and 3, Problem 2,
https://doi.org/10.1007/s00285-026-02373-7 (preprint arXiv:2507.11254). -/
public theorem_wanted olaMeasure_bounded_by_rsprDist (n : ℕ) (T T' : PhyloTree n)
    (hT : WellFormed T) (hT' : WellFormed T') (hn : 1 ≤ n) :
    (∃ σ : Equiv.Perm (Fin n), olaDist σ T T' ≤ 28 * rsprDist T T') ∧
      olaMeasure T T' ≤ 28 * rsprDist T T'

end WantedExt.Biology.OLAMeasureBoundWanted
