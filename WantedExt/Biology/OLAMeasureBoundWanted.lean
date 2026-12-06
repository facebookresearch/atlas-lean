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
public import MathlibExt.Combinatorics.Enumerative.RootedBinaryTreeCount

/-! # The OLA measure is bounded by the rSPR distance

For two rooted binary phylogenetic trees, the minimum over leaf orderings of the
Hamming distance between their ordered leaf attachment (OLA) vectors is at most 28
times their rooted subtree prune and regraft (rSPR) distance. The trees are planar
representatives `PlaneTree (Fin n)` whose leaves are exactly the taxa. The rSPR distance
here is meant to be the same distance as
`WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted.rsprDist` on the
`ρ`-augmented tree, for which the source's Theorem 1 is stated; no declaration here proves
that the two agree.
-/

@[expose] public section

namespace WantedExt.Biology.OLAMeasureBoundWanted

open MathlibExt.Biology.Phylogenetics.TreeCount (PlaneTree)

/-- The taxa appearing in the tree. -/
def taxa {n : ℕ} : PlaneTree (Fin n) → Finset (Fin n)
  | .leaf i => {i}
  | .node l r => taxa l ∪ taxa r

/-- The clusters (clades) of the tree: the taxa below each vertex. -/
def clusters {n : ℕ} : PlaneTree (Fin n) → Finset (Finset (Fin n))
  | .leaf i => {{i}}
  | .node l r => insert (taxa l ∪ taxa r) (clusters l ∪ clusters r)

/-- The restriction `T|S`: prune the leaves outside `S`, suppressing vertices left
with a single child. This is `none` when no leaf survives. -/
def restrict {n : ℕ} (T : PlaneTree (Fin n)) (S : Finset (Fin n)) :
    Option (PlaneTree (Fin n)) :=
  match T with
  | .leaf i => if i ∈ S then some (.leaf i) else none
  | .node l r =>
    match restrict l S, restrict r S with
    | some l', some r' => some (.node l' r')
    | some l', none => some l'
    | none, some r' => some r'
    | none, none => none

/-- The subtree rooted at the sibling of the leaf `x`: the other child subtree of
`x`'s parent. Returns junk when `x` has no sibling in the tree. -/
def siblingSubtree {n : ℕ} : PlaneTree (Fin n) → Fin n → PlaneTree (Fin n)
  | .leaf i, _ => .leaf i
  | .node l r, x =>
    if x ∈ l.leaves then
      match l with
      | .leaf _ => r
      | .node _ _ => siblingSubtree l x
    else
      match r with
      | .leaf _ => l
      | .node _ _ => siblingSubtree r x

/-- The taxa of the first `j + 1` ranks under `σ`: `σ⁻¹(0), …, σ⁻¹(j)`. -/
def prefixTaxa {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) : Finset (Fin n) :=
  (Finset.univ.filter (fun k : Fin n => k.val ≤ j.val)).map σ.symm.toEmbedding

/-- The least `σ`-rank among the taxa of `T`: the step at which the first leaf below
`T` is adjoined. Returns `0` when `T` has no taxa (junk case). -/
def minRank {n : ℕ} (T : PlaneTree (Fin n)) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (((taxa T).image (fun x => (σ x).val)).sort (· ≤ ·))[0]?.getD 0

/-- The **OLA vector** of `T` under `σ` (Algorithm 1 of the source): coordinate `0`
is `0` and coordinate `1` is `1`; for `j ≥ 2`, adjoin `σ⁻¹(j)` to
`T|{ρ, σ⁻¹(0), …, σ⁻¹(j - 1)}` and record the label of the sibling `s_j` of
`σ⁻¹(j)`: the rank of `s_j` when it is a leaf, and `-(creation step)` of `s_j`
when it is an interior vertex. An interior vertex `.node l r` first appears once
both of its child subtrees contain an adjoined leaf, so its creation step is the
larger of the two children's least ranks, `max (minRank l σ) (minRank r σ)`.
Ranks are `0`-based here (`σ x : Fin n`), where the source uses `1`-based ranks, so each
label is the source's label moved one step toward zero (`σ(x) - 1` for a leaf, `-(i - 1)` for
an interior vertex): an injective relabelling, under which `olaDist` is the source's
`d^σ_OLA`. -/
def olaVector {n : ℕ} (T : PlaneTree (Fin n)) (σ : Equiv.Perm (Fin n)) : Fin n → ℤ :=
  fun j =>
    if j.val = 0 then 0
    else if j.val = 1 then 1
    else
      match restrict T (prefixTaxa σ j) with
      | none => 0
      | some R =>
        let sib := siblingSubtree R (σ.symm j)
        match sib with
        | .leaf x => ((σ x).val : ℤ)
        | .node l r => (-(max (minRank l σ) (minRank r σ) : ℤ))

/-- The **OLA distance** `d^σ_OLA(T, T')`: the Hamming distance between the OLA
vectors of `T` and `T'` under `σ`. -/
def olaDist {n : ℕ} (σ : Equiv.Perm (Fin n)) (T T' : PlaneTree (Fin n)) : ℕ :=
  hammingDist (olaVector T σ) (olaVector T' σ)

/-- The **OLA measure** `d*_OLA(T, T')`: the minimum of `d^σ_OLA(T, T')` over all
leaf orderings `σ`. -/
def olaMeasure {n : ℕ} (T T' : PlaneTree (Fin n)) : ℕ :=
  (Finset.univ.image (fun σ : Equiv.Perm (Fin n) => olaDist σ T T')).min'
    (Finset.image_nonempty.mpr (@Finset.univ_nonempty _ inferInstance ⟨1⟩))

/-- `T'` is obtained from `T` by one **rooted subtree prune and regraft**: for the
pruned clade `A` (a proper nonempty cluster of both `T` and `T'`), the pruned
subtree keeps its shape (`T|A = T'|A`) and the remaining trees agree
(`T|Aᶜ = T'|Aᶜ`), compared by their clusters. With `A` a cluster of both trees
and both restrictions agreeing, `T'` is exactly `T` with the subtree `A` pruned
and regrafted onto the component containing `ρ`. Both trees have the taxa `Fin n` as their
leaves, each exactly once. This is meant to be the move of
`WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted.IsRSPRStep` on the
`ρ`-augmented tree; no declaration here proves that they agree. -/
def IsRSPRStep {n : ℕ} (T T' : PlaneTree (Fin n)) : Prop :=
  T.leaves = (Finset.univ : Finset (Fin n)).val ∧
    T'.leaves = (Finset.univ : Finset (Fin n)).val ∧
    ∃ A : Finset (Fin n), A.Nonempty ∧ A ≠ Finset.univ ∧ A ∈ clusters T ∧
      A ∈ clusters T' ∧
      (restrict T A).map clusters = (restrict T' A).map clusters ∧
      (restrict T Aᶜ).map clusters = (restrict T' Aᶜ).map clusters

/-- `T` is transformed into a tree with the clusters of `T'` by `k` rSPR moves. -/
def RSPRReachIn {n : ℕ} (k : ℕ) (T T' : PlaneTree (Fin n)) : Prop :=
  ∃ f : Fin (k + 1) → PlaneTree (Fin n),
    f 0 = T ∧ clusters (f (Fin.last k)) = clusters T' ∧
      ∀ i : Fin k, IsRSPRStep (f i.castSucc) (f i.succ)

/-- The **rSPR distance** `d_rSPR(T, T')`: the least number of rSPR moves transforming
`T` into `T'`. This is meant to be the distance
`WantedExt.Biology.ComputationalBiology.RootedSPRAgreementForestWanted.rsprDist` on the
`ρ`-augmented tree, for which the source's Theorem 1 is stated; no declaration here proves that
they agree. -/
noncomputable def rsprDist {n : ℕ} (T T' : PlaneTree (Fin n)) : ℕ :=
  sInf {k | RSPRReachIn k T T'}

/-- For any two rooted binary phylogenetic trees `T`, `T'` on the taxa `Fin n` (singletons
included), given as planar trees whose leaves are the taxa, each exactly once, there is a leaf
ordering `σ` with `d^σ_OLA(T, T') ≤ 28 * d_rSPR(T, T')`, and hence the OLA measure satisfies
`d*_OLA(T, T') ≤ 28 * d_rSPR(T, T')`. Whether
the constant 28 can be lowered is open (Problem 2 of the source).

Source: S. Linz, K. St. John, C. Semple and K. Wicke, "Order-dependent
dissimilarity measures on phylogenetic trees", Journal of Mathematical Biology
92(4) (2026), 53, Theorem 1, Theorem 3, Lemmas 2 and 3, Problem 2,
https://doi.org/10.1007/s00285-026-02373-7 (preprint arXiv:2507.11254). -/
public theorem_wanted olaMeasure_bounded_by_rsprDist {n : ℕ} (T T' : PlaneTree (Fin n))
    (hT : T.leaves = (Finset.univ : Finset (Fin n)).val)
    (hT' : T'.leaves = (Finset.univ : Finset (Fin n)).val) :
    (∃ σ : Equiv.Perm (Fin n), olaDist σ T T' ≤ 28 * rsprDist T T') ∧
      olaMeasure T T' ≤ 28 * rsprDist T T'

end WantedExt.Biology.OLAMeasureBoundWanted
