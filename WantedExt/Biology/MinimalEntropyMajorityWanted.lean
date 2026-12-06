/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Preorder.Chain

/-! # Minimal-entropy reduction to a majority on a taxonomy tree -/

@[expose] public section

namespace WantedExt.Biology.MinimalEntropyMajorityWanted

open scoped BigOperators

/-- Number of occurrences of a taxon in the annotation tuple. -/
noncomputable def multiplicity {X : Type*} {N : ℕ} (A : Fin N → X) (z : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => A i = z).card

/-- The empirical probability of `z` in `A`: the multiplicity of `z` divided by the tuple length
`N` (`0` for the empty tuple). -/
noncomputable def empiricalProbability {X : Type*} {N : ℕ}
    (A : Fin N → X) (z : X) : ℝ :=
  (multiplicity A z : ℝ) / (N : ℝ)

/-- Shannon entropy in nats, summed over the distinct annotations. -/
noncomputable def entropy {X : Type*} {N : ℕ} (A : Fin N → X) : ℝ := by
  classical
  exact ∑ z ∈ Finset.univ.image A, Real.negMulLog (empiricalProbability A z)

/-- Comparable annotations must be equal; repeated annotations are permitted. -/
def Consistent {X : Type*} [PartialOrder X] {N : ℕ} (A : Fin N → X) : Prop :=
  ∀ i j, A i ≤ A j → A i = A j

/-- Every reduced annotation is an ancestor of its original annotation. -/
def IsReduction {X : Type*} [PartialOrder X] {N : ℕ}
    (A B : Fin N → X) : Prop :=
  ∀ i, B i ≤ A i

/-- The taxon accounts for at least an `α` fraction of the annotations. -/
def IsMajority {X : Type*} {N : ℕ} (α : ℝ) (A : Fin N → X) (x : X) : Prop :=
  α * (N : ℝ) ≤ (multiplicity A x : ℝ)

/-- A consistent, nonempty annotation tuple on a rooted taxonomy tree admits a consistent
ancestor reduction with an `α`-majority that minimizes the absolute entropy change among
all consistent ancestor reductions having an `α`-majority. An optimum collapses all original
annotations in the subtree of its majority taxon to that taxon and leaves every annotation
outside the subtree unchanged.

Hanson et al. work on the finite NCBI taxonomy tree; here the ancestor order is any partial
order with the root below every node in which the ancestors of each node form a chain. The
subtree at `x` consists of nodes `z` with `x ≤ z`. Entropy uses natural logarithms and finite
annotation support. The bounds `1 / 2 < α ≤ 1` are the range Hanson et al. give in Section 2.1
after Definition 2; `N > 0` ensures a nonempty empirical distribution. Hanson et al. state
Proposition 1 for an arbitrary annotation tuple; this statement assumes the tuple consistent.

Source: N. W. Hanson, K. M. Konwar and S. J. Hallam, "LCA*: an entropy-based measure for
taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016), 3535–3542,
Section 2.1, Definitions 1–3, Equation (1) and Proposition 1,
https://doi.org/10.1093/bioinformatics/btw400. -/
public theorem_wanted exists_minimalEntropy_majority_subtree_reduction
    (X : Type*) [PartialOrder X] (root : X)
    (hroot : ∀ x : X, root ≤ x)
    (htree : ∀ x : X, IsChain (· ≤ ·) (Set.Iic x))
    (N : ℕ) (hN : 0 < N) (A : Fin N → X) (hA : Consistent A)
    (α : ℝ) (hα : 1 / 2 < α) (hα_one : α ≤ 1) :
    ∃ (x : X) (B : Fin N → X),
      IsReduction A B ∧ Consistent B ∧ IsMajority α B x ∧
      (∀ C : Fin N → X, IsReduction A C → Consistent C →
        (∃ y : X, IsMajority α C y) →
        |entropy A - entropy B| ≤ |entropy A - entropy C|) ∧
      (∀ i : Fin N, (x ≤ A i → B i = x) ∧ (¬ x ≤ A i → B i = A i))

end WantedExt.Biology.MinimalEntropyMajorityWanted
