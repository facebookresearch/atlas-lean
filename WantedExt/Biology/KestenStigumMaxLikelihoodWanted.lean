/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Tree.WeightedLeafDistance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt

/-!
# Kesten–Stigum phase transition for maximum-likelihood phylogeny inference

The sequence-length requirement of maximum likelihood is logarithmic below the
Kesten–Stigum threshold and polynomial above it.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MeasureTheory
open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

/-- The leaf labels of a rooted subtree. -/
def rtreeLeafset {X : Type*} [DecidableEq X] (t : RTree X) : Finset X :=
  (t.leaves.map Prod.fst).toFinset

/-- The leaf-label sets of a rooted tree and of all its rooted subtrees: the side below the
edge above each subtree. -/
def rtreeClusters {X : Type*} [DecidableEq X] : RTree X → List (Finset X)
  | .leaf x => [{x}]
  | .node _ l _ r => (rtreeLeafset l ∪ rtreeLeafset r) :: (rtreeClusters l ++ rtreeClusters r)

/-- The split set of an unrooted tree: both sides of the bipartition induced by every edge.
All rooted representations of one unrooted leaf-labelled phylogeny — differing by child
swaps or by the choice of root edge — have the same split set, so reconstruction success
and maximum-likelihood output are stated with this quotient. -/
def utreeSplitSet {n : ℕ} (T : UTree (Fin n)) : Finset (Finset (Fin n)) :=
  ((rtreeClusters T.left ++ rtreeClusters T.right).flatMap fun C => [C, Cᶜ]).toFinset

/-- List every branch length of a rooted binary tree. -/
def rtreeEdgeLengths {X : Type*} : RTree X → List ℝ
  | .leaf _ => []
  | .node a l b r => a :: b :: (rtreeEdgeLengths l ++ rtreeEdgeLengths r)

/-- List every branch length of an unrooted binary tree, root edge first. -/
def utreeEdgeLengths {X : Type*} (T : UTree X) : List ℝ :=
  T.len :: (rtreeEdgeLengths T.left ++ rtreeEdgeLengths T.right)

/-- A phylogeny on `n` taxa: an unrooted binary tree whose leaf labels are exactly the
elements of `Fin n`, each occurring once. Every internal vertex then has degree three. -/
def IsPhylogeny {n : ℕ} (T : UTree (Fin n)) : Prop :=
  T.labels.Nodup ∧ ∀ a : Fin n, a ∈ T.labels

/-- The set `𝕐^{(n)}_{f,g}[Δ]` of regular phylogenies with `n` leaves: binary trees with
`n` labelled leaves whose branch lengths lie in `[f, g]` and are multiples of `Δ`. -/
def regPhylo (f g Δ : ℝ) (n : ℕ) : Set (UTree (Fin n)) :=
  {T | IsPhylogeny T ∧
    ∀ w ∈ utreeEdgeLengths T, f ≤ w ∧ w ≤ g ∧ ∃ m : ℕ, w = (m : ℝ) * Δ}

/-- The Kesten–Stigum threshold `g* = ln √2`. On a binary tree with branch length `g`, the
second eigenvalue `θ = e^{-g}` of the transition matrix satisfies `2θ² > 1` exactly when
`g < g*`. -/
noncomputable def kestenStigumThreshold : ℝ := Real.log (Real.sqrt 2)

/-- Flip probability along an edge of weight `w` under the two-state symmetric
(Cavender–Farris–Neyman) model: `(1 - e^{-w}) / 2`. -/
noncomputable def cfnFlip (w : ℝ) : ℝ := (1 - Real.exp (-w)) / 2

/-- Bernoulli law on `Bool` with `P(true) = p`, clamped to `[0, 1]` outside the source
parameter domain. -/
noncomputable def boolPMF (p : ℝ) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ENNReal.ofReal (min (max p 0) 1)
    else ENNReal.ofReal (1 - min (max p 0) 1)) (by
    rw [Fintype.univ_bool, Finset.sum_pair (show (true : Bool) ≠ false by decide)]
    change ENNReal.ofReal _ + ENNReal.ofReal _ = 1
    rw [← ENNReal.ofReal_add (le_min (le_max_right _ _) zero_le_one)
      (sub_nonneg.mpr (min_le_right _ _)), add_sub_cancel]
    exact ENNReal.ofReal_eq_one.mpr rfl)

/-- State at the child end of an edge of weight `w`, given the parent state `b`. -/
noncomputable def edgeStep (w : ℝ) (b : Bool) : PMF Bool :=
  (boolPMF (cfnFlip w)).bind fun flip => PMF.pure (b.xor flip)

/-- Cavender–Farris–Neyman distribution over full leaf-label assignments on a rooted
subtree, given the state at its root. Each side contributes the states of its own leaves. -/
noncomputable def rtreeLeafLaw {X : Type*} [DecidableEq X] (t : RTree X) (b : Bool) :
    PMF (X → Bool) :=
  match t with
  | .leaf _ => PMF.pure fun _ => b
  | .node a l b' r =>
    (edgeStep a b).bind fun bl =>
    (edgeStep b' b).bind fun br =>
    (rtreeLeafLaw l bl).bind fun fl =>
    (rtreeLeafLaw r br).bind fun fr =>
    PMF.pure fun x => if x ∈ l.leaves.map Prod.fst then fl x else fr x

/-- The Cavender–Farris–Neyman leaf-state distribution `𝓓_l[T]`: a uniform state in
`{-1, +1}` (here `Bool`) at the root, propagated toward the leaves with per-edge flip
probability `cfnFlip`, projected to the leaf labels. The root is placed at the root edge;
the source shows the choice of root does not affect this distribution. -/
noncomputable def leafLaw {X : Type*} [DecidableEq X] (T : UTree X) : PMF (X → Bool) :=
  (boolPMF (1 / 2)).bind fun bl =>
  (edgeStep T.len bl).bind fun br =>
  (rtreeLeafLaw T.left bl).bind fun fl =>
  (rtreeLeafLaw T.right br).bind fun fr =>
  PMF.pure fun x => if x ∈ T.left.leaves.map Prod.fst then fl x else fr x

/-- The i.i.d. law of a `k`-site alignment: the `k`-fold product of `𝓓_l[T]`. -/
noncomputable def datasetLaw {n : ℕ} (T : UTree (Fin n)) (k : ℕ) :
    Measure (Fin k → (Fin n → Bool)) :=
  Measure.pi fun _ : Fin k => (leafLaw T).toMeasure

/-- A phylogenetic reconstruction method: for each leaf count `n` and sequence length `k`,
a map from alignments to leaf-labelled topologies, recorded as split sets. Every output
type is inhabited (by the empty split set), including at leaf counts with no phylogeny. -/
abbrev ReconMethod : Type :=
  ∀ (n k : ℕ), (Fin k → (Fin n → Bool)) → Finset (Finset (Fin n))

/-- Success probability of `Ψ` on `T` with `k` sites: the dataset law of outputting the
leaf-labelled topology (split set) of `T`. -/
noncomputable def successProb {n : ℕ} (Ψ : ReconMethod) (T : UTree (Fin n)) (k : ℕ) : ℝ :=
  (datasetLaw T k).real {data | Ψ n k data = utreeSplitSet T}

/-- `Ψ` solves the phylogenetic reconstruction problem on `𝕐_{f,g}[Δ]` with `k` sites at
leaf count `n`: every regular phylogeny is reconstructed with probability at least `1 - δ`
(Definition 2.4 of the source). -/
def SolvesWith (Ψ : ReconMethod) (f g Δ δ : ℝ) (n k : ℕ) : Prop :=
  ∀ T ∈ regPhylo f g Δ n, successProb Ψ T k ≥ 1 - δ

/-- The negative log-likelihood `ℒ_T` of an alignment (the source's (2)), totalized where
Lean's `Real.log` and `ENNReal.toReal` are. -/
noncomputable def negLogLik {n k : ℕ} (T : UTree (Fin n))
    (data : Fin k → (Fin n → Bool)) : ℝ :=
  -∑ i, Real.log ((leafLaw T) (data i)).toReal

/-- A maximum-likelihood estimator over `𝕐^{(n)}_{f,g}[Δ]` at leaf counts `2 ≤ n`: it
outputs the split set of a minimizer of the negative log-likelihood, breaking ties
arbitrarily. Below two leaves there is no regular phylogeny, so the estimator is
unconstrained there. -/
def IsMaxLikelihood (Ψ : ReconMethod) (f g Δ : ℝ) : Prop :=
  ∀ (n k : ℕ) (data : Fin k → (Fin n → Bool)), 2 ≤ n →
    ∃ T ∈ regPhylo f g Δ n, Ψ n k data = utreeSplitSet T ∧
      ∀ T' ∈ regPhylo f g Δ n, negLogLik T data ≤ negLogLik T' data

/-- **Phase transition in the sample complexity of likelihood-based phylogeny inference
(Roch–Sly, Theorem 1).** Fix a discretization `Δ`, branch-length bounds `f ≤ g` (both
multiples of `Δ`) and an error tolerance `0 < δ < 1`, with `0 < Δ < f < g* := ln √2`
where `g*` is the Kesten–Stigum threshold. For every maximum-likelihood estimator `ΨML`
(a minimizer of the likelihood over `𝕐^{(n)}_{f,g}[Δ]`, ties broken arbitrarily),
`⌈κ * log n⌉₊` i.i.d. sites suffice to solve the reconstruction problem at every leaf
count `n ≥ 2` when `g < g*`, for some constant `κ`, and `n ^ K` sites suffice when
`g ≥ g*`, for some `K : ℕ`. The hypotheses that `f` and `g` are multiples of `Δ` and
that `δ < 1` are the source's standing assumptions (Definitions 2.2 and 2.4).
Reconstruction success is compared up to unrooted leaf-labelled isomorphism via split
sets. (Background, not formalized: the logarithmic rate is optimal up to constants for
any method.)

Source: S. Roch and A. Sly, "Phase transition in the sample complexity of
likelihood-based phylogeny inference", arXiv:1508.01964 (2015), Section 1 (prior bounds,
Steel's conjecture and the Kesten–Stigum threshold), Section 2 (Definitions 2.1–2.4,
equation (2), Theorem 1), Section 3 (combinatorial-vs-statistical distance bound),
https://doi.org/10.48550/arXiv.1508.01964. Published version: Probability Theory and
Related Fields 169 (2017), 3–62, https://doi.org/10.1007/s00440-017-0793-x. -/
public theorem_wanted mlSeqLength_kestenStigum
    (Δ f g δ : ℝ) (hΔ : 0 < Δ) (hf : Δ < f)
    (hfstar : f < kestenStigumThreshold) (hfg : f ≤ g)
    (hfΔ : ∃ kf : ℕ, f = (kf : ℝ) * Δ) (hgΔ : ∃ kg : ℕ, g = (kg : ℝ) * Δ)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (ΨML : ReconMethod) (hML : IsMaxLikelihood ΨML f g Δ) :
    (g < kestenStigumThreshold →
      ∃ κ : ℝ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n ⌈κ * Real.log (n : ℝ)⌉₊) ∧
    (kestenStigumThreshold ≤ g →
      ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n (n ^ K))

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
