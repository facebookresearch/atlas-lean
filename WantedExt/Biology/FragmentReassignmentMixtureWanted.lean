/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Logic.Function.Iterate

/-! # Fragment reassignment by expectation maximization -/

@[expose] public noncomputable section

namespace WantedExt.Biology.FragmentReassignmentMixtureWanted

open scoped BigOperators

/-- Coordinate representation of the standard simplex on transcripts `0, …, K`.
Transcript `0` is the unannotated component. -/
def transcriptSimplex (K : ℕ) : Set (Fin (K + 1) → ℝ) :=
  Set.range (fun s : Convexity.StdSimplex ℝ (Fin (K + 1)) => fun j => s.weights j)

def likelihoodFactor {N K : ℕ} (q : Fin N → Fin (K + 1) → ℝ) (y : Fin N → ℕ)
    (π θ : Fin (K + 1) → ℝ) (i : Fin N) : ℝ :=
  ∑ j, π j * θ j ^ y i * q i j

def posterior {N K : ℕ} (q : Fin N → Fin (K + 1) → ℝ) (y : Fin N → ℕ)
    (π θ : Fin (K + 1) → ℝ) (i : Fin N) (j : Fin (K + 1)) : ℝ :=
  π j * θ j ^ y i * q i j / likelihoodFactor q y π θ i

def proportionUpdate {N K : ℕ} (x : Fin N → Fin (K + 1) → ℝ)
    (a : Fin (K + 1) → ℝ) (j : Fin (K + 1)) : ℝ :=
  ((∑ i, x i j) + a j) / ((∑ i, ∑ k, x i k) + ∑ k, a k)

def reassignmentUpdate {N K : ℕ} (x : Fin N → Fin (K + 1) → ℝ)
    (y : Fin N → ℕ) (b : Fin (K + 1) → ℝ) (j : Fin (K + 1)) : ℝ :=
  ((∑ i, x i j * (y i : ℝ)) + b j) / ((∑ i, (y i : ℝ)) + ∑ k, b k)

def emStep {N K : ℕ} (q : Fin N → Fin (K + 1) → ℝ) (y : Fin N → ℕ)
    (a b : Fin (K + 1) → ℝ)
    (v : (Fin (K + 1) → ℝ) × (Fin (K + 1) → ℝ)) :
    (Fin (K + 1) → ℝ) × (Fin (K + 1) → ℝ) :=
  let x := posterior q y v.1 v.2
  (proportionUpdate x a, reassignmentUpdate x y b)

/-- Statistical convention: a zero coefficient contributes zero, while a positive
coefficient multiplying the logarithm of zero contributes negative infinity. -/
def weightedLog (c z : ℝ) : EReal :=
  (c : EReal) * (ENNReal.ofReal z).log

def completeObjective {N K : ℕ} (x : Fin N → Fin (K + 1) → ℝ)
    (y : Fin N → ℕ) (a b π θ : Fin (K + 1) → ℝ) : EReal :=
  (∑ i, ∑ j, (weightedLog (x i j) (π j) + weightedLog (x i j * (y i : ℝ)) (θ j))) +
    (∑ j, weightedLog (a j) (π j)) + ∑ j, weightedLog (b j) (θ j)

def observedObjective {N K : ℕ} (q : Fin N → Fin (K + 1) → ℝ) (y : Fin N → ℕ)
    (a b π θ : Fin (K + 1) → ℝ) : EReal :=
  (∑ i, (ENNReal.ofReal (likelihoodFactor q y π θ i)).log) +
    (∑ j, weightedLog (a j) (π j)) + ∑ j, weightedLog (b j) (θ j)

/-- Telescope's fragment-reassignment mixture model has normalized E-step posteriors and
simplex-valued M-step updates at every iteration from strictly positive simplex parameters.
A uniquely aligned fragment is assigned to its sole transcript with probability one. Each
M-step globally maximizes the penalized complete-data log objective on both closed simplexes,
and the penalized observed log objective never decreases. For an ambiguous fragment with
constant positive mapping quality on its alignment support, posterior assignments are
proportional to the product of fragment proportions and reassignment weights on that support,
and vanish elsewhere. This is the precise assignment rule underlying the interpretation that
ambiguous fragments are pulled toward loci supported by uniquely aligned fragments.

Mapping support means positive mapping quality. The binary ambiguity indicator is one exactly
when this support contains at least two transcripts. The positive ambiguity-plus-pseudo-count
sum ensures the reassignment update is defined. Objectives use the extended-real statistical
conventions `log 0 = −∞` and `0 * log 0 = 0`, so zero pseudo-counts and zero updated coordinates
are allowed. Positivity of each fragment's likelihood factor persists through iteration;
strict positivity of every parameter coordinate is required only at initialization.

Sources: M. L. Bendall et al., "Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression", PLoS Computational Biology 15 (2019), e1006453,
Methods, "Fragment reassignment mixture model" and "Parameter estimation and fragment
reassignment by EM", https://doi.org/10.1371/journal.pcbi.1006453.
A. P. Dempster, N. M. Laird and D. B. Rubin, "Maximum likelihood from incomplete data via the
EM algorithm", Journal of the Royal Statistical Society, Series B 39 (1977), 1–38,
https://doi.org/10.1111/j.2517-6161.1977.tb01600.x. -/
public theorem_wanted em_updates (N K : ℕ) (hN : 1 ≤ N)
    (q : Fin N → Fin (K + 1) → ℝ) (y : Fin N → ℕ)
    (a b π₀ θ₀ : Fin (K + 1) → ℝ)
    (hq : ∀ i j, 0 ≤ q i j)
    (hsupport : ∀ i, ∃ j, 0 < q i j)
    (hy : ∀ i, (y i = 0 ∨ y i = 1) ∧
      (y i = 1 ↔ ∃ j k, j ≠ k ∧ 0 < q i j ∧ 0 < q i k))
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (hdenom : 0 < (∑ i, (y i : ℝ)) + ∑ j, b j)
    (hπ₀ : π₀ ∈ transcriptSimplex K) (hθ₀ : θ₀ ∈ transcriptSimplex K)
    (hπpos : ∀ j, 0 < π₀ j) (hθpos : ∀ j, 0 < θ₀ j) :
    ∀ n : ℕ,
      let v := (emStep q y a b)^[n] (π₀, θ₀)
      let x := posterior q y v.1 v.2
      let v' := emStep q y a b v
      (∀ i, 0 < likelihoodFactor q y v.1 v.2 i) ∧
      (∀ i, (∀ j, 0 ≤ x i j) ∧ ∑ j, x i j = 1) ∧
      (∀ i j, q i j = 0 → x i j = 0) ∧
      (v'.1 ∈ transcriptSimplex K ∧ v'.2 ∈ transcriptSimplex K) ∧
      (∀ (i : Fin N) (j : Fin (K + 1)),
        0 < q i j → (∀ k, k ≠ j → q i k = 0) → x i j = 1) ∧
      (∀ π θ : Fin (K + 1) → ℝ,
        π ∈ transcriptSimplex K → θ ∈ transcriptSimplex K →
          completeObjective x y a b π θ ≤ completeObjective x y a b v'.1 v'.2) ∧
      observedObjective q y a b v.1 v.2 ≤ observedObjective q y a b v'.1 v'.2 ∧
      (∀ (i : Fin N) (S : Finset (Fin (K + 1))) (c : ℝ),
        y i = 1 → 0 < c → (∀ j, q i j = if j ∈ S then c else 0) →
          ∀ j, x i j = if j ∈ S then v.1 j * v.2 j / (∑ k ∈ S, v.1 k * v.2 k) else 0)

end WantedExt.Biology.FragmentReassignmentMixtureWanted
