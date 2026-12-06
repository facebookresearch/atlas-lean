/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Order.Filter.Extr

@[expose] public noncomputable section

namespace WantedExt.Biology.MaxDiversitySoftClusteringWanted

open Finset Filter Real
open scoped RealInnerProductSpace Topology

def oneHot {B : ℕ} (b : Fin B) : Fin B → ℝ := Pi.single b 1

/-- Counts may use all cells or a fixed set of other cells. -/
def observed {N B K : ℕ} (s : Finset (Fin N)) (batch : Fin N → Fin B)
    (R : Fin K → Fin N → ℝ) (b : Fin B) (k : Fin K) : ℝ :=
  ∑ i ∈ s.filter (fun i => batch i = b), R k i

def expected {N B K : ℕ} (s : Finset (Fin N)) (batch : Fin N → Fin B)
    (R : Fin K → Fin N → ℝ) (b : Fin B) (k : Fin K) : ℝ :=
  ((univ.filter (fun i => batch i = b)).card : ℝ) / N * ∑ i ∈ s, R k i

/-- Count-scale relative entropy; an empty batch contributes zero. -/
def dependence {N B K : ℕ} (batch : Fin N → Fin B) (R : Fin K → Fin N → ℝ) : ℝ :=
  ∑ b, ∑ k, observed univ batch R b k *
    log (observed univ batch R b k / expected univ batch R b k)

def Feasible {N K d : ℕ} (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (Y : Fin K → EuclideanSpace ℝ (Fin d)) (R : Fin K → Fin N → ℝ) : Prop :=
  (∀ i, ‖Z i‖ = 1) ∧ (∀ k, ‖Y k‖ = 1) ∧
    (∀ k i, 0 < R k i) ∧ (∀ i, ∑ k, R k i = 1)

def objective {N B K d : ℕ} (σ θ : ℝ) (batch : Fin N → Fin B)
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin K → EuclideanSpace ℝ (Fin d))
    (R : Fin K → Fin N → ℝ) : ℝ :=
  (∑ i, ∑ k, R k i * ‖Z i - Y k‖ ^ 2) -
    σ * (∑ i, ∑ k, negMulLog (R k i)) + σ * θ * dependence batch R

/-- The joint constrained optimization problem, using full assignment-dependent counts. -/
def IsClusteringMinimizer {N B K d : ℕ} (σ θ : ℝ) (batch : Fin N → Fin B)
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin K → EuclideanSpace ℝ (Fin d))
    (R : Fin K → Fin N → ℝ) : Prop :=
  Feasible Z Y R ∧ IsMinOn (fun p => objective σ θ batch Z p.1 p.2)
    {p | Feasible Z p.1 p.2} (Y, R)

def frozenLoss {K d : ℕ} (σ θ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (Y : Fin K → EuclideanSpace ℝ (Fin d)) (o e r : Fin K → ℝ) : ℝ :=
  (∑ k, r k * (2 * (1 - ⟪Y k, z⟫) + σ * θ * log (o k / e k))) -
    σ * ∑ k, negMulLog (r k)

def assignmentWeight {K d : ℕ} (σ θ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (Y : Fin K → EuclideanSpace ℝ (Fin d)) (o e : Fin K → ℝ) (k : Fin K) : ℝ :=
  exp (-(2 * (1 - ⟪Y k, z⟫)) / σ) * (e k / o k) ^ θ

def assignment {K d : ℕ} (σ θ : ℝ) (z : EuclideanSpace ℝ (Fin d))
    (Y : Fin K → EuclideanSpace ℝ (Fin d)) (o e : Fin K → ℝ) (k : Fin K) : ℝ :=
  assignmentWeight σ θ z Y o e k / ∑ j, assignmentWeight σ θ z Y o e j

def nearest {K d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    (Y : Fin K → EuclideanSpace ℝ (Fin d)) : Finset (Fin K) := by
  classical
  exact univ.filter (fun k => ∀ j, ‖z - Y k‖ ^ 2 ≤ ‖z - Y j‖ ^ 2)

def resultant {N d : ℕ} (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (r : Fin N → ℝ) : EuclideanSpace ℝ (Fin d) := ∑ i, r i • Z i

def centroidLoss {N d : ℕ} (Z : Fin N → EuclideanSpace ℝ (Fin d))
    (r : Fin N → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i, r i * ‖Z i - y‖ ^ 2

/-- Maximum-diversity soft clustering has the stated full-count objective and the unique
entropy-regularized assignment update with counts frozen, together with the spherical centroid
update. A batch function represents one-hot labels. Counts from other cells are the instance
`s = univ.erase i` of `observed` and `expected`, retaining the full-data batch frequencies.
The selected batch row must have positive counts, which can fail for a singleton batch after
removing its cell. Other batch rows may be empty.

At zero diversity weight and fixed embeddings and centroids, the low-temperature limit is
uniform on all nearest centroids, hence one-hot when the nearest centroid is unique; the
high-temperature limit is uniform on all clusters. Normalization requires a nonzero resultant;
when it vanishes, every unit centroid has the same loss. These are individual update statements,
not convergence or global optimality of alternating updates for the joint problem.

Source: I. Korsunsky, N. Millard, J. Fan et al., "Fast, sensitive and accurate integration of
single-cell data with Harmony", Nature Methods 16 (2019), 1289–1296, Supplementary Note 1,
Section 2, Equations (1)–(8), Algorithm 2, https://doi.org/10.1038/s41592-019-0619-0. -/
public theorem_wanted maximumDiversitySoftClustering
    (N B K d : ℕ) (hN : 0 < N) (hK : 0 < K) (σ θ : ℝ)
    (hσ : 0 < σ) (hθ : 0 ≤ θ) (batch : Fin N → Fin B)
    (Z : Fin N → EuclideanSpace ℝ (Fin d)) (Y : Fin K → EuclideanSpace ℝ (Fin d))
    (R : Fin K → Fin N → ℝ) (h : Feasible Z Y R) :
    dependence batch R = ∑ i, ∑ k, R k i *
      dotProduct (oneHot (batch i))
        (fun b => log (observed univ batch R b k / expected univ batch R b k)) ∧
    (0 ≤ dependence batch R ∧ (dependence batch R = 0 ↔
      ∀ b k, observed univ batch R b k = expected univ batch R b k)) ∧
    (∀ i k, 2 * (1 - ⟪Y k, Z i⟫) = ‖Z i - Y k‖ ^ 2) ∧
    objective σ θ batch Z Y R = ∑ i, ∑ k,
      (R k i * (2 * (1 - ⟪Y k, Z i⟫)) + σ * R k i * log (R k i) +
        σ * θ * R k i * dotProduct (oneHot (batch i))
          (fun b => log (observed univ batch R b k / expected univ batch R b k))) ∧
    objective σ 0 batch Z Y R = ∑ i,
      frozenLoss σ 0 (Z i) Y (fun _ => 1) (fun _ => 1) (fun k => R k i) ∧
    (∀ (i : Fin N) (O E : Fin B → Fin K → ℝ),
      (∀ k, 0 < O (batch i) k) → (∀ k, 0 < E (batch i) k) →
      let r := assignment σ θ (Z i) Y (O (batch i)) (E (batch i))
      (∀ k, 0 < r k) ∧ (∑ k, r k = 1) ∧
      (∀ p : Convexity.StdSimplex ℝ (Fin K),
        frozenLoss σ θ (Z i) Y (O (batch i)) (E (batch i)) r ≤
          frozenLoss σ θ (Z i) Y (O (batch i)) (E (batch i)) p.weights ∧
        (frozenLoss σ θ (Z i) Y (O (batch i)) (E (batch i)) r =
          frozenLoss σ θ (Z i) Y (O (batch i)) (E (batch i)) p.weights ↔
            ∀ k, p.weights k = r k)) ∧
      (∀ k, r k =
        (exp (-(2 * (1 - ⟪Y k, Z i⟫)) / σ) *
          ∏ b, (E b k / O b k) ^ (θ * oneHot (batch i) b)) /
        ∑ j, exp (-(2 * (1 - ⟪Y j, Z i⟫)) / σ) *
          ∏ b, (E b j / O b j) ^ (θ * oneHot (batch i) b)) ∧
      (∀ k, E (batch i) k < O (batch i) k →
        (E (batch i) k / O (batch i) k) ^ θ ≤ 1 ∧
          (0 < θ → (E (batch i) k / O (batch i) k) ^ θ < 1))) ∧
    (∀ i k, Tendsto
      (fun t : ℝ => assignment t 0 (Z i) Y (fun _ => 1) (fun _ => 1) k)
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (if k ∈ nearest (Z i) Y then 1 / ((nearest (Z i) Y).card : ℝ) else 0))) ∧
    (∀ i k, Tendsto
      (fun t : ℝ => assignment t 0 (Z i) Y (fun _ => 1) (fun _ => 1) k)
      atTop (𝓝 (1 / (K : ℝ)))) ∧
    (∀ k, resultant Z (R k) ≠ 0 →
      ‖NormedSpace.normalize (resultant Z (R k))‖ = 1 ∧
        IsMinOn (centroidLoss Z (R k)) {y | ‖y‖ = 1}
          (NormedSpace.normalize (resultant Z (R k)))) ∧
    (∀ k, resultant Z (R k) = 0 →
      ∀ y y' : EuclideanSpace ℝ (Fin d), ‖y‖ = 1 → ‖y'‖ = 1 →
        centroidLoss Z (R k) y = centroidLoss Z (R k) y')

end WantedExt.Biology.MaxDiversitySoftClusteringWanted
