/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Temporal progression distance from accumulated random walks -/

@[expose] public section

namespace WantedExt.Biology.TemporalProgressionDistanceWanted

open Matrix

/-- Distance to the one-based `κ`-th nearest other sample, retaining tied distances.
The default is used only outside `1 ≤ κ ≤ N - 1`. -/
noncomputable def localScale {N G : ℕ} (T : Fin N → EuclideanSpace ℝ (Fin G))
    (κ : ℕ) (x : Fin N) : ℝ := by
  classical
  exact (((Finset.univ.erase x).val.map (fun y => dist (T x) (T y))).sort
    (· ≤ ·)).getD (κ - 1) 0

/-- Euclidean distance between rows of the accumulated transition matrix. -/
noncomputable def tpd {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x y : Fin N) : ℝ :=
  ‖(WithLp.toLp 2 (Q x - Q y) : EuclideanSpace ℝ (Fin N))‖

/-- Diffusion coordinates from all eigenpairs other than the Perron eigenpair. -/
noncomputable def diffusionEmbedding {N : ℕ} (lam : Fin N → ℝ)
    (ψ : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N)))
    (k₀ : Fin N) (x : Fin N) : EuclideanSpace ℝ {k : Fin N // k ≠ k₀} :=
  WithLp.toLp 2 (fun k => lam k.val / (1 - lam k.val) * ψ k.val x)

/-- Progression score measured from a selected lowest-stage root. -/
noncomputable def progressionScore {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (x₀ x : Fin N) : ℝ :=
  tpd Q x₀ x

/-- For a finite cohort with real Euclidean expression profiles, positive ordinal stages,
and strictly positive distances to the `κ`-th nearest other samples, the stage-weighted
locally scaled Gaussian construction has a symmetric, strictly positive normalized matrix.
Its largest eigenvalue is the simple eigenvalue `1`, with the positive unit eigenvector
proportional to the square roots of the normalized row sums. Every remaining eigenvalue lies
strictly between `-1` and `1`.

Removing the Perron projection gives spectral radius below `1`. The sum of all positive-time
powers converges and equals the inverse of the identity minus the deflated matrix, minus the
identity; this inverse is also its Moore–Penrose inverse because the matrix is invertible.
The spectral formula identifies row distances with Euclidean distances in the diffusion
embedding, with no free time parameter. A maximal-stage reference and a lowest-stage root
farthest from it exist, and sorting root-distance scores defines a latent progression ordering.
Ties in neighbor distances, reference choice, root choice, and scores are allowed.

Source: X. Sun, J. Zhang and Q. Nie, "Inferring latent temporal progression and regulatory
networks from cross-sectional transcriptomic data of cancer samples", PLoS Computational
Biology 17(3) (2021), e1008379, Methods, "Similarity graph-based random walk", Eqs. (1)–(9),
https://doi.org/10.1371/journal.pcbi.1008379. -/
public theorem_wanted accumulatedTransitions_spectralFormula (N G κ : ℕ)
    (T : Fin N → EuclideanSpace ℝ (Fin G)) (stage : Fin N → ℕ)
    (hstage : ∀ x, 0 < stage x) (hκ : 1 ≤ κ) (hκN : κ ≤ N - 1)
    (hε : ∀ x, 0 < localScale T κ x) :
    let ε := localScale T κ
    let ω := fun x y => 1 + |(stage x : ℝ) - (stage y : ℝ)|
    let γ := fun x y => ω x y / (ε x ^ 2 + ε y ^ 2)
    let S : Matrix (Fin N) (Fin N) ℝ :=
      fun x y => Real.exp (-γ x y * ‖T x - T y‖ ^ 2)
    let D := fun x => ∑ y, S x y
    let H : Matrix (Fin N) (Fin N) ℝ := fun x y => S x y / (D x * D y)
    let E := fun x => ∑ y, H x y
    let P : Matrix (Fin N) (Fin N) ℝ :=
      fun x y => H x y / (Real.sqrt (E x) * Real.sqrt (E y))
    let ψ₀ : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 (fun x => Real.sqrt (E x) / Real.sqrt (∑ z, E z))
    let Ptilde := P - vecMulVec (⇑ψ₀) (⇑ψ₀)
    let Q := ∑' t : ℕ, Ptilde ^ (t + 1)
    (∀ x y, 0 < ε x ^ 2 + ε y ^ 2 ∧ 0 < S x y) ∧
    (∀ x, 0 < D x ∧ 0 < E x) ∧
    P.transpose = P ∧ (∀ x y, 0 < P x y) ∧
    ‖ψ₀‖ = 1 ∧ (∀ x, 0 < ψ₀ x) ∧ P *ᵥ (⇑ψ₀) = ⇑ψ₀ ∧
    IsGreatest (spectrum ℝ P) 1 ∧ Polynomial.rootMultiplicity 1 P.charpoly = 1 ∧
    (∀ lam ∈ spectrum ℝ P, lam ≠ 1 → -1 < lam ∧ lam < 1) ∧
    spectralRadius ℝ Ptilde < 1 ∧
    Summable (fun t : ℕ => Ptilde ^ (t + 1)) ∧
    HasSum (fun t : ℕ => Ptilde ^ (t + 1)) Q ∧
    IsUnit (1 - Ptilde) ∧ Q = (1 - Ptilde)⁻¹ - 1 ∧
    (let A := 1 - Ptilde
     let B := Q + 1
     A * B * A = A ∧ B * A * B = B ∧
       (A * B).transpose = A * B ∧ (B * A).transpose = B * A) ∧
    (∃ (lam : Fin N → ℝ)
      (ψ : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (Fin N))) (k₀ : Fin N),
      lam k₀ = 1 ∧ ψ k₀ = ψ₀ ∧
      (∀ k, P *ᵥ (⇑(ψ k)) = lam k • (⇑(ψ k))) ∧
      (∀ k, k ≠ k₀ → -1 < lam k ∧ lam k < 1) ∧
      Q = ∑ k ∈ Finset.univ.erase k₀,
        (lam k / (1 - lam k)) • vecMulVec (⇑(ψ k)) (⇑(ψ k)) ∧
      ∀ x y, tpd Q x y = dist (diffusionEmbedding lam ψ k₀ x)
        (diffusionEmbedding lam ψ k₀ y)) ∧
    (∃ xref x₀ : Fin N,
      (∀ x, stage x ≤ stage xref) ∧
      (∀ x, stage x₀ ≤ stage x) ∧
      (∀ x, (∀ y, stage x ≤ stage y) → tpd Q x xref ≤ tpd Q x₀ xref) ∧
      progressionScore Q x₀ x₀ = 0 ∧
      ∃ order : Equiv.Perm (Fin N), Monotone (fun i => progressionScore Q x₀ (order i)))

end WantedExt.Biology.TemporalProgressionDistanceWanted
