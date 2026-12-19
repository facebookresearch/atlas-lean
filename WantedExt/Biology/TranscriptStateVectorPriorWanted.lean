/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.Dirichlet
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace WantedExt.Biology.TranscriptStateVectorPrior

/-- The transcript indices that are marked as differentially expressed. -/
def active {K : ℕ} (c : Fin K → Bool) : Finset (Fin K) := Finset.univ.filter fun k => c k

/-- The state-vector mass conditional on `π` in Eq. (3). A single differing coordinate is
excluded because both abundance vectors have total mass one. -/
noncomputable def stateMass {K : ℕ} (π : ℝ) (c : Fin K → Bool) : ℝ :=
  let k := (active c).card
  if k = 1 then 0 else π ^ k * (1 - π) ^ (K - k) / (1 - K * π * (1 - π) ^ (K - 1))

/-- The prior law of the Bernoulli parameter in Eq. (2). -/
noncomputable def changeProbabilityPrior : Measure ℝ := betaMeasure (1 / 2) (1 / 2)

/-- One Boolean per transcript, recording exactly those coordinates where the two relative
abundances differ. -/
def Compatible {K : ℕ} (c : Fin K → Bool) (θ w : Fin K → ℝ) : Prop :=
  (∀ k, 0 ≤ θ k) ∧ (∑ k, θ k) = 1 ∧
    (∀ k, 0 ≤ w k) ∧ (∑ k, w k) = 1 ∧
    ∀ k, c k = true ↔ θ k ≠ w k

/-- In the original transcript labels `u = θ`. On unchanged coordinates `w = u`; on changed
coordinates `w` distributes their total mass in `u` according to the proportions `v`.
With no changed coordinates, `v` is the unique empty vector. -/
def FreeParameters {K : ℕ} (c : Fin K → Bool) (θ w : Fin K → ℝ)
    (uv : (Fin K → ℝ) × ({k : Fin K // c k = true} → ℝ)) : Prop :=
  uv.1 = θ ∧
    (∀ j, 0 ≤ uv.2 j) ∧
    ((active c).Nonempty → (∑ j, uv.2 j) = 1) ∧
    (∀ k, c k = false → w k = uv.1 k) ∧
    ∀ j, w j.val = (∑ k ∈ active c, uv.1 k) * uv.2 j

/-- Reconstruct the second abundance vector from the first and the changed-coordinate proportions.
`e` indexes the changed coordinates; the source orders them by transcript index. -/
noncomputable def reconstruct {K m : ℕ} (c : Fin K → Bool)
    (e : Fin (m + 1) ≃ {k : Fin K // c k = true})
    (u : Fin K → ℝ) (v : Fin (m + 1) → ℝ) (k : Fin K) : ℝ :=
  if h : c k = true then (∑ j ∈ active c, u j) * v (e.symm ⟨k, h⟩) else u k

/-- The number of reads assigned to one transcript. -/
def allocationCount {K r : ℕ} (ξ : Fin r → Fin K) (k : Fin K) : ℕ :=
  (Finset.univ.filter fun i => ξ i = k).card

/-- Complete-data likelihood (Eq. (11)). The read-alignment weights are supplied for each sample;
`ξ` and `z` are its two allocation vectors. -/
noncomputable def allocationLikelihood {K r s : ℕ} (x : Fin r → Fin K → ℝ)
    (y : Fin s → Fin K → ℝ) (ξ : Fin r → Fin K) (z : Fin s → Fin K)
    (θ w : Fin K → ℝ) : ℝ :=
  (∏ i, (θ (ξ i) * x i (ξ i))) * (∏ j, (w (z j) * y j (z j)))

/-- Theorem 2, Eq. (17): the unnormalized conditional weight of both allocation vectors at fixed
`c`. An empty changed set contributes no Gamma ratio; only the shared-coordinate factors remain. -/
noncomputable def collapsedWeight {K r s : ℕ} (c : Fin K → Bool) (α γ : Fin K → ℝ)
    (x : Fin r → Fin K → ℝ) (y : Fin s → Fin K → ℝ)
    (ξ : Fin r → Fin K) (z : Fin s → Fin K) : ℝ :=
  let A := active c
  let X := allocationCount ξ
  let Z := allocationCount z
  let unchanged := ∏ k ∈ Finset.univ \ A, Real.Gamma (α k + X k + Z k)
  let changed :=
    if A.Nonempty then
      (Real.Gamma (∑ k ∈ A, (α k + X k + Z k)) /
        (Real.Gamma (∑ k ∈ A, (α k + X k)) * Real.Gamma (∑ k ∈ A, (γ k + Z k)))) *
        (∏ k ∈ A, (Real.Gamma (α k + X k) * Real.Gamma (γ k + Z k)))
    else 1
  changed * unchanged * (∏ i, x i (ξ i)) * (∏ j, y j (z j))

/-- State-vector prior for the joint two-sample transcript model. The Bernoulli parameter has
law `changeProbabilityPrior`; the truncated conditional masses `stateMass` sum to one for
`0 < π < 1`. A compatible pair of abundance vectors has a unique free-parameter representation,
including the empty changed-coordinate case (Lemma 1).

At a fixed state vector, take independent Dirichlet weights `u` and `v` for the two free vectors.
With all hyperparameters equal and positive, the marginal law of the reconstructed second sample
is the same symmetric Dirichlet as the first (Theorem 1); this is not joint independence of the
abundances. In the all-unchanged case both samples use `u`. Integrating out the free vectors gives
Eq. (17) up to a positive factor independent of both allocations (Theorem 2). This states the
allocation-weight identity used for the collapsed sampler, not a theorem about its convergence.

Source: P. Papastamoulis and M. Rattray, *A Bayesian Model Selection Approach for Identifying
Differentially Expressed Transcripts from RNA Sequencing Data*, JRSS C 67 (2018), 3–23,
https://doi.org/10.1111/rssc.12213; arXiv:1412.3050v4, §§2.1–2.4, Definitions 1–2, Lemma 1,
Theorems 1–2, Eqs. (2)–(3), (11), (17), and the all-unchanged case following Theorem 2. -/
theorem_wanted transcriptStateVectorPrior (n : ℕ) :
    (∀ π : ℝ, 0 < π → π < 1 → ∑ c : Fin (n + 1) → Bool, stateMass π c = 1) ∧
    (∀ (c : Fin (n + 1) → Bool) (θ w : Fin (n + 1) → ℝ), Compatible c θ w →
      (active c).card ≠ 1 ∧ ∃! uv, FreeParameters c θ w uv) ∧
    (∀ (c : Fin (n + 1) → Bool) (m : ℕ)
      (e : Fin (m + 1) ≃ {k : Fin (n + 1) // c k = true}) (a : ℝ),
      (active c).card ≠ 1 → 0 < a →
      ((dirichletMeasure fun _ : Fin (n + 1) => a).prod
          (dirichletMeasure fun _ : Fin (m + 1) => a)).map
        (fun uv => reconstruct c e uv.1 uv.2) = dirichletMeasure (fun _ => a)) ∧
    (∀ (r s : ℕ) (α : Fin (n + 1) → ℝ)
      (x : Fin r → Fin (n + 1) → ℝ) (y : Fin s → Fin (n + 1) → ℝ),
      (∀ k, 0 < α k) → (∀ i k, 0 ≤ x i k) → (∀ j k, 0 ≤ y j k) →
      ∃ A : ℝ, 0 < A ∧ ∀ ξ z,
        (∫ u, allocationLikelihood x y ξ z u u ∂dirichletMeasure α) =
          A * collapsedWeight (fun _ => false) α (fun _ => 1) x y ξ z) ∧
    ∀ (c : Fin (n + 1) → Bool) (m : ℕ)
      (e : Fin (m + 1) ≃ {k : Fin (n + 1) // c k = true})
      (r s : ℕ) (α γ : Fin (n + 1) → ℝ)
      (x : Fin r → Fin (n + 1) → ℝ) (y : Fin s → Fin (n + 1) → ℝ),
      (active c).card ≠ 1 → (∀ k, 0 < α k) → (∀ k ∈ active c, 0 < γ k) →
      (∀ i k, 0 ≤ x i k) → (∀ j k, 0 ≤ y j k) →
      ∃ A : ℝ, 0 < A ∧ ∀ ξ z,
        (∫ uv, allocationLikelihood x y ξ z uv.1 (reconstruct c e uv.1 uv.2)
          ∂(dirichletMeasure α).prod (dirichletMeasure fun j => γ (e j).val)) =
          A * collapsedWeight c α γ x y ξ z

end WantedExt.Biology.TranscriptStateVectorPrior
