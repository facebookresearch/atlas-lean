/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Bayesian.DirichletMultinomial
public import CSLibExt.MachineLearning.LatentVariable.ExpectationMaximization
public import MathlibExt.Probability.Distributions.Multinomial
public import Domains.Biology.Omics.HiCMultiReadAllocation
public import Mathlib.Order.Filter.Extr

@[expose] public section

namespace WantedExt.Biology.DirichletMultinomialHiCWanted

open MeasureTheory ProbabilityTheory
open Cslib.MachineLearning.Bayesian
open scoped BigOperators ENNReal

/-- The observed alignment set when the origin is compatible; an incompatible origin produces
an empty set. Only the event of observing `S` is used. -/
def alignmentOutcome {n : ℕ} (S : Finset (Fin (n + 1))) (a : Fin (n + 1)) :
    Finset (Fin (n + 1)) := if a ∈ S then S else ∅

/-- Probability of the observed alignment sets and a specified origin sequence, under the
existing independent categorical sampling kernel. -/
noncomputable def completeLikelihood {n N : ℕ} (S : Fin N → Finset (Fin (n + 1)))
    (π : Fin (n + 1) → ℝ) (s : Fin N → Fin (n + 1)) : ℝ≥0∞ :=
  categoricalSeqKernel n N π {z | z = s ∧ ∀ i, alignmentOutcome (S i) (z i) = S i}

/-- The joint likelihood of an observed read and an origin, including its alignment mask. -/
def alignmentJoint {n N : ℕ} (S : Fin N → Finset (Fin (n + 1)))
    (π : Fin (n + 1) → ℝ) (i : Fin N) (a : Fin (n + 1)) : ℝ :=
  if a ∈ S i then π a else 0

/-- Conditional mean of a one-hot origin indicator, given the read's alignable set. -/
noncomputable def responsibility {n N : ℕ} (S : Fin N → Finset (Fin (n + 1)))
    (π : Fin (n + 1) → ℝ) (i : Fin N) (a : Fin (n + 1)) : ℝ :=
  (cond (categoricalKernel n π) (S i : Set (Fin (n + 1)))).real {a}

/-- The exponential of the expected complete-data log likelihood times the prior density.
Real powers extend it to boundary probability vectors, with a zero responsibility contributing
`0 ^ 0 = 1`. Thus a positive responsibility at a zero likelihood gives objective zero. -/
noncomputable def mapEMObjective {n N : ℕ} (S : Fin N → Finset (Fin (n + 1)))
    (c π θ : Fin (n + 1) → ℝ) : ℝ :=
  (∏ i, ∏ a, alignmentJoint S θ i a ^ responsibility S π i a) * ∏ a, θ a ^ c a

/-- Unnormalized observed-data posterior density on the closed probability simplex. -/
noncomputable def observedPosteriorWeight {n N : ℕ} (S : Fin N → Finset (Fin (n + 1)))
    (c θ : Fin (n + 1) → ℝ) : ℝ :=
  (∏ i, ∑ a ∈ S i, θ a) * ∏ a, θ a ^ c a

/-- **Dirichlet–multinomial MAP EM for multi-mapping Hi-C read pairs.** Enumerate all bin pairs
by `e`, and let `S i` be the alignable pairs of read `i`. Bin pairs reuse
`Domains.Biology.Omics.HiCMultiReadAllocation.BinPair`. The observations are their membership
indicators; `s i` is a compatible true origin and its one-hot indicators sum to one. Origins
are independent categorical draws, equivalently one-trial multinomials, with probability vector
`π`. The nonnegative per-pair estimate `spline (e a)` represents `Spline(j,k)`, the distance-based
random-contact estimate, and gives pseudo-counts `c a = N * spline (e a)` and prior
`Dirichlet(c + 1)`. No encoding of genomic distance by bin-index differences is imposed.

The compatible-origin alignment probability is one, the complete-data likelihood is the product
of the one-hot probability powers, and the complete-data posterior is `Dirichlet(c + 1 + counts)`
with density proportional to the displayed real powers. The imported `dirichletDensity` is
unnormalized; dividing it by `multiBeta` gives the normalized density in simplex coordinates.
Conditioning gives the masked, normalized E-step. A maximizer of the expected complete-data
objective exists, has the M-step formula, and does not decrease the observed-data posterior
density. On positive vectors this objective is the exponential of the existing EM `Q` plus
the log prior. The source fits the model by iterating the E- and M-steps; this states one EM
step and its improvement property, without asserting convergence to a global optimum. The
E-step as a conditional probability is `ProbabilityTheory.SetObservedCategorical`
(`cond_pi_weightLaw_eval`), the no-decrease step `posteriorKernel_le_posteriorKernel_mapStep`
(whose `posteriorKernel` is this `observedPosteriorWeight`), and the M-step maximiser
`prod_rpow_le_prod_mapStep_rpow`; the alignment likelihood is
`Domains.Biology.Omics.HiCMultiReadAllocation.alignmentLikelihood_alignmentIndicator` and the
ascent along the iterates `monotone_posteriorKernel_mStep_iterate`, with the complete-data
likelihood (`completeLikelihood_eq_jointLikelihood`, `jointLikelihood_eq_prod_pow`) and contact
prior (`withDensity_contactPrior`) likewise proved in main; this statement gives the
kernel-and-measure form of the same EM step.

The background conditions are at least one read, nonnegative per-pair spline estimates,
and positive alignment mass for conditioning. Zero pseudo-counts and boundary M-step solutions
are allowed. The empty-set output for incompatible origins completes the observation model
outside the observed event and imposes no restrictions on the nonempty `S i`.

Source: Y. Zheng, F. Ay, and S. Keleş, “Generative modeling of multi-mapping reads with mHi-C
advances analysis of Hi-C studies”, eLife 8 (2019), e38070, Materials and methods, “mHi-C
generative model and parameter estimation”, Eqs. 1–2 and Lemma 1,
https://doi.org/10.7554/eLife.38070. -/
public theorem_wanted dirichlet_multinomial_map_em {M n N : ℕ}
    (e : Fin (n + 1) ≃ Domains.Biology.Omics.HiCMultiReadAllocation.BinPair M)
    (hN : 0 < N)
    (S : Fin N → Finset (Fin (n + 1)))
    (spline : Domains.Biology.Omics.HiCMultiReadAllocation.BinPair M → ℝ)
    (hSpline : ∀ a, 0 ≤ spline (e a))
    (π : Fin (n + 1) → ℝ) (hπ : π ∈ probVectors n)
    (hc : ∀ i, 0 < ∑ a ∈ S i, π a)
    (s : Fin N → Fin (n + 1)) (hs : ∀ i, s i ∈ S i) :
    let c : Fin (n + 1) → ℝ := fun a => N * spline (e a)
    let γ : Fin (n + 1) → ℝ := fun a => c a + 1
    let β : Fin (n + 1) → ℝ := fun a => γ a + counts s a
    haveI := isProbabilityMeasure_dirichletMeasure (show ∀ a, 0 < γ a from by
      intro a
      dsimp [γ, c]
      have := hSpline a
      positivity)
    (∀ i a, a ∈ S i → (Measure.dirac a) {b | alignmentOutcome (S i) b = S i} = 1) ∧
    (∀ i, ∑ a : Fin (n + 1), (if s i = a then 1 else 0 : ℕ) = 1) ∧
    (∀ a, counts s a = ∑ i, (if s i = a then 1 else 0 : ℕ)) ∧
    completeLikelihood S π s = ENNReal.ofReal
      (∏ i, ∏ a, π a ^ (if s i = a then 1 else 0 : ℕ)) ∧
    (categoricalSeqKernel n N π {s}).toReal =
      ∏ i, multinomialReal 1 π (fun a => if s i = a then 1 else 0) ∧
    ((categoricalSeqKernel n N)†(dirichletMeasure γ)) s = dirichletMeasure β ∧
    (∀ x : Fin n → ℝ, (∀ i, 0 < x i) → (∑ i, x i) < 1 →
      dirichletDensity β x / ENNReal.ofReal (multiBeta β) = ENNReal.ofReal
        ((1 / multiBeta β) * ∏ a, simplexCompletion x a ^ ((counts s a : ℝ) + c a))) ∧
    (∀ i a, responsibility S π i a =
      (π a / (∑ b ∈ S i, π b)) * (if a ∈ S i then 1 else 0) ∧
      Cslib.MachineLearning.LatentVariable.ExpectationMaximization.posterior
        (alignmentJoint S) π i a = responsibility S π i a) ∧
    (∀ θ ∈ probVectors n, (∀ a, 0 < θ a) →
      mapEMObjective S c π θ = Real.exp
        (Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
          (alignmentJoint S) (fun i => i) θ π + ∑ a, c a * Real.log (θ a))) ∧
    (∃ π' : Fin (n + 1) → ℝ,
      π' ∈ probVectors n ∧ IsMaxOn (mapEMObjective S c π) (probVectors n) π' ∧
      (∀ a, π' a = ((∑ i, responsibility S π i a) + c a) / (N + ∑ b, c b)) ∧
      observedPosteriorWeight S c π ≤ observedPosteriorWeight S c π')

end WantedExt.Biology.DirichletMultinomialHiCWanted
