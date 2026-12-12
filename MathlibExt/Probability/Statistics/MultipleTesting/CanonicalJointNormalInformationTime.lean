/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Moments.Covariance

/-! # The canonical joint normal law at information times -/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory

/-- **Canonical joint-normal information-time test statistics.** Let $(\Omega, P)$ be a
probability space, $K \ge 1$, and $\mathcal I_1, \dots, \mathcal I_K$ Fisher information levels
with $0 < \mathcal I_1 < \dots < \mathcal I_K \le \mathcal I_{\max}$. Write
$t_k = \mathcal I_k/\mathcal I_{\max}$ for the information fractions and
$\eta = \theta\sqrt{\mathcal I_{\max}}$ for the drift of a treatment effect $\theta \in \mathbb R$.
A random vector $Z = (Z_1, \dots, Z_K) : \Omega \to \mathbb R^K$ has the canonical law under $P$
if it is jointly Gaussian with $\mathbb E[Z_k] = \theta\sqrt{\mathcal I_k} = \eta\sqrt{t_k}$ and
$\operatorname{Cov}(Z_j, Z_k) = \sqrt{\mathcal I_j/\mathcal I_k} = \sqrt{t_j/t_k}$ for $j \le k$,
including the unit variances at $j = k$. The three hypotheses on the information levels delimit
the model; the predicate does not use their proofs.

Source: C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to
Clinical Trials* (2000), Chapter 3, <https://doi.org/10.1201/9780367805326>, as reported in
C. Jennison, *Group Sequential Designs and Sample Size Re-estimation* (2024), slide 10,
<https://people.bath.ac.uk/mascj/talks_2024/ECRAID-slides-cj.pdf>, for the joint Gaussian
law and the moments in the original information levels. The equal expressions in terms
of $t_k$ and $\eta$ give the page's normalized parametrization. -/
def canonicalJointNormalInformationTime {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (K : ℕ) (hK : 0 < K)
    (I : Fin K → ℝ) (Imax : ℝ) (_hFirst : 0 < I ⟨0, hK⟩) (_hI : StrictMono I)
    (_hLast : I ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ ≤ Imax) (θ : ℝ)
    (Z : Ω → Fin K → ℝ) : Prop :=
  let t : Fin K → ℝ := fun k => I k / Imax
  let η : ℝ := θ * Real.sqrt Imax
  HasGaussianLaw Z P ∧
    (∀ k, (∫ ω, Z ω k ∂P) = θ * Real.sqrt (I k) ∧
      (∫ ω, Z ω k ∂P) = η * Real.sqrt (t k)) ∧
    ∀ j k, j ≤ k →
      covariance (fun ω => Z ω j) (fun ω => Z ω k) P = Real.sqrt (I j / I k) ∧
      covariance (fun ω => Z ω j) (fun ω => Z ω k) P = Real.sqrt (t j / t k)

end ProbabilityTheory
