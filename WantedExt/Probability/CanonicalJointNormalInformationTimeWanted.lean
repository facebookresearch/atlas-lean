/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import MathlibExt.Probability.Statistics.MultipleTesting.CanonicalJointNormalInformationTime

/-! # The independent-increments characterization at information times -/

namespace ProbabilityTheory

open MeasureTheory

/-- **Independent-increments characterization of the canonical joint normal law.** Let
$(\Omega, P)$ be a probability space, $K \ge 1$, $\mathcal I_1, \dots, \mathcal I_K$ Fisher
information levels with $0 < \mathcal I_1 < \dots < \mathcal I_K \le \mathcal I_{\max}$,
$\theta \in \mathbb R$, and $Z = (Z_1, \dots, Z_K) : \Omega \to \mathbb R^K$ a random vector. Write
$t_k = \mathcal I_k/\mathcal I_{\max}$, $\eta = \theta\sqrt{\mathcal I_{\max}}$ and
$B_k = \sqrt{t_k}\,Z_k$, with increments $\Delta_1 = B_1$ and $\Delta_k = B_k - B_{k-1}$ for
$k \ge 2$. Then $t_1 < \dots < t_K$, every $t_k$ lies in $(0, 1]$, and the following are
equivalent:

- $Z$ has the canonical law: it is jointly Gaussian with
  $\mathbb E[Z_k] = \theta\sqrt{\mathcal I_k} = \eta\sqrt{t_k}$ and
  $\operatorname{Cov}(Z_j, Z_k) = \sqrt{\mathcal I_j/\mathcal I_k} = \sqrt{t_j/t_k}$ for $j \le k$;
- $\Delta_1, \dots, \Delta_K$ are jointly independent and each is Gaussian,
  $\mathbb E[B_k] = \eta t_k$, and $\operatorname{Cov}(B_j, B_k) = t_j$ for $j \le k$.

Source: C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to
Clinical Trials* (2000), Chapter 3, <https://doi.org/10.1201/9780367805326>, as reported in
C. Jennison, *Group Sequential Designs and Sample Size Re-estimation* (2024), slides 10–11,
<https://people.bath.ac.uk/mascj/talks_2024/ECRAID-slides-cj.pdf>. The slides state the
independent-increments property on the score scale $\sqrt{\mathcal I_k}\,Z_k$. The source does
not prove this full two-way characterization at the normalized times $t_k$ with the explicit
first increment from zero. -/
public theorem_wanted canonicalJointNormalInformationTime_iff_independentIncrements
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (K : ℕ) (hK : 0 < K)
    (I : Fin K → ℝ) (Imax : ℝ) (hFirst : 0 < I ⟨0, hK⟩) (hI : StrictMono I)
    (hLast : I ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ ≤ Imax) (θ : ℝ)
    (Z : Ω → Fin K → ℝ) :
    let t : Fin K → ℝ := fun k => I k / Imax
    let η : ℝ := θ * Real.sqrt Imax
    let B : Fin K → Ω → ℝ := fun k ω => Real.sqrt (t k) * Z ω k
    let Δ : Fin K → Ω → ℝ := fun k ω =>
      B k ω - if h : k.val = 0 then 0 else B ⟨k.val - 1, by omega⟩ ω
    StrictMono t ∧ (∀ k, t k ∈ Set.Ioc (0 : ℝ) 1) ∧
      (canonicalJointNormalInformationTime P K hK I Imax hFirst hI hLast θ Z ↔
        (∀ k, HasGaussianLaw (Δ k) P) ∧ iIndepFun Δ P ∧
          (∀ k, (∫ ω, B k ω ∂P) = η * t k) ∧
          ∀ j k, j ≤ k → covariance (B j) (B k) P = t j)

end ProbabilityTheory
