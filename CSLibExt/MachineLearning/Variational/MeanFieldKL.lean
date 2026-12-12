/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Variational.MeanField
public import MathlibExt.InformationTheory.FiniteEntropy

/-!
# Finite ELBO to measure KL transport

On a finite nonempty latent space, the native real-valued Kullback-Leibler formula
(`kl`, in nats) agrees with the canonical measure divergence
(`InformationTheory.klDiv` of the probability laws) for full-support laws, and the
native finite ELBO is the log evidence minus that canonical finite KL.

Main results:

* `klDiv_toMeasure_eq_ofReal_kl`: **transport**; for full-support `Q` and `R`,
  the canonical divergence equals `ENNReal.ofReal` of the native formula, hence finite.
* `elbo_eq_log_evidence_sub_klDiv`: **ELBO consumer**; for strictly positive
  unnormalized joint values and any full-support variational law, the canonical
  posterior has the normalized masses and the ELBO is log evidence minus canonical KL.

The transport reuses `InformationTheory.toReal_klDiv_toMeasure`; the consumer reuses
`elbo_eq_log_evidence_sub_kl` with the transport. Both laws have full support.

The ELBO/log-evidence decomposition is presented by Blei, Kucukelbir
and McAuliffe (_Variational Inference: A Review for Statisticians_, JASA 2017, Section 2.2,
equations (13)-(14)), reused here through `elbo_eq_log_evidence_sub_kl`. The new content is
only the representation bridge between the native finite-sum interface and the canonical
measure-theoretic interface.

## Cost model

None: the subject is the ELBO identity, over the reals.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.Variational

open scoped BigOperators

/-- **Canonical posterior PMF.** Let $Z$ be a nonempty finite set and let
$p : Z \to \mathbb{R}$ satisfy $p(z) > 0$ for every $z \in Z$, with evidence
$p(x) = \sum_{z \in Z} p(z)$. The canonical posterior is the probability mass
function on $Z$ assigning mass $p(z) / p(x)$ to $z$. -/
noncomputable def posteriorPMF {Z : Type*} [Fintype Z] [Nonempty Z] (p : Z → ℝ)
    (hp : ∀ z, 0 < p z) : PMF Z :=
  PMF.ofFintype (fun z => ENNReal.ofReal (p z / evidence p)) (by
    have hE : 0 < evidence p := evidence_pos hp
    have hev : (∑ z, p z) = evidence p := rfl
    have hsum : ∑ z, p z / evidence p = 1 := by
      rw [← Finset.sum_div, hev, div_self hE.ne']
    have hnonneg : ∀ z ∈ Finset.univ, 0 ≤ p z / evidence p :=
      fun z _ => (div_pos (hp z) hE).le
    calc ∑ z, ENNReal.ofReal (p z / evidence p)
        = ENNReal.ofReal (∑ z, p z / evidence p) :=
          (ENNReal.ofReal_sum_of_nonneg hnonneg).symm
      _ = ENNReal.ofReal 1 := by rw [hsum]
      _ = 1 := ENNReal.ofReal_one
  )

/-- **Transport from the native KL formula to the canonical divergence.** Let $Z$ be a
nonempty finite set with a measurable space in which singletons are measurable, and let
$Q$ and $R$ be probability mass functions on $Z$ with $Q(z) \ne 0$ and $R(z) \ne 0$ for
every $z \in Z$. Write $q(z)$ and $r(z)$ for their real masses. Then the canonical
divergence equals the native formula:
$\mathrm{KL}(Q \parallel R) = \mathrm{ofReal}(\sum_z q(z)(\log q(z) - \log r(z)))$,
in nats, hence finite. This reuses `InformationTheory.toReal_klDiv_toMeasure`. -/
theorem klDiv_toMeasure_eq_ofReal_kl {Z : Type*} [Fintype Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (Q R : PMF Z) (hQ : ∀ z, Q z ≠ 0) (hR : ∀ z, R z ≠ 0) :
    InformationTheory.klDiv Q.toMeasure R.toMeasure =
      ENNReal.ofReal (kl (fun z => (Q z).toReal) (fun z => (R z).toReal)) := by
  have hac : MeasureTheory.Measure.AbsolutelyContinuous Q.toMeasure R.toMeasure :=
    InformationTheory.toMeasure_absolutelyContinuous (fun z hz => absurd hz (hR z))
  have hfin : InformationTheory.klDiv Q.toMeasure R.toMeasure ≠ ⊤ :=
    InformationTheory.klDiv_ne_top hac MeasureTheory.Integrable.of_finite
  rw [← ENNReal.ofReal_toReal hfin,
    InformationTheory.toReal_klDiv_toMeasure (fun z hz => absurd hz (hR z))]
  congr 1
  simp only [kl]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hQ' : (Q z).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hQ z, PMF.apply_ne_top Q z⟩
  have hR' : (R z).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨hR z, PMF.apply_ne_top R z⟩
  rw [Real.log_div hQ' hR']

/-- **ELBO via the canonical finite KL.** Let $Z$ be a nonempty finite set with a
measurable space in which singletons are measurable, let $p : Z \to \mathbb{R}$ satisfy
$p(z) > 0$ for every $z \in Z$ (unnormalized; the scale need not be one), with evidence
$p(x) = \sum_z p(z)$, and let $Q$ be a probability mass function on $Z$ with
$Q(z) \ne 0$ for every $z$. Then the canonical posterior has masses $p(z)/p(x)$ and
$\mathrm{ELBO}(p, q) = \log p(x) - \mathrm{KL}(Q \parallel \mathrm{posterior}).\mathrm{toReal}$,
in nats, where $q(z)$ are the real masses of $Q$. This reuses
`elbo_eq_log_evidence_sub_kl` with the transport. -/
theorem elbo_eq_log_evidence_sub_klDiv {Z : Type*} [Fintype Z] [Nonempty Z]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (p : Z → ℝ) (hp : ∀ z, 0 < p z)
    (Q : PMF Z) (hQ : ∀ z, Q z ≠ 0) :
    (∀ z, ((posteriorPMF p hp) z).toReal = p z / evidence p) ∧
    (elbo p (fun z => (Q z).toReal) =
      Real.log (evidence p) -
        (InformationTheory.klDiv Q.toMeasure (posteriorPMF p hp).toMeasure).toReal) := by
  have hE : 0 < evidence p := evidence_pos hp
  have hmass : ∀ z, ((posteriorPMF p hp) z).toReal = p z / evidence p := fun z => by
    have hnn : 0 ≤ p z / evidence p := (div_pos (hp z) hE).le
    calc ((posteriorPMF p hp) z).toReal
        = (ENNReal.ofReal (p z / evidence p)).toReal := rfl
      _ = p z / evidence p := ENNReal.toReal_ofReal hnn
  have hQdist : MathlibExt.Probability.FiniteDist.IsDist (fun z => (Q z).toReal) := by
    refine ⟨fun z => ENNReal.toReal_nonneg, ?_⟩
    have hsum : (∑ z, Q z) = 1 := by
      have h := PMF.tsum_coe Q
      rwa [tsum_fintype] at h
    calc ∑ z, (Q z).toReal
        = (∑ z, Q z).toReal :=
          (ENNReal.toReal_sum (fun z _ => PMF.apply_ne_top Q z)).symm
      _ = (1 : ENNReal).toReal := by rw [hsum]
      _ = 1 := ENNReal.toReal_one
  have hR : ∀ z, posteriorPMF p hp z ≠ 0 := fun z => by
    rw [show posteriorPMF p hp z = ENNReal.ofReal (p z / evidence p) from rfl]
    exact ENNReal.ofReal_ne_zero_iff.mpr (div_pos (hp z) hE)
  have hfun : (fun z => ((posteriorPMF p hp) z).toReal) = posterior p :=
    funext fun z => hmass z
  have hT := klDiv_toMeasure_eq_ofReal_kl Q (posteriorPMF p hp) hQ hR
  rw [hfun] at hT
  have hnn : 0 ≤ kl (fun z => (Q z).toReal) (posterior p) :=
    kl_posterior_nonneg hp hQdist
  refine ⟨hmass, ?_⟩
  rw [elbo_eq_log_evidence_sub_kl hp hQdist, hT, ENNReal.toReal_ofReal hnn]

end Cslib.MachineLearning.Variational
