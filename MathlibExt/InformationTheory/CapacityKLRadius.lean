/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.DiracProba
public import MathlibExt.InformationTheory.ConditionalKLDivergence
public import MathlibExt.InformationTheory.ReferenceOutputKL

import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.InformationTheory.DonskerVaradhanFormula
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Capacity as an information radius

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §5.4, Theorem 5.9, (5.6)–(5.10), p. 97, for Kemperman’s unique
center and minimax identities. The fixed-input minimum is Corollary 4.2, (4.5), p. 68.
-/

@[expose] public section

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory.KernelChannel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Mixture of input laws.** For $0\le t\le1$, assign weights $1-t$ and $t$ to the two
input distributions.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §5.4, the convex family in Theorem 5.9. -/
noncomputable def mix (P Q : ProbabilityMeasure X) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    ProbabilityMeasure X :=
  ⟨ENNReal.ofReal (1 - t) • (P : Measure X) + ENNReal.ofReal t • (Q : Measure X), by
    constructor
    simp [← ENNReal.ofReal_add (sub_nonneg.mpr h₁) h₀]⟩

/-- Integration against a mixture is affine in its input laws. -/
private theorem lintegral_mix (P Q : ProbabilityMeasure X) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1)
    (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂(mix P Q t h₀ h₁ : Measure X) =
      ENNReal.ofReal (1 - t) * (∫⁻ x, f x ∂(P : Measure X)) +
        ENNReal.ofReal t * (∫⁻ x, f x ∂(Q : Measure X)) := by
  simp [mix, smul_eq_mul]

variable (W : Kernel X Y) [IsMarkovKernel W]

/-- Output law of the channel `W` under the input law `P`. -/
private noncomputable def output (P : ProbabilityMeasure X) : ProbabilityMeasure Y :=
  ⟨W ∘ₘ (P : Measure X), inferInstance⟩

/-- Joint input-output law of the channel. -/
private noncomputable def joint (P : ProbabilityMeasure X) : ProbabilityMeasure (X × Y) :=
  ⟨(P : Measure X) ⊗ₘ W, inferInstance⟩

/-- **Input–output mutual information.** For a channel $W$ and input law $P$, its mutual
information in nats is the divergence of the joint law from the product of $P$ and its induced
output law.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 3.1, p. 42, for mutual information as
joint-versus-product KL; (5.6) uses it to define capacity. -/
noncomputable def mutualInfoNats (P : ProbabilityMeasure X) : ℝ≥0∞ :=
  klDiv ((P : Measure X) ⊗ₘ W) ((P : Measure X).prod (W ∘ₘ (P : Measure X)))

/-- A channel sends input mixtures to output mixtures with the same weights. -/
private theorem output_mix (P Q : ProbabilityMeasure X) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    output W (mix P Q t h₀ h₁) = mix (output W P) (output W Q) t h₀ h₁ := by
  apply Subtype.ext
  simp [output, mix]

variable [MeasurableSpace.CountableOrCountablyGenerated X Y]

/-- At fixed reference, the expected row KL is the KL from the joint to the reference product. -/
private theorem lintegral_klDiv_eq_joint (P : ProbabilityMeasure X) (R : Measure Y)
    [IsFiniteMeasure R] :
    ∫⁻ x, klDiv (W x) R ∂(P : Measure X) = klDiv (joint W P) ((P : Measure X).prod R) := by
  simpa [joint, Measure.compProd_const] using
    (klDiv_compProd_eq_lintegral (P : Measure X) W (Kernel.const X R)).symm

/-- Integrating row divergence to the actual output gives mutual information, in nats. -/
private theorem mutualInfoNats_eq_lintegral (P : ProbabilityMeasure X) :
    mutualInfoNats W P = ∫⁻ x, klDiv (W x) (output W P) ∂(P : Measure X) :=
  (lintegral_klDiv_eq_joint W P (output W P)).symm

variable [StandardBorelSpace X]

/-- Expected divergence of the rows to any reference output probability, including infinite KL. -/
private theorem lintegral_klDiv_eq_mutualInfoNats_add (P : ProbabilityMeasure X) (R : Measure Y)
    [IsProbabilityMeasure R] : ∫⁻ x, klDiv (W x) R ∂(P : Measure X) =
      mutualInfoNats W P + klDiv (output W P) R := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure (P : Measure X)
  rw [lintegral_klDiv_eq_joint]
  have h := MathlibExt.InformationTheory.ReferenceOutputKL.klDiv_prod_reference_eq_add (joint W P) R
  change klDiv _ (((P : Measure X) ⊗ₘ W).fst.prod R) =
    klDiv _ (((P : Measure X) ⊗ₘ W).fst.prod ((P : Measure X) ⊗ₘ W).snd) +
      klDiv ((P : Measure X) ⊗ₘ W).snd R at h
  simpa only [mutualInfoNats, joint, output, ProbabilityMeasure.coe_mk, Measure.fst_compProd,
    Measure.snd_compProd] using h

/-- Exact mixing identity in `ℝ≥0∞`, with no finiteness or absolute-continuity assumptions. -/
private theorem mutualInfoNats_mix (P Q : ProbabilityMeasure X) (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    let M := mix P Q t h₀ h₁
    mutualInfoNats W M =
      ENNReal.ofReal (1 - t) * (mutualInfoNats W P + klDiv (output W P : Measure Y) (output W M)) +
        ENNReal.ofReal t * (mutualInfoNats W Q + klDiv (output W Q : Measure Y) (output W M)) := by
  dsimp only
  rw [mutualInfoNats_eq_lintegral, lintegral_mix, lintegral_klDiv_eq_mutualInfoNats_add,
    lintegral_klDiv_eq_mutualInfoNats_add]

end InformationTheory.KernelChannel

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory.KernelChannel

private theorem weighted_bound {i j p q : ℝ≥0∞} {t c : ℝ} (h₀ : 0 < t) (h₁ : t < 1) (hc : 0 ≤ c)
    (h : ENNReal.ofReal (1 - t) * (i + p) + ENNReal.ofReal t * (j + q) ≤ ENNReal.ofReal c) :
    p ≠ ∞ ∧ q ≠ ∞ ∧ (1 - t) * (i.toReal + p.toReal) + t * (j.toReal + q.toReal) ≤ c := by
  have hn := (h.trans_lt ENNReal.ofReal_lt_top).ne
  simp only [ne_eq, ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.ofReal_ne_top, false_and,
    or_false,
    (ENNReal.ofReal_pos.mpr h₀).ne', (ENNReal.ofReal_pos.mpr (sub_pos.mpr h₁)).ne', true_and,
    not_false_eq_true, not_or] at hn
  obtain ⟨⟨hi, hp⟩, hj, hq⟩ := hn
  refine ⟨hp, hq, ?_⟩
  have hr := ENNReal.toReal_le_of_le_ofReal hc h
  rwa [ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hi, hp⟩))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hj, hq⟩)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add hi hp, ENNReal.toReal_add hj hq,
    ENNReal.toReal_ofReal h₀.le, ENNReal.toReal_ofReal (sub_nonneg.mpr h₁.le)] at hr

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace X]
  [MeasurableSpace.CountableOrCountablyGenerated X Y] (W : Kernel X Y) [IsMarkovKernel W]
  (P Q : ProbabilityMeasure X) {c : ℝ}

/-- The sum of divergences to the midpoint output is bounded by the two input deficits. -/
private theorem klDiv_add_le_midpoint_gap (hc : 0 ≤ c)
    (h : mutualInfoNats W (mix P Q (1 / 2) (by norm_num) (by norm_num)) ≤ ENNReal.ofReal c) :
    let R := output W (mix P Q (1 / 2) (by norm_num) (by norm_num))
    klDiv (output W P : Measure Y) R + klDiv (output W Q : Measure Y) R ≤
      ENNReal.ofReal (2 * c - (mutualInfoNats W P).toReal - (mutualInfoNats W Q).toReal) := by
  dsimp only
  rw [mutualInfoNats_mix] at h
  obtain ⟨hp, hq, hr⟩ := weighted_bound (by norm_num) (by norm_num) hc h
  rw [← ENNReal.ofReal_toReal (ENNReal.add_ne_top.mpr ⟨hp, hq⟩), ENNReal.toReal_add hp hq]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Perturbing toward `Q` bounds its output divergence to the mixed output, from one cap. -/
private theorem klDiv_le_perturbation_gap (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) (hc : 0 ≤ c)
    (h : mutualInfoNats W (mix P Q t h₀.le h₁.le) ≤ ENNReal.ofReal c) :
    klDiv (output W Q : Measure Y) (mix (output W P) (output W Q) t h₀.le h₁.le) ≤
      ENNReal.ofReal (c - (mutualInfoNats W Q).toReal +
        (1 - t) / t * (c - (mutualInfoNats W P).toReal)) := by
  rw [← output_mix]
  rw [mutualInfoNats_mix] at h
  obtain ⟨_, hq, hr⟩ := weighted_bound h₀ h₁ hc h
  rw [← ENNReal.ofReal_toReal hq]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (c - (1 - t) * (mutualInfoNats W P).toReal - t * (mutualInfoNats W Q).toReal) / t := by
      apply (le_div_iff₀ h₀).2
      have hp := mul_nonneg (sub_nonneg.mpr h₁.le) (ENNReal.toReal_nonneg
        (a := klDiv (output W P : Measure Y) (output W (mix P Q t h₀.le h₁.le))))
      nlinarith
    _ = _ := by field_simp; ring

end InformationTheory.KernelChannel

end

section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory.KernelChannel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (W : Kernel X Y)

/-- **Expected row divergence.** Average the divergence in nats from the channel row $W_x$
to the output reference law $R$ against the input law $P$.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Definition 2.14, p. 32, for conditional divergence with standard
Borel output. A constant reference channel gives the expected row divergence used in (5.7). -/
noncomputable abbrev expectedRowKL (P : ProbabilityMeasure X) (R : ProbabilityMeasure Y) : ℝ≥0∞ :=
  ∫⁻ x, klDiv (W x) (R : Measure Y) ∂(P : Measure X)

/-- The supremum over admissible laws equals the worst row whenever all Dirac laws are admissible;
in particular this holds for the unrestricted input set. -/
private theorem iSup_expectedRowKL_eq_iSup_row [MeasurableSingletonClass X]
    (S : Set (ProbabilityMeasure X))
    (hS : ∀ x, diracProba x ∈ S) (R : ProbabilityMeasure Y) :
    (⨆ P ∈ S, expectedRowKL W P R) = ⨆ x, klDiv (W x) (R : Measure Y) := by
  apply le_antisymm
  · refine iSup₂_le fun P _ ↦ ?_
    exact (lintegral_mono (μ := (P : Measure X)) (fun x ↦ le_iSup (fun z ↦ klDiv (W z) R) x)).trans
      (by simp)
  · refine iSup_le fun x ↦ ?_
    calc klDiv (W x) R = expectedRowKL W (diracProba x) R :=
           (lintegral_dirac x (fun z ↦ klDiv (W z) (R : Measure Y))).symm
         _ ≤ _ := le_iSup₂ (f := fun P (_ : P ∈ S) ↦ expectedRowKL W P R) _ (hS x)

variable [IsMarkovKernel W] [MeasurableSpace.CountableOrCountablyGenerated X Y]
  [StandardBorelSpace X]

/-- For fixed input the inner infimum is the mutual information and is attained at its output. -/
private theorem iInf_expectedRowKL_eq_mutualInfoNats (P : ProbabilityMeasure X) :
    (⨅ R, expectedRowKL W P R) = mutualInfoNats W P := by
  apply le_antisymm
  · exact (iInf_le _ (output W P)).trans_eq (mutualInfoNats_eq_lintegral W P).symm
  · refine le_iInf fun R ↦ ?_
    rw [expectedRowKL, lintegral_klDiv_eq_mutualInfoNats_add]
    exact le_self_add

/-- **The actual output minimizes expected row divergence.** Let $W$ be a channel from a standard
Borel input space $X$ to an output space $Y$, where $X$ is countable or $Y$ is countably
generated. For an input distribution $P$, the expected divergence from a row to the induced
output law $WP$ equals $I(P,W)$ in nats. No other output reference law gives a smaller value.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, Theorem 4.1, (4.2), and Corollary 4.2, (4.5), pp. 67–68, for
minimization at the induced output. The fixed-input result here assumes standard Borel input
and either countable input or countably generated output. -/
theorem expectedRowKL_min_at_output (P : ProbabilityMeasure X) :
    let YP : ProbabilityMeasure Y := ⟨W ∘ₘ (P : Measure X), inferInstance⟩
    expectedRowKL W P YP = mutualInfoNats W P ∧
      ∀ R : ProbabilityMeasure Y, expectedRowKL W P YP ≤ expectedRowKL W P R := by
  change expectedRowKL W P (output W P) = _ ∧ ∀ R, expectedRowKL W P (output W P) ≤ _
  have h := (mutualInfoNats_eq_lintegral W P).symm
  refine ⟨h, fun R ↦ ?_⟩
  calc expectedRowKL W P (output W P) = mutualInfoNats W P := h
       _ ≤ mutualInfoNats W P + klDiv (output W P : Measure Y) R := le_self_add
       _ = expectedRowKL W P R := (lintegral_klDiv_eq_mutualInfoNats_add W P R).symm

/-- A center whose worst expected divergence is at most capacity attains the minimax value.
Neither finiteness nor uniqueness is needed once such a center has been supplied. -/
private theorem expectedRowKL_minimax_of_center (S : Set (ProbabilityMeasure X)) {C : ℝ≥0∞}
    (hC : (⨆ P ∈ S, mutualInfoNats W P) = C) (R₀ : ProbabilityMeasure Y)
    (hR : (⨆ P ∈ S, expectedRowKL W P R₀) ≤ C) :
    (⨆ P ∈ S, ⨅ R, expectedRowKL W P R) = C ∧
    (⨅ R, ⨆ P ∈ S, expectedRowKL W P R) = C ∧ (⨆ P ∈ S, expectedRowKL W P R₀) = C := by
  have hlow (R : ProbabilityMeasure Y) : C ≤ ⨆ P ∈ S, expectedRowKL W P R := by
    rw [← hC]
    refine iSup₂_mono fun P _ ↦ ?_
    rw [← iInf_expectedRowKL_eq_mutualInfoNats W P]
    exact iInf_le _ R
  exact ⟨by simpa only [iInf_expectedRowKL_eq_mutualInfoNats] using hC,
    le_antisymm ((iInf_le _ R₀).trans hR) (le_iInf hlow), le_antisymm hR (hlow R₀)⟩

end InformationTheory.KernelChannel

end

section
namespace MeasureTheory.ProbabilityMeasure

open Set Filter
open scoped Topology ENNReal Function

variable {Ω : Type*} [MeasurableSpace Ω]

private abbrev TvEvent (Ω : Type*) [MeasurableSpace Ω] := {s : Set Ω // MeasurableSet s}

/-- Uniform limits of event probabilities give countably additive event masses. -/
private lemma tvEventLimit_hasSum (μ : ℕ → ProbabilityMeasure Ω) (p : TvEvent Ω → ℝ)
    (hp : TendstoUniformly (fun n s ↦ (μ n : Measure Ω).real s.1) p atTop)
    {f : ℕ → Set Ω} (hm : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    HasSum (fun i ↦ p ⟨f i, hm i⟩) (p ⟨⋃ i, f i, .iUnion hm⟩) := by
  classical
  let U : TvEvent Ω := ⟨⋃ i, f i, .iUnion hm⟩
  let A (t : Finset ℕ) : TvEvent Ω := ⟨⋃ i ∈ t, f i, t.measurableSet_biUnion fun i _ ↦ hm i⟩
  have hfinite (n : ℕ) (t : Finset ℕ) : (μ n : Measure Ω).real (A t).1 =
      ∑ i ∈ t, (μ n : Measure Ω).real (f i) :=
    measureReal_biUnion_finset (hd.set_pairwise _) (fun i _ ↦ hm i)
  have hAlim (t : Finset ℕ) : p (A t) = ∑ i ∈ t, p ⟨f i, hm i⟩ := by
    apply tendsto_nhds_unique (hp.tendsto_at (A t))
    simpa only [hfinite] using
      (tendsto_finsetSum t (fun i _ ↦ hp.tendsto_at ⟨f i, hm i⟩))
  have hrows (n : ℕ) : Tendsto (fun t ↦ (μ n : Measure Ω).real (A t).1) atTop
      (𝓝 ((μ n : Measure Ω).real U.1)) := by
    have hsum : HasSum (fun i ↦ (μ n : Measure Ω) (f i)) ((μ n : Measure Ω) U.1) := by
      change HasSum _ ((μ n : Measure Ω) (⋃ i, f i))
      rw [measure_iUnion hd hm]
      exact CompleteLattice.summable.hasSum
    have h := (ENNReal.tendsto_toReal (measure_ne_top (μ n : Measure Ω) U.1)).comp hsum
    change Tendsto (fun t : Finset ℕ ↦ (∑ i ∈ t, (μ n : Measure Ω) (f i)).toReal) atTop _ at h
    simpa only [hfinite, measureReal_def, ENNReal.toReal_sum (fun i _ ↦ measure_ne_top _ _)] using h
  have hswap : Tendsto (fun t ↦ p (A t)) atTop (𝓝 (p U)) :=
    (hp.comp A).tendsto_of_eventually_tendsto (.of_forall hrows) (hp.tendsto_at U)
  change Tendsto (fun t : Finset ℕ ↦ ∑ i ∈ t, p ⟨f i, hm i⟩) atTop (𝓝 (p U))
  simpa only [hAlim] using hswap

/-- A sequence of probability laws that is uniformly Cauchy on measurable events has a
probability law as its uniform-on-events limit, on an arbitrary measurable space. -/
private theorem exists_uniform_event_limit_of_cauchy (μ : ℕ → ProbabilityMeasure Ω)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ s : Set Ω, MeasurableSet s →
      |(μ m : Measure Ω).real s - (μ n : Measure Ω).real s| < ε) :
    ∃ ν : ProbabilityMeasure Ω, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ s : Set Ω, MeasurableSet s → |(μ n : Measure Ω).real s - (ν : Measure Ω).real s| < ε := by
  classical
  let F (n : ℕ) (s : TvEvent Ω) := (μ n : Measure Ω).real s.1
  have hC : UniformCauchySeqOn F atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun m hm n hn s _ ↦ hN m hm n hn s.1 s.2⟩
  choose p hpt using fun s : TvEvent Ω ↦ cauchySeq_tendsto_of_complete (hC.cauchySeq (mem_univ s))
  have hp : TendstoUniformly F p atTop :=
    tendstoUniformlyOn_univ.mp (hC.tendstoUniformlyOn_of_tendsto (fun s _ ↦ hpt s))
  have hnonneg (s : TvEvent Ω) : 0 ≤ p s :=
    ge_of_tendsto (hpt s) (.of_forall fun _ ↦ measureReal_nonneg)
  have h0 : p ⟨∅, .empty⟩ = 0 := by
    apply tendsto_nhds_unique (hpt _)
    simp [F]
  have h1 : p ⟨univ, .univ⟩ = 1 := by
    apply tendsto_nhds_unique (hpt _)
    simp [F, measureReal_def]
  let ν := Measure.ofMeasurable (fun s hs ↦ ENNReal.ofReal (p ⟨s, hs⟩))
    (by rw [h0, ENNReal.ofReal_zero]) (by
    intro f hm hd
    have h := tvEventLimit_hasSum μ p hp hm hd
    rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hnonneg ⟨f i, hm i⟩) h.summable])
  have hν (s : Set Ω) (hs : MeasurableSet s) : ν s = ENNReal.ofReal (p ⟨s, hs⟩) :=
    Measure.ofMeasurable_apply s hs
  let : IsProbabilityMeasure ν := ⟨by simp [hν univ .univ, h1]⟩
  refine ⟨ν.toProbabilityMeasure, fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hp ε hε)
  refine ⟨N, fun n hn s hs ↦ ?_⟩
  change |(μ n : Measure Ω).real s - (ν s).toReal| < ε
  rw [hν s hs, ENNReal.toReal_ofReal (hnonneg _), abs_sub_comm]
  exact hN n hn ⟨s, hs⟩


end MeasureTheory.ProbabilityMeasure

end

section
open Filter MeasureTheory InformationTheory
open MathlibExt.InformationTheory.MeasurePinsker
open MathlibExt.Probability.TotalVariationDistance
open scoped Topology

namespace MeasureTheory.ProbabilityMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma abs_sub_lt_of_klDiv_lt (P R : ProbabilityMeasure Ω) {δ : ℝ} (hδ : 0 < δ)
    (h : klDiv (P : Measure Ω) R < ENNReal.ofReal (2 * δ ^ 2)) {s : Set Ω} (hs : MeasurableSet s) :
    |(P : Measure Ω).real s - (R : Measure Ω).real s| < δ := by
  apply (abs_sub_le_totalVariationDist hs).trans_lt
  have hsq := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
    ((ofReal_two_mul_totalVariationDist_sq_le_klDiv (P : Measure Ω) R).trans_lt h)
  by_contra! hle
  nlinarith [mul_self_le_mul_self hδ.le hle]

variable {i : ℕ → ℝ} {C : ℝ} {y : ℕ → ProbabilityMeasure Ω}

/-- A midpoint gain controlling both divergences to a pair-dependent center makes the
output laws uniformly Cauchy on measurable events. The gain is written without halves. -/
private theorem uniform_event_cauchy_of_midpoint_klDiv (hi : Tendsto i atTop (𝓝 C))
    (h : ∀ m n, ∃ R : ProbabilityMeasure Ω,
      klDiv (y n : Measure Ω) R + klDiv (y m : Measure Ω) R ≤ ENNReal.ofReal (2 * C - i n - i m)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ s : Set Ω, MeasurableSet s →
      |(y m : Measure Ω).real s - (y n : Measure Ω).real s| < ε := by
  intro ε hε
  have hδ : 0 < ε ^ 2 / 4 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hi).1 (C - ε ^ 2 / 4) (by linarith))
  refine ⟨N, fun m hm n hn s hs ↦ ?_⟩
  obtain ⟨R, hR⟩ := h m n
  have hsum := hR.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (show 0 < 2 * (ε / 2) ^ 2 by positivity)).2
    (by linarith [hN m hm, hN n hn]))
  have hm' := abs_sub_lt_of_klDiv_lt (y m) R (half_pos hε) (le_add_self.trans_lt hsum) hs
  have hn' := abs_sub_lt_of_klDiv_lt (y n) R (half_pos hε) (le_self_add.trans_lt hsum) hs
  rw [abs_sub_comm] at hn'
  exact (abs_sub_le _ ((R : Measure Ω).real s) _).trans_lt (by linarith)

/-- If the information deficit bounds divergence to a fixed law, the output laws converge
uniformly to that law on measurable events. -/
private theorem uniform_event_convergence_of_klDiv_gap (hi : Tendsto i atTop (𝓝 C))
    (R : ProbabilityMeasure Ω) (h : ∀ n, klDiv (y n : Measure Ω) R ≤ ENNReal.ofReal (C - i n)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s : Set Ω, MeasurableSet s →
      |(y n : Measure Ω).real s - (R : Measure Ω).real s| < ε := by
  intro ε hε
  have hδ : 0 < 2 * ε ^ 2 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hi).1 (C - 2 * ε ^ 2) (by linarith))
  refine ⟨N, fun n hn s hs ↦ abs_sub_lt_of_klDiv_lt (y n) R hε ((h n).trans_lt ?_) hs⟩
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith [hN n hn])

end MeasureTheory.ProbabilityMeasure

end

section
open Filter MeasureTheory Real Set
open scoped ENNReal Topology

variable {α ι : Type*} [MeasurableSpace α] {l : Filter ι}

namespace MeasureTheory

/-- Round down on a grid of mesh `δ`. Boundedness ensures that only finitely many grid
points occur, even when the measurable space has no topology. -/
private lemma exists_simpleFunc_dist_le {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : SimpleFunc α ℝ, ∀ x, dist (f x) (g x) ≤ δ := by
  let q : SimpleFunc α ℤ :=
    { toFun := fun x => ⌊f x / δ⌋
      measurableSet_fiber' := fun k => (hf.div_const δ).floor (measurableSet_singleton k)
      finite_range' := by
        refine (finite_Icc ⌊-C / δ⌋ ⌊C / δ⌋).subset ?_
        rintro _ ⟨x, rfl⟩
        obtain ⟨hl, hu⟩ := abs_le.mp (hC x)
        exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hl hδ.le),
          Int.floor_mono (div_le_div_of_nonneg_right hu hδ.le)⟩ }
  refine ⟨q.map (fun k : ℤ => (k : ℝ) * δ), fun x => ?_⟩
  change dist (f x) ((⌊f x / δ⌋ : ℝ) * δ) ≤ δ
  have hlo := (le_div_iff₀ hδ).mp (Int.floor_le (f x / δ))
  have hhi := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (f x / δ))
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  rw [add_mul, one_mul] at hhi
  linarith

/-- Setwise convergence of probability measures gives convergence of the integrals of every
bounded measurable real function. The index filter need not be countably generated. -/
private theorem tendsto_integral_of_setwise {ν : Measure α} {νs : ι → Measure α}
    [IsProbabilityMeasure ν] [∀ i, IsProbabilityMeasure (νs i)]
    (hset : ∀ s, MeasurableSet s → Tendsto (fun i => (νs i).real s) l (𝓝 (ν.real s)))
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Tendsto (fun i => ∫ x, f x ∂(νs i)) l (𝓝 (∫ x, f x ∂ν)) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g, hg⟩ := exists_simpleFunc_dist_le hf hC (show 0 < ε / 3 by positivity)
  have herr (ρ : Measure α) [IsProbabilityMeasure ρ] :
      dist (∫ x, f x ∂ρ) (∫ x, g x ∂ρ) ≤ ε / 3 := by
    have hfi := (MathlibExt.InformationTheory.DonskerVaradhan.integrable_of_bounded
      (μ := ρ) hf hC).1
    rw [dist_eq_norm, ← integral_sub hfi g.integrable_of_isFiniteMeasure]
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const (μ := ρ)
      (f := fun x => f x - g x) (Eventually.of_forall fun x => (dist_eq_norm (f x) (g x)) ▸ hg x)
  have hsimp : Tendsto (fun i => ∫ x, g x ∂(νs i)) l (𝓝 (∫ x, g x ∂ν)) := by
    simp_rw [g.integral_eq_sum g.integrable_of_isFiniteMeasure, smul_eq_mul]
    exact tendsto_finsetSum _ fun y _ => (hset _ (g.measurableSet_fiber y)).mul_const y
  filter_upwards [Metric.tendsto_nhds.mp hsimp (ε / 3) (by positivity)] with i hi
  have htri := dist_triangle4 (∫ x, f x ∂(νs i)) (∫ x, g x ∂(νs i))
    (∫ x, g x ∂ν) (∫ x, f x ∂ν)
  linarith [herr (νs i), herr ν, dist_comm (∫ x, g x ∂ν) (∫ x, f x ∂ν)]

end MeasureTheory

namespace InformationTheory

open MathlibExt.InformationTheory.DonskerVaradhan

/-- Relative entropy has a closed epigraph in its second argument for setwise convergence:
pass to the limit in a moving upper bound, even if the bound is infinite. -/
private theorem klDiv_le_of_tendsto_setwise (μ ν : Measure α) (νs : ι → Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [∀ i, IsProbabilityMeasure (νs i)]
    [l.NeBot] {bs : ι → ℝ≥0∞} {b : ℝ≥0∞}
    (hset : ∀ s, MeasurableSet s → Tendsto (fun i => (νs i).real s) l (𝓝 (ν.real s)))
    (hKL : ∀ᶠ i in l, klDiv μ (νs i) ≤ bs i) (hb : Tendsto bs l (𝓝 b)) : klDiv μ ν ≤ b := by
  rw [klDiv_eq_iSup]
  refine iSup₂_le fun f ⟨hf, C, hC⟩ => ?_
  have hlim := tendsto_integral_of_setwise hset hf.exp (C := exp C) fun x => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hC x))
  have hpos := integral_exp_pos (μ := ν) (integrable_of_bounded hf hC).2
  apply le_of_tendsto_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_const_nhds.sub (hlim.log hpos.ne'))) hb
  filter_upwards [hKL] with i hi
  exact (ofReal_integral_sub_log_integral_exp_le_klDiv hf hC).trans hi

end InformationTheory

namespace InformationTheory

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tiltedProb_real (Y Q : ProbabilityMeasure Ω) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (s : Set Ω) :
    (KernelChannel.mix Y Q t h₀ h₁ : Measure Ω).real s = (1 - t) * (Y : Measure Ω).real s +
      t * (Q : Measure Ω).real s := by
  simp only [KernelChannel.mix, ProbabilityMeasure.coe_mk]
  have hfin (u : ℝ) (μ : ProbabilityMeasure Ω) : (ENNReal.ofReal u • (μ : Measure Ω)) s ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [measureReal_add_apply (hfin _ _) (hfin _ _), measureReal_ennreal_smul_apply,
    measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr h₁),
    ENNReal.toReal_ofReal h₀]

/-- A KL upper bound at every positive tilt passes to the untilted output center.
The first limit is setwise at fixed `t`, so it needs no rate relative to `1 / t`. -/
private theorem klDiv_le_of_vanishing_tilt (y : ℕ → ProbabilityMeasure Ω)
    (R Q : ProbabilityMeasure Ω) (i : ℕ → ℝ) (C a : ℝ)
    (hy : ∀ s, MeasurableSet s → Tendsto (fun n ↦ (y n : Measure Ω).real s) atTop
      (𝓝 ((R : Measure Ω).real s))) (hi : Tendsto i atTop (𝓝 C))
    (hbound : ∀ t : ℝ, 0 < t → t < 1 → ∀ n, klDiv (Q : Measure Ω)
      (ENNReal.ofReal (1 - t) • (y n : Measure Ω) + ENNReal.ofReal t • (Q : Measure Ω)) ≤
      ENNReal.ofReal (C - a + (1 - t) / t * (C - i n))) :
    klDiv (Q : Measure Ω) (R : Measure Ω) ≤
        ENNReal.ofReal (C - a) := by
  have hfixed (t : ℝ) (h₀ : 0 < t) (h₁ : t < 1) :
      klDiv (Q : Measure Ω) (KernelChannel.mix R Q t h₀.le h₁.le : Measure Ω) ≤
        ENNReal.ofReal (C - a) := by
    apply klDiv_le_of_tendsto_setwise (l := atTop (α := ℕ)) _ _
      (fun n ↦ (KernelChannel.mix (y n) Q t h₀.le h₁.le : Measure Ω))
    · intro s hs
      simp only [tiltedProb_real]
      exact ((hy s hs).const_mul _).add tendsto_const_nhds
    · exact Eventually.of_forall (hbound t h₀ h₁)
    · apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      simpa using (tendsto_const_nhds (x := C - a)).add
        (((tendsto_const_nhds (x := C)).sub hi).const_mul ((1 - t) / t))
  let τ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) / 2
  have hτ₀ (n : ℕ) : 0 < τ n := by dsimp [τ]; positivity
  have hτ₁ (n : ℕ) : τ n < 1 := by
    dsimp [τ]
    rw [div_lt_iff₀ (by norm_num), div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hτ : Tendsto τ atTop (𝓝 0) := by
    simpa [τ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  apply klDiv_le_of_tendsto_setwise (l := atTop (α := ℕ)) _ _ (fun n ↦
    (KernelChannel.mix R Q (τ n) (hτ₀ n).le (hτ₁ n).le : Measure Ω))
  · intro s _
    simp only [tiltedProb_real]
    simpa using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hτ).mul_const ((R : Measure Ω).real s)).add
      (hτ.mul_const ((Q : Measure Ω).real s))
  · exact Eventually.of_forall fun n ↦ hfixed _ (hτ₀ n) (hτ₁ n)
  · exact tendsto_const_nhds


end InformationTheory

end


namespace InformationTheory.KernelChannel

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [StandardBorelSpace X] [StandardBorelSpace Y] (W : Kernel X Y) [IsMarkovKernel W]

omit [StandardBorelSpace Y] in
private lemma setwise_of_uniform {y : ℕ → ProbabilityMeasure Y} {R : ProbabilityMeasure Y}
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s : Set Y, MeasurableSet s →
      |(y n : Measure Y).real s - (R : Measure Y).real s| < ε) :
    ∀ s, MeasurableSet s →
      Tendsto (fun n ↦ (y n : Measure Y).real s) atTop (𝓝 ((R : Measure Y).real s)) := by
  intro s hs
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn ↦ hN n hn s hs⟩

/-- **Capacity as an information radius (Kemperman).** Fix a channel between standard Borel
alphabets and a nonempty convex class of admissible input laws. If its capacity $C$, the
supremum of the input–output mutual information in nats, is finite, exactly one output law
$R_*$ has worst admissible expected row divergence $C$. Maximizing the minimum expected
divergence over inputs and minimizing its supremum over output laws both give $C$, even if no
input attains capacity.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §5.4, Theorem 5.9, equations (5.6)–(5.9). -/
theorem capacity_information_radius (S : Set (ProbabilityMeasure X)) (hS : S.Nonempty)
    (hconv : ∀ P ∈ S, ∀ Q ∈ S, ∀ t (h₀ : 0 ≤ t) (h₁ : t ≤ 1), mix P Q t h₀ h₁ ∈ S)
    (hfin : (⨆ P ∈ S, mutualInfoNats W P) < ⊤) :
    let C := ⨆ P ∈ S, mutualInfoNats W P
    (∃! R, (⨆ P ∈ S, expectedRowKL W P R) = C) ∧
      (⨆ P ∈ S, ⨅ R, expectedRowKL W P R) = C ∧ (⨅ R, ⨆ P ∈ S, expectedRowKL W P R) = C := by
  classical
  intro C
  let c := C.toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hC : ENNReal.ofReal c = C := ENNReal.ofReal_toReal hfin.ne
  have bound (P) (hP : P ∈ S) : mutualInfoNats W P ≤ C :=
    le_iSup₂ (f := fun P (_ : P ∈ S) ↦ mutualInfoNats W P) P hP
  have Ifin (P) (hP : P ∈ S) := (lt_of_le_of_lt (bound P hP) hfin).ne
  let T := (mutualInfoNats W) '' S
  have hT : sSup T = C := by simp [T, C, sSup_image', iSup_subtype]
  obtain ⟨v, -, hv, hvT⟩ :=
    exists_seq_tendsto_sSup (hS.image (mutualInfoNats W)) (OrderTop.bddAbove T)
  choose P hP hPv using hvT
  let i (n : ℕ) := (mutualInfoNats W (P n)).toReal
  let y (n : ℕ) := output W (P n)
  have hlim : Tendsto i atTop (𝓝 c) := by
    rw [hT] at hv
    simpa only [i, hPv, Function.comp_def] using (ENNReal.tendsto_toReal hfin.ne).comp hv
  have hcauchy := ProbabilityMeasure.uniform_event_cauchy_of_midpoint_klDiv (y := y) hlim
    (fun m n ↦ ⟨_, klDiv_add_le_midpoint_gap W (P n) (P m) hc (hC ▸
      bound _ (hconv _ (hP n) _ (hP m) _ (by norm_num) (by norm_num)))⟩)
  obtain ⟨R, hR⟩ := ProbabilityMeasure.exists_uniform_event_limit_of_cauchy y hcauchy
  have hset := setwise_of_uniform hR
  have hgap (Q : ProbabilityMeasure X) (hQ : Q ∈ S) : klDiv (output W Q : Measure Y) R ≤
      ENNReal.ofReal (c - (mutualInfoNats W Q).toReal) := by
    apply InformationTheory.klDiv_le_of_vanishing_tilt y R _ i c _ hset hlim
    intro t ht₀ ht₁ n
    exact klDiv_le_perturbation_gap W (P n) Q t ht₀ ht₁ hc (hC ▸
      bound _ (hconv _ (hP n) _ hQ t ht₀.le ht₁.le))
  have hrad : (⨆ Q ∈ S, expectedRowKL W Q R) ≤ C := by
    refine iSup₂_le fun Q hQ ↦ ?_
    rw [expectedRowKL, lintegral_klDiv_eq_mutualInfoNats_add]
    apply (add_le_add le_rfl (hgap Q hQ)).trans
    have hiq := ENNReal.toReal_mono hfin.ne (bound Q hQ)
    conv_lhs => lhs; rw [← ENNReal.ofReal_toReal (Ifin Q hQ)]
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.mpr hiq), add_sub_cancel, hC]
  obtain ⟨hmaxmin, hminmax, hvalue⟩ := expectedRowKL_minimax_of_center W S rfl R hrad
  refine ⟨⟨R, hvalue, ?_⟩, hmaxmin, hminmax⟩
  intro R' hR'
  have hgap' (n : ℕ) : klDiv (y n : Measure Y) R' ≤ ENNReal.ofReal (c - i n) := by
    have h := (le_iSup₂ (f := fun Q (_ : Q ∈ S) ↦ expectedRowKL W Q R') (P n) (hP n)).trans_eq hR'
    rw [expectedRowKL, lintegral_klDiv_eq_mutualInfoNats_add] at h
    have hne := (h.trans_lt hfin).ne
    have hkl := (ENNReal.add_ne_top.mp hne).2
    have hreal := ENNReal.toReal_mono hfin.ne h
    rw [ENNReal.toReal_add (Ifin _ (hP n)) hkl] at hreal
    rw [← ENNReal.ofReal_toReal hkl]
    exact ENNReal.ofReal_le_ofReal (le_sub_iff_add_le'.mpr hreal)
  have hset' := setwise_of_uniform
    (ProbabilityMeasure.uniform_event_convergence_of_klDiv_gap hlim R' hgap')
  apply Subtype.ext
  apply Measure.ext
  intro s hs
  have heq := tendsto_nhds_unique (hset' s hs) (hset s hs)
  change (R' : Measure Y) s = (R : Measure Y) s
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top (R' : Measure Y) s)
    (measure_ne_top (R : Measure Y) s)).mp heq

/-- **Unrestricted channel capacity as a row radius.** For a channel between standard Borel
alphabets with at least one input, if the unconstrained capacity is finite, it is the minimum,
over output reference laws $R$, of the worst row divergence $\sup_x D(W_x\Vert R)$ in nats.
There is exactly one minimizing law.

Source: Y. Polyanskiy and Y. Wu, [*Information Theory: From Coding to
Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf), prepublication
version of August 16, 2024, §5.4, Theorem 5.9, equations (5.7) and (5.10). -/
theorem capacity_eq_row_radius [Nonempty X] (hfin : (⨆ P, mutualInfoNats W P) < ⊤) :
    let C := ⨆ P, mutualInfoNats W P
    (∃! R : ProbabilityMeasure Y, (⨆ x, klDiv (W x) R) = C) ∧
      (⨅ R : ProbabilityMeasure Y, ⨆ x, klDiv (W x) R) = C := by
  classical
  have hS : (Set.univ : Set (ProbabilityMeasure X)).Nonempty :=
    ⟨diracProba (Classical.arbitrary X), by simp⟩
  have h := capacity_information_radius W Set.univ hS (by simp) (by simpa using hfin)
  have hrow := iSup_expectedRowKL_eq_iSup_row W Set.univ (fun _ ↦ Set.mem_univ _)
  simp only [Set.mem_univ, iSup_pos] at hrow
  simpa only [Set.mem_univ, iSup_pos, hrow] using And.intro h.1 h.2.2

end InformationTheory.KernelChannel
