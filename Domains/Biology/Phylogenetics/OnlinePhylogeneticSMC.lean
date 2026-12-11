/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.InverseSimpson
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Representation
public import MathlibExt.Probability.Quantile
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Weights and particle laws for online phylogenetic SMC

A particle is one tree, not one distinct tree topology: repeated particles retain their own
indices. At the next taxon, multinomial resampling and a posterior-invariant move precede the
leaf-attachment proposal. The new weight uses the density of the child's unique parent.

The state spaces below are parameters. In particular, a conditional attachment kernel lives on
one parent's extensions; it need not have a density against the reference measure on *all*
child trees. The averaged proposal, not each such singular kernel, has a density on that space.

Reference: V. Dinh, A. E. Darling and F. A. Matsen IV, *Online Bayesian Phylogenetic Inference:
Theoretical Foundations via Sequential Monte Carlo*, Systematic Biology 67 (2018), 503–517,
doi:10.1093/sysbio/syx087. Numbered locators refer to arXiv:1610.08148.
-/

@[expose] public section

open Convexity MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Domains.Biology.Phylogenetics.OnlineSMC

/-- For `k` nonnegative particle weights `w` with strictly positive sum, the probabilities used
for multinomial resampling form a simplex with coordinates `wᵢ / ∑ⱼ wⱼ` and total mass one.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, §2.2 and proof of Lemma 4.1(1). -/
noncomputable def resamplingSimplex {k : ℕ} (w : Fin k → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) : StdSimplex ℝ (Fin k) where
  weights := Finsupp.equivFunOnFinite.symm (fun i ↦ w i / ∑ j, w j)
  nonneg i := by simpa using div_nonneg (hn i) hs.le
  total := by simp [Finsupp.sum_fintype, ← Finset.sum_div, hs.ne']

/-- The effective sample size of `k` particles with raw real weights is `(∑ wᵢ)² / ∑ wᵢ²`.
It is interpreted as a sample size for nonnegative weights of positive total. On the empty or
all-zero vector Lean's division convention gives zero.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, §6, display before Theorem 6.1. -/
noncomputable def effectiveSampleSize {k : ℕ} (w : Fin k → ℝ) : ℝ :=
  (∑ i, w i) ^ 2 / ∑ i, w i ^ 2

/-- For nonnegative raw weights with positive sum, the ESS equals the inverse Simpson index
of their resampling probabilities, so the same concentration counts particles in both formulas.

Sources: derived here from Dinh, Darling and Matsen, arXiv:1610.08148, §6 (ESS), and
E. H. Simpson, *Measurement of Diversity*, Nature 163 (1949), 688 (concentration). -/
theorem effectiveSampleSize_eq_inverseSimpson {k : ℕ} (w : Fin k → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) : effectiveSampleSize w =
      Ecology.InverseSimpson.inverseSimpson (resamplingSimplex w hn hs) := by
  symm
  apply (Ecology.InverseSimpson.inverseSimpson_eq_iff_sum_sq_eq_inv _ _).2
  simp [resamplingSimplex, effectiveSampleSize, div_pow, ← Finset.sum_div]

/-- For `k` nonnegative particle weights with strictly positive sum, `1 ≤ ESS ≤ k`.
Zero-weight particles count toward `k`.

Sources: derived here from the ESS of Dinh, Darling and Matsen, arXiv:1610.08148, §6,
using the bounds for the inverse Simpson index on the simplex. -/
theorem effectiveSampleSize_bounds {k : ℕ} (w : Fin k → ℝ) (hn : ∀ i, 0 ≤ w i)
    (hs : 0 < ∑ i, w i) : 1 ≤ effectiveSampleSize w ∧ effectiveSampleSize w ≤ k := by
  rw [effectiveSampleSize_eq_inverseSimpson w hn hs]
  exact Ecology.InverseSimpson.inverseSimpson_bounds _

/-- For `k` real weights of nonzero total, `k/ESS = 1 + v/m²`, where `m` is the arithmetic
mean and `v = ∑(wᵢ-m)²/k` is the population variance (divisor `k`, not `k-1`). Thus the
excess over one measures the Cauchy–Schwarz gap. The identity does not require positivity.

Sources: derived here by centering the weights in Dinh, Darling and Matsen,
arXiv:1610.08148, §6, display before Theorem 6.1. -/
theorem card_div_effectiveSampleSize_eq_one_add_relativeVariance {k : ℕ} (w : Fin k → ℝ)
    (hs : (∑ i, w i) ≠ 0) :
    let m := (∑ i, w i) / (k : ℝ)
    (k : ℝ) / effectiveSampleSize w = 1 + ((∑ i, (w i - m) ^ 2) / k) / m ^ 2 := by
  intro m
  have hk : k ≠ 0 := by rintro rfl; simp at hs
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hm : m ≠ 0 := div_ne_zero hs hk'
  have hsum : (∑ i, w i) = m * k := (div_mul_cancel₀ _ hk').symm
  have hc : (∑ i, (w i - m) ^ 2) = (∑ i, w i ^ 2) - (k : ℝ) * m ^ 2 := by
    calc
      _ = ∑ i, (w i ^ 2 - (2 * m) * w i + m ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  rw [hc, effectiveSampleSize, div_div_eq_mul_div, hsum]
  field_simp [hm, hk']
  ring

/-- For parent map `ρ`, unnormalized parent and child posterior densities `u,v`, and proposal
factor `q`, the incremental weight at child `t` is `v(t)/(u(ρ(t)) q(ρ(t),t))`.
Division by zero is zero; the sampling interpretation requires coverage of the child target.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, equation (2.1) and Criterion 3.1. -/
noncomputable def attachmentWeight {R T : Type*} (ρ : T → R) (u : R → ℝ) (v : T → ℝ)
    (q : R → T → ℝ) (t : T) : ℝ := v t / (u (ρ t) * q (ρ t) t)

/-- If the raw child target at `t` vanishes whenever its parent/proposal denominator does,
then its incremental weight times the normalized-parent proposal factor is `v(t)/z`.
The algebra holds for any `z`; for a posterior interpretation `z` is the positive parent evidence.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, Lemma 4.1(4), equation (8.1). -/
theorem attachmentWeight_mul_proposal {R T : Type*} (ρ : T → R) (u : R → ℝ) (v : T → ℝ)
    (q : R → T → ℝ) (t : T) (z : ℝ) (hs : u (ρ t) * q (ρ t) t = 0 → v t = 0) :
    attachmentWeight ρ u v q t * (u (ρ t) / z * q (ρ t) t) = v t / z := by
  rw [show u (ρ t) / z * q (ρ t) t = (u (ρ t) * q (ρ t) t) / z by ring,
    ← mul_div_assoc, attachmentWeight]
  by_cases h : u (ρ t) * q (ρ t) t = 0
  · simp [h, hs h]
  · rw [div_mul_cancel₀ _ h]

/-- For arbitrary real weights on a finite cloud `x`, the self-normalized estimate of a test
`φ` is `∑ᵢ w(xᵢ) φ(xᵢ) / ∑ᵢ w(xᵢ)`. At zero total it is zero by convention.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, §2.2 and proof of Lemma 4.1(5). -/
noncomputable def particleMean {T : Type*} {k : ℕ} (w φ : T → ℝ) (x : Fin k → T) : ℝ :=
  (∑ i, w (x i) * φ (x i)) / ∑ i, w (x i)

/-- For arbitrary real weights on a finite tree cloud, the self-normalized weight average equals
its total weight divided by its ESS, even at a zero denominator by totalized division. It is
an expectation under the resampling probabilities when weights are nonnegative with positive sum.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, proof of Theorem 6.1. -/
theorem particleMean_weight_eq_sum_div_ess {T : Type*} {k : ℕ} (w : T → ℝ) (x : Fin k → T) :
    particleMean w w x = (∑ i, w (x i)) / effectiveSampleSize (fun i ↦ w (x i)) := by
  simp only [particleMean, effectiveSampleSize, ← sq, div_div_eq_mul_div]
  by_cases h : (∑ i, w (x i)) = 0
  · simp [h]
  · field_simp [h]

/-- For prior-times-likelihood `u` on a measured tree space `(T,μ)`, the
normalized density is `u / ∫ u dμ`. It describes a posterior if `u` is nonnegative and
integrable with positive integral. A zero normalizer gives zero, not a probability law.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, §2.1. -/
noncomputable def normalizedDensity {T : Type*} [MeasurableSpace T] (μ : Measure T)
    (u : T → ℝ) (t : T) : ℝ := u t / ∫ r, u r ∂μ

/-- Given an old cloud `x` of `l` trees with weights `w`, the conditional law of `k` new trees
is the product of `k` copies of the mixture of `(Q ∘ P)(xᵢ)` with probabilities `wᵢ/∑ wⱼ`:
resample with replacement, move by `P`, then attach by `Q`. For sampling, `P,Q` are Markov
kernels, `l>0` and weights are nonnegative. At zero total the extension resamples uniformly.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, §2.2, Figure 1; the zero-total convention
is an extension used here, not a claim about the algorithm in the paper. -/
noncomputable def offspringLaw {R T : Type*} [MeasurableSpace R] [MeasurableSpace T]
    {l : ℕ} (k : ℕ) (w : R → ℝ) (P : Kernel R R) (Q : Kernel R T) (x : Fin l → R) :
    Measure (Fin k → T) :=
  let s := ∑ j, w (x j)
  Measure.pi fun _ : Fin k ↦ ∑ i, ENNReal.ofReal (if s = 0 then (l : ℝ)⁻¹ else w (x i) / s) •
    (Q ∘ₖ P) (x i)

open Filter Topology

/-- If empirical first and second moments of real particle weights tend to `a ≠ 0` and `b`
respectively along a filter, then the inverse ESS fraction tends to `b/a²`. Cloud sizes
may vary. No independence is assumed: it is the convergence of the two indicated moments,
not a law of large numbers for arbitrary particles, that is used here.

Sources: derived here from the ESS formula in Dinh, Darling and Matsen, arXiv:1610.08148,
§6 and the proof of Theorem 6.1. -/
theorem inverseEssFraction_tendsto_of_moments {I : Type*} {l : Filter I} {K : I → ℕ}
    (w : (m : I) → Fin (K m) → ℝ) {a b : ℝ} (ha : a ≠ 0)
    (h₁ : Tendsto (fun m ↦ (∑ i, w m i) / (K m : ℝ)) l (𝓝 a))
    (h₂ : Tendsto (fun m ↦ (∑ i, w m i ^ 2) / (K m : ℝ)) l (𝓝 b)) :
    Tendsto (fun m ↦ (K m : ℝ) / effectiveSampleSize (w m)) l (𝓝 (b / a ^ 2)) := by
  apply (h₂.div (h₁.pow 2) (pow_ne_zero _ ha)).congr
  intro m
  change ((∑ i, w m i ^ 2) / (K m : ℝ)) / (((∑ i, w m i) / (K m : ℝ)) ^ 2) = _
  simp only [effectiveSampleSize, div_pow, div_div_eq_mul_div]
  congr 1
  by_cases hk : (K m : ℝ) = 0
  · simp [hk]
  · rw [sq (K m : ℝ), ← mul_assoc, div_mul_cancel₀ _ hk, mul_comm]

/-- For a parent map `ρ`, parent and child densities `u,v`, and attachment factor `q`, put
`d(t) = u(ρ(t)) q(ρ(t),t)` and `h=v/d`. Suppose `∫v=1`, and `v` vanishes almost everywhere
where `d` does. If, along a filter, the averages of `h` and `h²` on the proposed clouds tend
to their respective integrals against `d`, then the inverse ESS fraction tends to `∫v²/d`.
Here `u,v` are the normalized densities in the sampling interpretation; the statement is the
moment-to-integral implication, not an assertion that the proposal averages converge.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, Theorem 6.1 and its proof. -/
theorem inverseEssFraction_tendsto_of_attachmentAverages {I R T : Type*} [MeasurableSpace T]
    {l : Filter I} (ν : Measure T) (ρ : T → R) (u : R → ℝ) (v : T → ℝ) (q : R → T → ℝ)
    {K : I → ℕ} (x : (m : I) → Fin (K m) → T) (hv : ∫ t, v t ∂ν = 1)
    (hs : ∀ᵐ t ∂ν, u (ρ t) * q (ρ t) t = 0 → v t = 0) :
    let d := fun t ↦ u (ρ t) * q (ρ t) t
    let h := attachmentWeight ρ u v q
    Tendsto (fun m ↦ (∑ i, h (x m i)) / (K m : ℝ)) l (𝓝 (∫ t, h t * d t ∂ν)) →
    Tendsto (fun m ↦ (∑ i, h (x m i) ^ 2) / (K m : ℝ)) l (𝓝 (∫ t, h t ^ 2 * d t ∂ν)) →
    Tendsto (fun m ↦ (K m : ℝ) / effectiveSampleSize (fun i ↦ h (x m i))) l
      (𝓝 (∫ t, v t ^ 2 / d t ∂ν)) := by
  intro d h h₁ h₂
  have hfirst : ∫ t, h t * d t ∂ν = 1 := by
    rw [← hv]
    apply integral_congr_ae
    filter_upwards [hs] with t ht
    change v t / d t * d t = v t
    by_cases hd : d t = 0
    · simp [hd, ht hd]
    · exact div_mul_cancel₀ _ hd
  have hsecond : ∫ t, h t ^ 2 * d t ∂ν = ∫ t, v t ^ 2 / d t ∂ν := by
    apply integral_congr_ae
    filter_upwards with t
    change (v t / d t) ^ 2 * d t = v t ^ 2 / d t
    by_cases hd : d t = 0
    · simp [hd]
    · field_simp
  rw [hfirst] at h₁
  rw [hsecond] at h₂
  simpa using inverseEssFraction_tendsto_of_moments (fun m i ↦ h (x m i)) one_ne_zero h₁ h₂

/-- For parent and child reference measures `μ,ν`, assume that the raw child target vanishes
`ν`-almost everywhere where the raw parent/proposal product does. Integrating the weight
against the proposed density gives the ratio of the child and parent evidences. This is an
expectation when the proposal factor times the normalized parent is a probability density and
the evidences are positive and finite; the integral identity uses total real division.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, equations (8.1)–(8.2). -/
theorem integral_attachmentWeight_mul_proposal {R T : Type*} [MeasurableSpace R] [MeasurableSpace T]
    (μ : Measure R) (ν : Measure T) (ρ : T → R) (u : R → ℝ) (v : T → ℝ) (q : R → T → ℝ)
    (hs : ∀ᵐ t ∂ν, u (ρ t) * q (ρ t) t = 0 → v t = 0) :
    (∫ t, attachmentWeight ρ u v q t * (normalizedDensity μ u (ρ t) * q (ρ t) t) ∂ν) =
      (∫ t, v t ∂ν) / ∫ r, u r ∂μ := by
  rw [← integral_div]
  exact integral_congr_ae (hs.mono fun t ht ↦ attachmentWeight_mul_proposal ρ u v q t _ ht)

/-- For a measured state space with nonnegative integrable raw density `u` of positive integral,
the posterior is the measure with density `u/∫u` against `μ`. As a total expression it uses the
positive part of that quotient, including zero for a zero normalizer.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, §2.1. -/
noncomputable def posterior {T : Type*} [MeasurableSpace T] (μ : Measure T) (u : T → ℝ) :
    Measure T := μ.withDensity fun t ↦ ENNReal.ofReal (normalizedDensity μ u t)

/-- Conditions for a one-leaf update between measured parent and child spaces. The pruning map
and nonnegative proposal factor are measurable. The factor is positive exactly on pairs with
the indicated parent; each attachment law is supported on that parent's fiber. The move and
attachment are Markov kernels, the move preserves the parent posterior, and the attachment of
that posterior has density `p(ρ(t)) q(ρ(t),t)` against the child reference measure, where `p`
is the normalized parent density. The raw child target vanishes almost everywhere where its
parent density vanishes. The reference and raw densities are arguments, not counting measures
or uniform priors implicitly imposed on the trees.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, Criteria 3.1 and 3.7, Lemma 4.1(3–4)
and Lemma 5.1. The density and coverage conditions make the tree-coordinate assumptions explicit. -/
def IsAttachmentStep {R T : Type*} [MeasurableSpace R] [MeasurableSpace T]
    (μ : Measure R) (ν : Measure T) (u : R → ℝ) (v : T → ℝ) (ρ : T → R) (q : R → T → ℝ)
    (P : Kernel R R) (Q : Kernel R T) : Prop :=
  Measurable ρ ∧ Measurable (Function.uncurry q) ∧ (∀ r t, 0 ≤ q r t) ∧
    (∀ r t, 0 < q r t ↔ ρ t = r) ∧ (∀ r, ∀ᵐ t ∂Q r, ρ t = r) ∧
    IsMarkovKernel P ∧ IsMarkovKernel Q ∧ P.Invariant (posterior μ u) ∧
    Q ∘ₘ posterior μ u = ν.withDensity (fun t ↦ ENNReal.ofReal
      (normalizedDensity μ u (ρ t) * q (ρ t) t)) ∧
    (∀ᵐ t ∂ν, u (ρ t) = 0 → v t = 0)

section Generations

variable {T : ℕ → Type*} [∀ n, MeasurableSpace (T n)]

/-- At the initial generation weights are one. At each subsequent generation the weight of a
child is its raw target density divided by its pruned parent's raw target density times the
attachment factor; division at zero gives zero. Stage zero denotes the chosen starting stage.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, equation (2.1) and Theorem 4.2. -/
noncomputable def generationWeight (u : ∀ n, T n → ℝ) (ρ : ∀ n, T (n + 1) → T n)
    (q : ∀ n, T n → T (n + 1) → ℝ) : (n : ℕ) → T n → ℝ
  | 0 => fun _ ↦ 1
  | n + 1 => attachmentWeight (ρ n) (u n) (u (n + 1)) (q n)

/-- For particle counts `K(n,m)`, where `m` indexes runs, the joint law of the generation-`n`
cloud starts with `initial(m)` and recursively mixes `offspringLaw` against the preceding cloud
law. Conditional on that cloud, its successors are independent draws after multinomial
selection, move `P` and attachment `Q`; no unconditional independence is imposed. The sampling
interpretation requires a probability measure `initial(m)`, positive counts, Markov kernels and
nonnegative measurable weights. The usual proportional selection requires positive total weight;
the zero-total extension uses uniform selection.

Sources: Dinh, Darling and Matsen, arXiv:1610.08148, §2.2, Figure 1 and Lemma 4.1. -/
noncomputable def cloudLaw (w : ∀ n, T n → ℝ) (P : ∀ n, Kernel (T n) (T n))
    (Q : ∀ n, Kernel (T n) (T (n + 1))) (K : ℕ → ℕ → ℕ)
    (initial : ∀ m, Measure (Fin (K 0 m) → T 0)) (m : ℕ) :
    (n : ℕ) → Measure (Fin (K n m) → T n)
  | 0 => initial m
  | n + 1 => (cloudLaw w P Q K initial m n).bind (offspringLaw (K (n + 1) m) (w n) (P n) (Q n))

end Generations

/-- The seed is a point-mass singleton, or a growing prefix from a probability path law `B`
after a fixed burn-in `d`. The shifted law must be absolutely continuous with respect to a
stationary shift-ergodic probability path law `S` whose coordinate-zero marginal is the target.
The actual time-zero marginal of `B` need not be the target. A stationary ergodic start takes
`B=S` and `d=0`; an absolutely continuous nonstationary start also needs no burn-in. The
condition transfers almost-sure ergodic events and does not posit convergence of later clouds.

Sources: Dinh, Darling and Matsen, doi:10.1093/sysbio/syx087, Theorem 10 (initialization);
the dominated path-law condition is a sufficient model here, not a necessity in the source. -/
def IsSamplerStart {T : Type*} [MeasurableSpace T] (π : Measure T) (k : ℕ → ℕ)
    (initial : ∀ m, Measure (Fin (k m) → T)) : Prop :=
  (∃ root, π = Measure.dirac root ∧ ∀ m, k m = 1 ∧ initial m = Measure.dirac (fun _ ↦ root)) ∨
    ∃ (B S : Measure (ℕ → T)) (d : ℕ), IsProbabilityMeasure B ∧ IsProbabilityMeasure S ∧
      Ergodic (fun x j ↦ x (j + 1)) S ∧ S.map (fun x ↦ x 0) = π ∧
      B.map (fun x j ↦ x (j + d)) ≪ S ∧ Tendsto k atTop atTop ∧
      ∀ m, initial m = B.map (fun x (i : Fin (k m)) ↦ x (i.val + d))

/-- For a stationary shift-ergodic probability path law with target time-zero marginal and
`k(m) → ∞`, its prefixes of lengths `k(m)` satisfy the sampler initialization without burn-in.

Sources: Dinh, Darling and Matsen, doi:10.1093/sysbio/syx087, Theorem 10 (stationary case). -/
theorem isSamplerStart_of_stationary {T : Type*} [MeasurableSpace T] (B : Measure (ℕ → T))
    [IsProbabilityMeasure B] (π : Measure T) (k : ℕ → ℕ) (he : Ergodic (fun x j ↦ x (j + 1)) B)
    (hπ : B.map (fun x ↦ x 0) = π) (hk : Tendsto k atTop atTop) :
    IsSamplerStart π k (fun m ↦ B.map (fun x (i : Fin (k m)) ↦ x i.val)) := by
  refine Or.inr ⟨B, B, 0, inferInstance, inferInstance, he, hπ, ?_, hk, fun _ ↦ rfl⟩
  change B.map id ≪ B
  rw [Measure.map_id]

/-- Given a probability law `L` on a nonempty standard Borel cloud space and a measurable real
readout `s`, use two independent uniform coordinates. The first selects the common quantile of
`s` under `L`; the second samples a whole cloud from its conditional law given that value.
Using the same pair at every budget specifies a coupling for this fixed readout, not a claim
about independent reruns or a coupling that works simultaneously for every readout. The map is
defined for any `s`; measurability is needed for the probability interpretation.

Sources: construction here using inverse-transform sampling and regular conditional laws;
R. Durrett, *Probability: Theory and Examples*, 5th ed., Theorem 3.2.8; O. Kallenberg,
*Foundations of Modern Probability*, 3rd ed., Lemma 4.22. -/
noncomputable def coupledCloud {C : Type*} [Nonempty C] [MeasurableSpace C] [StandardBorelSpace C]
    (L : Measure C) (hL : IsProbabilityMeasure L) (s : C → ℝ)
    (ω : unitInterval × unitInterval) : C :=
  letI := hL
  let κ := (L.map (fun x ↦ (s x, x))).condKernel
  (Kernel.exists_measurable_map_eq_unitInterval κ).choose (cdfQuantile (L.map s) (ω.1 : ℝ)) ω.2

private lemma measurable_coupledCloud {C : Type*} [Nonempty C] [MeasurableSpace C]
    [StandardBorelSpace C] (L : Measure C) (hL : IsProbabilityMeasure L) (s : C → ℝ) :
    Measurable (coupledCloud L hL s) := by
  let _ := hL
  let κ := (L.map (fun x ↦ (s x, x))).condKernel
  exact (Kernel.exists_measurable_map_eq_unitInterval κ).choose_spec.1.comp
    (((measurable_cdfQuantile _).comp (measurable_subtype_coe.comp measurable_fst)).prodMk
      measurable_snd)

/-- For a probability law `L` on a nonempty standard Borel cloud space and measurable real
readout `s`, the selected quantile together with its sampled cloud has exactly the joint law
of `(s(x),x)` under `L`. In particular the selected quantile is the actual cloud's readout
almost surely, not an independently sampled variable of the same marginal law.

Sources: derived here by inverse-transform sampling and disintegration; O. Kallenberg,
*Foundations of Modern Probability*, 3rd ed., Lemma 4.22 and Theorem 8.5. -/
theorem map_quantile_coupledCloud {C : Type*} [Nonempty C] [MeasurableSpace C]
    [StandardBorelSpace C] (L : Measure C) (hL : IsProbabilityMeasure L) (s : C → ℝ)
    (hs : Measurable s) :
    volume.map (fun ω : unitInterval × unitInterval ↦
      (cdfQuantile (L.map s) (ω.1 : ℝ), coupledCloud L hL s ω)) = L.map (fun x ↦ (s x, x)) := by
  let _ := hL
  let _ : IsProbabilityMeasure (L.map s) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).2 hL
  let J := L.map (fun x ↦ (s x, x))
  let κ := J.condKernel
  have hf := (Kernel.exists_measurable_map_eq_unitInterval κ).choose_spec
  let U := fun z : unitInterval ↦ cdfQuantile (L.map s) (z : ℝ)
  have hU : MeasurePreserving U volume (L.map s) :=
    (show MeasurePreserving (cdfQuantile (L.map s)) _ _ from
      ⟨measurable_cdfQuantile _, map_cdfQuantile_restrict_Icc _⟩).comp
      unitInterval.measurePreserving_coe
  have hpair : Measurable (fun ω : unitInterval × unitInterval ↦
      (cdfQuantile (L.map s) (ω.1 : ℝ), coupledCloud L hL s ω)) :=
    (hU.measurable.comp measurable_fst).prodMk (measurable_coupledCloud L hL s)
  have hfst : J.fst = L.map s := Measure.fst_map_prodMk hs measurable_id
  change _ = J
  rw [← J.disintegrate κ]
  ext A hA
  rw [Measure.map_apply hpair hA, Measure.volume_eq_prod, Measure.prod_apply (hpair hA),
    Measure.compProd_apply hA, hfst]
  conv_rhs => rw [← hU.map_eq, lintegral_map (κ.measurable_kernel_prodMk_left hA) hU.measurable]
  apply lintegral_congr
  intro z
  rw [← hf.2 (U z), Measure.map_apply hf.1.of_uncurry_left (measurable_prodMk_left hA)]
  rfl

/-- When `L` is a probability measure on a nonempty standard Borel cloud space and the real
readout is measurable, sampling a whole cloud with the two independent uniform coordinates
preserves its entire law `L`, not just the distribution of the readout.

Sources: second marginal of `map_quantile_coupledCloud`, derived here by disintegration;
O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Theorem 8.5. -/
theorem map_coupledCloud {C : Type*} [Nonempty C] [MeasurableSpace C] [StandardBorelSpace C]
    (L : Measure C) (hL : IsProbabilityMeasure L) (s : C → ℝ) (hs : Measurable s) :
    volume.map (coupledCloud L hL s) = L := by
  have h := congrArg Measure.snd (map_quantile_coupledCloud L hL s hs)
  have hq : Measurable (fun ω : unitInterval × unitInterval ↦ cdfQuantile (L.map s) (ω.1 : ℝ)) :=
    (measurable_cdfQuantile _).comp (measurable_subtype_coe.comp measurable_fst)
  rw [Measure.snd_map_prodMk hq (measurable_coupledCloud L hL s)] at h
  exact h.trans ((Measure.snd_map_prodMk hs measurable_id).trans (Measure.map_id (μ := L)))

end Domains.Biology.Phylogenetics.OnlineSMC
