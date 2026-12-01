/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import MathlibExt.Probability.Distributions.BinomialEventCount
public import MathlibExt.Probability.Distributions.BinomialMoments

/-!
# Read-orientation bias in paired-end sequencing

Costello et al. distinguish two statistics. At a candidate C→A or G→T site, FoxoG is the
fraction of **alternate-supporting reads** in the artifact orientation (G→T on read 1 or C→A on
read 2). At the sample level, ArtQ measures excess errors per **base call**, not the probability
of a binomial tail at a site. The two denominators are not interchangeable.

The site-level null model assumes independent, equally likely orientations for the alternate
reads of a true mutation. The sample-level estimate assumes that other sources contribute errors
symmetrically to the two orientations. These are modeling assumptions, not universal properties
of sequencing data.

Source: M. Costello et al., *Nucleic Acids Research* 41 (2013), e67,
[doi:10.1093/nar/gks1443](https://doi.org/10.1093/nar/gks1443), Results and Figure 9.
-/

@[expose] public section

namespace Domains.Biology.Omics.ReadOrientationBias

open MeasureTheory ProbabilityTheory

/-- Fraction of the `a` alternate-supporting reads in the artifact orientation. There is no
observation at zero support, and an orientation count greater than the support is invalid. -/
noncomputable def foxoG (a aOx : ℕ) : Option ℝ :=
  if 0 < a ∧ aOx ≤ a then some ((aOx : ℝ) / a) else none

/-- A valid observation gives the ratio of the two counts. -/
theorem foxoG_eq_some {a k : ℕ} (ha : 0 < a) (hk : k ≤ a) :
    foxoG a k = some ((k : ℝ) / a) := by simp [foxoG, ha, hk]

/-- A reported FoxoG fraction is in the closed unit interval. -/
theorem foxoG_mem_Icc {a k : ℕ} {f : ℝ} (hf : foxoG a k = some f) : f ∈ Set.Icc 0 1 := by
  unfold foxoG at hf
  split at hf
  next h =>
    obtain ⟨ha, hk⟩ := h
    cases hf
    exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr ha)).mpr (by exact_mod_cast hk)⟩
  next => contradiction

/-- At fixed positive support, moving an alternate read into the artifact orientation strictly
increases its reported fraction. -/
theorem foxoG_lt_of_lt {a j k : ℕ} {f g : ℝ} (hf : foxoG a j = some f)
    (hg : foxoG a k = some g) (hjk : j < k) : f < g := by
  unfold foxoG at hf hg
  split at hf <;> try contradiction
  next h =>
    split at hg <;> try contradiction
    cases hf
    cases hg
    exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr h.1)).mpr (by exact_mod_cast hjk)

/-- The two substitutions targeted by the OxoG filter, and its untargeted controls. -/
inductive Substitution where
  | gToT
  | cToA
  | other
  deriving DecidableEq

/-- Position of an observation within a paired-end read, not its genomic alignment strand. -/
inductive ReadEnd where
  | first
  | second
  deriving DecidableEq

/-- Score the alternate-supporting read ends of a targeted substitution: count read 1 for
G→T and read 2 for C→A. For other substitutions this targeted statistic is not reported;
this does not model the paper's separate plotting convention for control substitutions. -/
noncomputable def foxoGOfReads (s : Substitution) (reads : List ReadEnd) : Option ℝ :=
  match s with
  | .gToT => foxoG reads.length (reads.count .first)
  | .cToA => foxoG reads.length (reads.count .second)
  | .other => none

/-- Costello et al.'s fitted pass criterion for MuTect calls. Only C→A/G→T calls are subject
to the cut. The pass side is strictly above the line in Figure 9. -/
def PassesOxoGFilter (s : Substitution) (fraction tumorLod : ℝ) : Prop :=
  s ≠ .other → -10 + (100 / 3) * fraction < tumorLod

/-- A targeted call on or below the line is filtered out; other substitutions always pass. -/
theorem not_passesOxoGFilter_iff {s : Substitution} {f lod : ℝ} :
    ¬ PassesOxoGFilter s f lod ↔ s ≠ .other ∧ lod ≤ -10 + (100 / 3) * f := by
  classical
  simp [PassesOxoGFilter]

/-- Signed excess of artifact-consistent over mirror-image alternate calls per eligible C/G
base call, including reference and other calls in the denominator. Subtraction is in `ℝ`, not
truncated in `ℕ`. At zero depth the quotient is totalized to zero, not an estimated rate. -/
noncomputable def artifactRate (consistent mirror total : ℕ) : ℝ :=
  ((consistent : ℝ) - mirror) / total

/-- At fixed depth, equal background contributions to both orientations cancel. -/
theorem artifactRate_add_background (consistent mirror total b : ℕ) :
    artifactRate (consistent + b) (mirror + b) total = artifactRate consistent mirror total := by
  simp [artifactRate]

/-- The finite Phred score of a positive excess rate. The real logarithm is total in Lean;
`artQ` is interpreted as a quality score only for positive rates. Use `sampleArtQ` for counts. -/
noncomputable def artQ (rate : ℝ) : ℝ := -10 * Real.logb 10 rate

/-- A smaller positive artifact rate has a strictly larger ArtQ. -/
theorem artQ_strictAntiOn : StrictAntiOn artQ (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact (mul_lt_mul_left_of_neg (by norm_num : (-10 : ℝ) < 0)).mpr
    (Real.logb_lt_logb (by norm_num) hx hxy)

/-- A rate of one in ten to the `d` has Phred score `10 d`. -/
theorem artQ_inv_pow_ten (d : ℕ) : artQ ((10 : ℝ) ^ d)⁻¹ = 10 * d := by
  rw [artQ, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

/-- The sample cutoff is strict: a positive rate of exactly one per thousand scores 30. -/
theorem thirty_lt_artQ_iff {r : ℝ} (hr : 0 < r) : 30 < artQ r ↔ r < 1 / 1000 := by
  have h30 : artQ (1 / 1000) = 30 := by
    convert artQ_inv_pow_ten 3 using 1 <;> norm_num
  rw [← h30, artQ, artQ, mul_lt_mul_left_of_neg (by norm_num : (-10 : ℝ) < 0)]
  exact Real.logb_lt_logb_iff (by norm_num) hr (by norm_num)

/-- A finite sample score requires disjoint counts that fit within the total and a positive
excess. A zero or negative estimate has no finite Phred score here; no pseudocount is added. -/
noncomputable def sampleArtQ (consistent mirror total : ℕ) : Option ℝ :=
  if mirror < consistent ∧ consistent + mirror ≤ total then
    some (artQ (artifactRate consistent mirror total)) else none

/-- For valid counts with positive excess, the published sample cutoff is equivalent to an
integer comparison, without rounding a logarithm. -/
theorem sampleArtQ_gt_thirty_iff {c m n : ℕ} (hmc : m < c) (hn : c + m ≤ n) :
    (∃ q, sampleArtQ c m n = some q ∧ 30 < q) ↔ 1000 * (c - m) < n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcm : (m : ℝ) < c := by exact_mod_cast hmc
  have hr : 0 < artifactRate c m n := div_pos (sub_pos.mpr hcm) hn'
  simp only [sampleArtQ, hmc, hn, and_self, ite_true, Option.some.injEq, exists_eq_left']
  rw [thirty_lt_artQ_iff hr, artifactRate, div_lt_div_iff₀ hn' (by norm_num)]
  rw [← Nat.cast_sub hmc.le, one_mul, mul_comm]
  exact_mod_cast Iff.rfl

/-- The count law under independent, fair orientations at a true variant with `a` alternate
reads. This is a probability measure on natural counts, including the no-read case. -/
noncomputable def nullCountLaw (a : ℕ) : Measure ℕ :=
  binomial a ⟨1 / 2, by norm_num, by norm_num⟩

/-- If `E i` means that alternate read `i` is in the artifact orientation, independence and
probability one half for each event give the stated binomial count law. -/
theorem hasLaw_nullCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : ℕ}
    {E : Fin a → Set Ω} (hmeas : ∀ i, MeasurableSet (E i)) (hind : iIndepSet E μ)
    (hfair : ∀ i, μ.real (E i) = 1 / 2) :
    HasLaw (fun ω => {i | ω ∈ E i}.ncard) (nullCountLaw a) μ :=
  hind.hasLaw_ncard_binomial hmeas hfair

/-- Under the null the probability of exactly `k` artifact-oriented reads is `choose a k / 2^a`.
The binomial coefficient makes this zero outside the support. -/
theorem nullCountLaw_mass (a k : ℕ) : (nullCountLaw a).real {k} = a.choose k / (2 : ℝ) ^ a := by
  rw [nullCountLaw, binomial_real_singleton]
  change (a.choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (a - k) = _
  by_cases hk : k ≤ a
  · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    simp [div_eq_mul_inv]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

/-- Flipping all orientations pairs the outcomes `k` and `a - k` of equal null probability. -/
theorem nullCountLaw_symm {a k : ℕ} (hk : k ≤ a) :
    (nullCountLaw a).real {k} = (nullCountLaw a).real {a - k} := by
  rw [nullCountLaw_mass, nullCountLaw_mass, Nat.choose_symm hk]

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {a : ℕ} {X : Ω → ℕ}

private theorem hasLaw_cast_count (hX : HasLaw X (nullCountLaw a) μ) :
    HasLaw (fun ω => (X ω : ℝ)) Bin(ℝ, a, ⟨1 / 2, by norm_num, by norm_num⟩) μ :=
  (hasLaw_map (X := (Nat.cast : ℕ → ℝ)) (by fun_prop)).comp hX

/-- Expected artifact-oriented read count under the null, including at support zero. -/
theorem nullCount_mean (hX : HasLaw X (nullCountLaw a) μ) :
    (∫ ω, (X ω : ℝ) ∂μ) = a / 2 := by
  rw [integral_of_hasLaw_binomial (hasLaw_cast_count hX)]
  change 1 / 2 * (a : ℝ) = a / 2
  ring

/-- Count variance under the null: each of the `a` independent orientations contributes `1/4`. -/
theorem nullCount_variance (hX : HasLaw X (nullCountLaw a) μ) :
    Var[fun ω => (X ω : ℝ); μ] = a / 4 := by
  rw [variance_of_hasLaw_binomial (hasLaw_cast_count hX)]
  change (a : ℝ) * (1 / 2) * (1 - 1 / 2) = a / 4
  ring

/-- At positive support the optional observed fraction agrees almost surely with the real
binomial proportion. No zero-depth value is used in the fraction moments. -/
theorem foxoG_ae_eq_some (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    ∀ᵐ ω ∂μ, foxoG a (X ω) = some ((X ω : ℝ) / a) := by
  filter_upwards [ae_le_of_hasLaw_binomial hX] with ω hk using foxoG_eq_some ha hk

private theorem foxoG_getD_ae (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    (fun ω => (foxoG a (X ω)).getD 0) =ᵐ[μ] fun ω => (X ω : ℝ) / a := by
  filter_upwards [foxoG_ae_eq_some ha hX] with ω hf using by simp [hf]

/-- Given positive support, the null FoxoG fraction is centered at one half. -/
theorem foxoG_mean (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    (∫ ω, (foxoG a (X ω)).getD 0 ∂μ) = 1 / 2 := by
  rw [integral_congr_ae (foxoG_getD_ae ha hX), integral_div, nullCount_mean hX]
  field_simp [Nat.cast_ne_zero.mpr ha.ne']

/-- The null variance of FoxoG is `1/(4a)`, rather than the count variance `a/4`. -/
theorem foxoG_variance (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    Var[fun ω => (foxoG a (X ω)).getD 0; μ] = 1 / (4 * a) := by
  rw [variance_congr (foxoG_getD_ae ha hX)]
  simp only [div_eq_mul_inv, variance_mul_const, nullCount_variance hX]
  field_simp [Nat.cast_ne_zero.mpr ha.ne']

/-- The standard deviation of FoxoG decreases as the inverse square root of support. -/
theorem foxoG_stddev (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    √(Var[fun ω => (foxoG a (X ω)).getD 0; μ]) = 1 / (2 * √(a : ℝ)) := by
  rw [foxoG_variance ha hX, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

end Moments

end Domains.Biology.Omics.ReadOrientationBias
