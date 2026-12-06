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

Costello et al. distinguish two statistics. At a candidate site, `foxoG` is the fraction of
**alternate-supporting reads** in the artifact orientation. The instrument observes G→T on read 1
or C→A on read 2. In reference coordinates this is F1R2 for a G→T call and F2R1 for a C→A call;
`foxoGOfReads` uses both the read end and its alignment strand. `PassesOxoGFilter` combines this
fraction with the tumor log-odds score. At the sample level, `sampleArtQ` scores excess errors per
**eligible base call**, not a binomial tail probability. The two denominators differ.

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

/-- For `a` alternate-supporting reads of which `aOx` have the artifact orientation, return
`some (aOx / a)` as a real fraction if `0 < a` and `aOx ≤ a`; otherwise return `none`. -/
noncomputable def foxoG (a aOx : ℕ) : Option ℝ :=
  if 0 < a ∧ aOx ≤ a then some ((aOx : ℝ) / a) else none

/-- For natural counts `a` and `k`, if `0 < a` and `k ≤ a`, then `foxoG a k = some (k / a)`
with division in the reals. -/
theorem foxoG_eq_some {a k : ℕ} (ha : 0 < a) (hk : k ≤ a) :
    foxoG a k = some ((k : ℝ) / a) := by simp [foxoG, ha, hk]

/-- For natural counts `a` and `k` and a real number `f`, if `foxoG a k = some f`, then
`0 ≤ f ≤ 1`. -/
theorem foxoG_mem_Icc {a k : ℕ} {f : ℝ} (hf : foxoG a k = some f) : f ∈ Set.Icc 0 1 := by
  unfold foxoG at hf
  split at hf
  next h =>
    obtain ⟨ha, hk⟩ := h
    cases hf
    exact ⟨by positivity, (div_le_one (Nat.cast_pos.mpr ha)).mpr (by exact_mod_cast hk)⟩
  next => contradiction

/-- For natural counts `a`, `j`, `k` and real fractions `f`, `g`, if `foxoG a j = some f`,
`foxoG a k = some g`, and `j < k`, then `f < g`. -/
theorem foxoG_lt_of_lt {a j k : ℕ} {f g : ℝ} (hf : foxoG a j = some f)
    (hg : foxoG a k = some g) (hjk : j < k) : f < g := by
  unfold foxoG at hf hg
  split at hf <;> try contradiction
  next h =>
    split at hg <;> try contradiction
    cases hf
    cases hg
    exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr h.1)).mpr (by exact_mod_cast hjk)

/-- Substitution expressed on the forward reference strand: G→T, C→A, or any other change. -/
inductive Substitution where
  | gToT
  | cToA
  | other
  deriving DecidableEq

/-- Which instrument read of a paired-end fragment supplied the observation: read 1 or read 2. -/
inductive ReadEnd where
  | first
  | second
  deriving DecidableEq

/-- Genomic alignment strand of an observed read: forward or reverse relative to the reference. -/
inductive AlignmentStrand where
  | forward
  | reverse
  deriving DecidableEq

/-- The F1R2 orientation is read 1 aligned forward or read 2 aligned reverse (`true`).
Read 1 aligned reverse and read 2 aligned forward are F2R1 (`false`). -/
def ReadEnd.isF1R2 : ReadEnd → AlignmentStrand → Bool
  | .first, .forward | .second, .reverse => true
  | .first, .reverse | .second, .forward => false

/-- For `a > 0` alternate-supporting reads, return `some (k / a)`, where `k` counts F1R2 reads
(read 1 forward or read 2 reverse) for a reference G→T call, and F2R1 reads (read 1 reverse or
read 2 forward) for a reference C→A call. Return `none` for an empty list or another substitution;
the separate plotting convention for control substitutions is not part of this statistic. -/
noncomputable def foxoGOfReads (s : Substitution) (reads : List (ReadEnd × AlignmentStrand)) :
    Option ℝ :=
  match s with
  | .gToT => foxoG reads.length (reads.countP fun r => r.1.isF1R2 r.2)
  | .cToA => foxoG reads.length (reads.countP fun r => !r.1.isF1R2 r.2)
  | .other => none

/-- A reference C→A or G→T call with FoxoG fraction `f` passes exactly when
`tumorLod > −10 + (100/3) · f` (Figure 9); all other substitutions pass for all real scores. -/
def PassesOxoGFilter (s : Substitution) (fraction tumorLod : ℝ) : Prop :=
  s ≠ .other → -10 + (100 / 3) * fraction < tumorLod

/-- For any substitution `s` and real scores `f`, `lod`, `PassesOxoGFilter s f lod` fails if
and only if `s` is G→T or C→A and `lod ≤ −10 + (100/3) · f`. -/
theorem not_passesOxoGFilter_iff {s : Substitution} {f lod : ℝ} :
    ¬ PassesOxoGFilter s f lod ↔ s ≠ .other ∧ lod ≤ -10 + (100 / 3) * f := by
  classical
  simp [PassesOxoGFilter]

/-- For `c` artifact-consistent and `m` mirror alternate calls among `n` eligible C/G base
calls, the signed excess rate is `(c − m) / n` in the reals. The denominator includes reference
and other calls. At `n = 0` the function returns `0`, not an estimated rate. -/
noncomputable def artifactRate (consistent mirror total : ℕ) : ℝ :=
  ((consistent : ℝ) - mirror) / total

/-- For all natural counts `c`, `m`, `n`, `b`, adding `b` to both orientation counts while
holding depth fixed gives `artifactRate (c + b) (m + b) n = artifactRate c m n`, even at `n = 0`. -/
theorem artifactRate_add_background (consistent mirror total b : ℕ) :
    artifactRate (consistent + b) (mirror + b) total = artifactRate consistent mirror total := by
  simp [artifactRate]

/-- For a positive excess rate `r`, the Phred score is `−10 · log₁₀(r)`. The total real
function has `artQ 0 = 0` and `artQ (−r) = artQ r`: at any nonzero input it computes
`−10 · log₁₀(|r|)`. Only positive rates are interpreted as quality scores. -/
noncomputable def artQ (rate : ℝ) : ℝ := -10 * Real.logb 10 rate

/-- For all real rates `x, y > 0` with `x < y`, `artQ y < artQ x`: ArtQ is strictly
decreasing on the positive reals. -/
theorem artQ_strictAntiOn : StrictAntiOn artQ (Set.Ioi 0) := by
  intro x hx y _ hxy
  exact (mul_lt_mul_left_of_neg (by norm_num : (-10 : ℝ) < 0)).mpr
    (Real.logb_lt_logb (by norm_num) hx hxy)

/-- For every natural number `d`, `artQ ((10 ^ d)⁻¹) = 10 · d` as a real score. -/
theorem artQ_inv_pow_ten (d : ℕ) : artQ ((10 : ℝ) ^ d)⁻¹ = 10 * d := by
  rw [artQ, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

/-- For every real rate `r > 0`, `30 < artQ r` if and only if `r < 1/1000`. The inequality
is strict: equality at the rate cutoff does not suffice. -/
theorem thirty_lt_artQ_iff {r : ℝ} (hr : 0 < r) : 30 < artQ r ↔ r < 1 / 1000 := by
  have h30 : artQ (1 / 1000) = 30 := by
    convert artQ_inv_pow_ten 3 using 1 <;> norm_num
  rw [← h30, artQ, artQ, mul_lt_mul_left_of_neg (by norm_num : (-10 : ℝ) < 0)]
  exact Real.logb_lt_logb_iff (by norm_num) hr (by norm_num)

/-- For natural counts `c` (consistent), `m` (mirror), and `n` (total eligible base calls),
return `some (−10 · log₁₀((c − m) / n))` if `m < c` and `c + m ≤ n`; otherwise return `none`.
The quotient is real, and no pseudocount is added. -/
noncomputable def sampleArtQ (consistent mirror total : ℕ) : Option ℝ :=
  if mirror < consistent ∧ consistent + mirror ≤ total then
    some (artQ (artifactRate consistent mirror total)) else none

/-- For natural counts `c`, `m`, `n` with `m < c` and `c + m ≤ n`, there exists a real `q`
with `sampleArtQ c m n = some q` and `30 < q` if and only if `1000 · (c − m) < n`. -/
theorem sampleArtQ_gt_thirty_iff {c m n : ℕ} (hmc : m < c) (hn : c + m ≤ n) :
    (∃ q, sampleArtQ c m n = some q ∧ 30 < q) ↔ 1000 * (c - m) < n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcm : (m : ℝ) < c := by exact_mod_cast hmc
  have hr : 0 < artifactRate c m n := div_pos (sub_pos.mpr hcm) hn'
  simp only [sampleArtQ, hmc, hn, and_self, ite_true, Option.some.injEq, exists_eq_left']
  rw [thirty_lt_artQ_iff hr, artifactRate, div_lt_div_iff₀ hn' (by norm_num)]
  rw [← Nat.cast_sub hmc.le, one_mul, mul_comm]
  exact_mod_cast Iff.rfl

/-- For each natural support `a`, the count of artifact-oriented reads under the independent,
fair-orientation null has law `Binomial(a, 1/2)` on the naturals, including point mass at zero
when `a = 0`. -/
noncomputable def nullCountLaw (a : ℕ) : Measure ℕ :=
  binomial a ⟨1 / 2, by norm_num, by norm_num⟩

/-- Let `μ` be a measure on a measurable space `Ω`, and let `Eᵢ`, indexed by `i : Fin a`,
be measurable events, mutually independent under `μ`, each of real measure `1/2`. Then
`ω ↦ #{i | ω ∈ Eᵢ}` has law `nullCountLaw a = Binomial(a, 1/2)` under `μ`. -/
theorem hasLaw_nullCount {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a : ℕ}
    {E : Fin a → Set Ω} (hmeas : ∀ i, MeasurableSet (E i)) (hind : iIndepSet E μ)
    (hfair : ∀ i, μ.real (E i) = 1 / 2) :
    HasLaw (fun ω => {i | ω ∈ E i}.ncard) (nullCountLaw a) μ :=
  hind.hasLaw_ncard_binomial hmeas hfair

/-- For all natural numbers `a` and `k`, `nullCountLaw a` assigns `{k}` real mass
`choose(a, k) / 2^a`, which is zero for `k > a`. -/
theorem nullCountLaw_mass (a k : ℕ) : (nullCountLaw a).real {k} = a.choose k / (2 : ℝ) ^ a := by
  rw [nullCountLaw, binomial_real_singleton]
  change (a.choose k : ℝ) * (1 / 2) ^ k * (1 - 1 / 2) ^ (a - k) = _
  by_cases hk : k ≤ a
  · rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    simp [div_eq_mul_inv]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]

/-- For natural numbers `k ≤ a`, the real masses of `{k}` and `{a − k}` under
`nullCountLaw a` are equal. -/
theorem nullCountLaw_symm {a k : ℕ} (hk : k ≤ a) :
    (nullCountLaw a).real {k} = (nullCountLaw a).real {a - k} := by
  rw [nullCountLaw_mass, nullCountLaw_mass, Nat.choose_symm hk]

section Moments

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {a : ℕ} {X : Ω → ℕ}

private theorem hasLaw_cast_count (hX : HasLaw X (nullCountLaw a) μ) :
    HasLaw (fun ω => (X ω : ℝ)) Bin(ℝ, a, ⟨1 / 2, by norm_num, by norm_num⟩) μ :=
  (hasLaw_map (X := (Nat.cast : ℕ → ℝ)) (by fun_prop)).comp hX

/-- If `X : Ω → ℕ` has law `Binomial(a, 1/2)` under a measure `μ` on a measurable space,
then the integral of the real-valued count `X` against `μ` is `a / 2`, including when `a = 0`. -/
theorem nullCount_mean (hX : HasLaw X (nullCountLaw a) μ) :
    (∫ ω, (X ω : ℝ) ∂μ) = a / 2 := by
  rw [integral_of_hasLaw_binomial (hasLaw_cast_count hX)]
  change 1 / 2 * (a : ℝ) = a / 2
  ring

/-- If `X : Ω → ℕ` has law `Binomial(a, 1/2)` under a measure `μ` on a measurable space,
then the variance under `μ` of the real-valued count `X` is `a / 4`, including when `a = 0`. -/
theorem nullCount_variance (hX : HasLaw X (nullCountLaw a) μ) :
    Var[fun ω => (X ω : ℝ); μ] = a / 4 := by
  rw [variance_of_hasLaw_binomial (hasLaw_cast_count hX)]
  change (a : ℝ) * (1 / 2) * (1 - 1 / 2) = a / 4
  ring

/-- If `0 < a` and `X : Ω → ℕ` has law `Binomial(a, 1/2)` under a measure `μ` on a
measurable space, then `foxoG a (X ω) = some (X ω / a)` for `μ`-almost every `ω`, with real
division. -/
theorem foxoG_ae_eq_some (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    ∀ᵐ ω ∂μ, foxoG a (X ω) = some ((X ω : ℝ) / a) := by
  filter_upwards [ae_le_of_hasLaw_binomial hX] with ω hk using foxoG_eq_some ha hk

private theorem foxoG_getD_ae (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    (fun ω => (foxoG a (X ω)).getD 0) =ᵐ[μ] fun ω => (X ω : ℝ) / a := by
  filter_upwards [foxoG_ae_eq_some ha hX] with ω hf using by simp [hf]

/-- If `0 < a` and `X : Ω → ℕ` has law `Binomial(a, 1/2)` under a measure `μ` on a
measurable space, then the integral of `ω ↦ (foxoG a (X ω)).getD 0` against `μ` is `1/2`. -/
theorem foxoG_mean (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    (∫ ω, (foxoG a (X ω)).getD 0 ∂μ) = 1 / 2 := by
  rw [integral_congr_ae (foxoG_getD_ae ha hX), integral_div, nullCount_mean hX]
  field_simp [Nat.cast_ne_zero.mpr ha.ne']

/-- If `0 < a` and `X : Ω → ℕ` has law `Binomial(a, 1/2)` under a measure `μ` on a
measurable space, then the variance under `μ` of `ω ↦ (foxoG a (X ω)).getD 0` is `1 / (4a)`. -/
theorem foxoG_variance (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    Var[fun ω => (foxoG a (X ω)).getD 0; μ] = 1 / (4 * a) := by
  rw [variance_congr (foxoG_getD_ae ha hX)]
  simp only [div_eq_mul_inv, variance_mul_const, nullCount_variance hX]
  field_simp [Nat.cast_ne_zero.mpr ha.ne']

/-- If `0 < a` and `X : Ω → ℕ` has law `Binomial(a, 1/2)` under a measure `μ` on a
measurable space, then the square root of the variance under `μ` of `ω ↦ (foxoG a (X ω)).getD 0`
is exactly `1 / (2√a)`. -/
theorem foxoG_stddev (ha : 0 < a) (hX : HasLaw X (nullCountLaw a) μ) :
    √(Var[fun ω => (foxoG a (X ω)).getD 0; μ]) = 1 / (2 * √(a : ℝ)) := by
  rw [foxoG_variance ha hX, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
    Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

end Moments

end Domains.Biology.Omics.ReadOrientationBias
