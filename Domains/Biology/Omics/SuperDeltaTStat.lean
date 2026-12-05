/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Median
public import MathlibExt.Probability.Statistics.PairedScores
import Mathlib.Probability.StrongLaw

/-!
# Super-delta pairwise and oracle statistics

Yuhang Liu, Jinfeng Zhang and Xing Qiu, “Super-delta: a new differential gene expression
analysis procedure with robust data normalization”, *BMC Bioinformatics* **18**, 582 (2017),
<https://doi.org/10.1186/s12859-017-1992-2>. In equations (3), (7)–(12) a sample effect is
shared by every gene. Subtracting another gene removes that effect without estimating it.
Both tests use the pooled variance, not Welch's denominator. A valid test requires nonempty
groups, positive residual degrees of freedom (`m + n > 2`), and positive pooled variance.
The formulas are total outside this domain: a zero standard error gives zero, and an empty
group can even give a nonzero value. Neither supplies a usable test or p-value.

The shared-variance model yields a scale factor converging in probability to `1 / √2`.
Additional file 1, equation (11), has leading denominator `√(s + v)` (target pooled
variance `s`, reference variance `v`); in oracle units the factor is `√(s / (s + v))`.
For a target with unequal group means and an independent null reference,
`nullReference_relative_centers` derives the almost-sure pair/oracle limit from the Gaussian
samples, for almost every fixed target. The reference-law medians have the same limit; the
reference-law means do under an integrable envelope. This is not the additive `O(1/N)` assertion
of main-text equations (13)–(14) (Theorem 1; Additional file 1, Theorem 1.11, equation (23)).
Replacing the random coefficient by its limit in a product with a growing oracle requires more
than consistency. The finite-sample bound `mean_div_sqrt_gap` is not an asymptotic counterexample
in the Gaussian model.
-/

@[expose] public section

namespace Domains.Biology.Omics.SuperDeltaTStat

open ProbabilityTheory ProbabilityTheory.PairedScores MathlibExt.Probability.FiniteProbability

variable {G : Type*} {m n : ℕ}

/-- For any real observations `X` and real offsets `b`, set `shift X b i j = Xᵢⱼ + bⱼ`.
The same offset is added to every gene `i` at replicate `j`. -/
def shift (X : G → Fin n → ℝ) (b : Fin n → ℝ) (i : G) (j : Fin n) : ℝ := X i j + b j

/-- For any real expression array `Y`, genes `i,k` and replicate `j`, the within-sample
difference is `δᵢₖⱼ = Yᵢⱼ − Yₖⱼ` (main text, equation (7)); a self-difference is zero. -/
def delta (Y : G → Fin n → ℝ) (i k : G) (j : Fin n) : ℝ := Y i j - Y k j

/-- For any array `X`, replicate shifts `b`, and genes `i,k`, the difference vectors obey
`δᵢₖ(X+b) = δᵢₖ(X)`: at each `j`, `(Xᵢⱼ+bⱼ)−(Xₖⱼ+bⱼ) = Xᵢⱼ−Xₖⱼ`. -/
@[simp] theorem delta_shift (X : G → Fin n → ℝ) (b : Fin n → ℝ) (i k : G) :
    delta (shift X b) i k = delta X i k := by
  funext j
  exact add_sub_add_right_eq_sub _ _ _

/-- For arbitrary gene means `μ`, noises `ε` and shifts `b`, if `Yᵢⱼ = μᵢ+εᵢⱼ+bⱼ`, then
`δᵢₖⱼ(Y) = (μᵢ−μₖ) + (εᵢⱼ−εₖⱼ)` for every `i,k,j`. No distributional hypotheses are needed. -/
theorem delta_model (μ : G → ℝ) (ε : G → Fin n → ℝ) (b : Fin n → ℝ) (i k : G) (j : Fin n) :
    delta (shift (fun g r => μ g + ε g r) b) i k j = (μ i - μ k) + (ε i j - ε k j) := by
  rw [delta_shift]
  unfold delta
  ring

/-- For genes `i,k`, let `uⱼ=Aᵢⱼ−Aₖⱼ` and `wⱼ=Bᵢⱼ−Bₖⱼ` in groups of sizes `m,n`.
Main-text equations (8)–(9) give `pairT = (ū−w̄)/√(V(1/m+1/n))`, with
`V = (Σⱼ(uⱼ−ū)² + Σⱼ(wⱼ−w̄)²)/(m+n−2)`. The formula accepts all arrays and gives zero at zero
standard error. Its test interpretation requires `m,n>0`, `m+n>2` and `V>0`; an empty group
can produce a nonzero number, not a test statistic. -/
noncomputable def pairT (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i k : G) : ℝ :=
  twoSampleTStatistic 0 (delta A i k) (delta B i k)

/-- Given real sample effects `a,b` and gene `i`, put `uⱼ=Aᵢⱼ−aⱼ`, `wⱼ=Bᵢⱼ−bⱼ`.
Main-text equations (11)–(12) give `oracleT = (ū−w̄)/√(V(1/m+1/n))`, where
`V = (Σⱼ(uⱼ−ū)² + Σⱼ(wⱼ−w̄)²)/(m+n−2)`. Zero standard error gives zero. For an oracle test
the effects must be the true shifts, `m,n>0`, `m+n>2` and `V>0`; an empty group can give a
nonzero totalized value. -/
noncomputable def oracleT (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i : G) : ℝ :=
  twoSampleTStatistic 0 (fun j => A i j - a j) (fun j => B i j - b j)

/-- For arbitrary real arrays `A,B`, offsets `a,b`, and target `i`, correcting the shifted
arrays by those same offsets gives `oracleT(A+a,B+b,a,b,i) = T(Aᵢ,Bᵢ)`, where `T` is the
zero-contrast pooled test. This identity also holds when the standard error is zero. -/
@[simp] theorem oracleT_shift (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i : G) :
    oracleT (shift A a) (shift B b) a b i = twoSampleTStatistic 0 (A i) (B i) := by
  simp [oracleT, shift]

/-- For arbitrary real arrays `A,B`, sample offsets `a,b`, and genes `i,k`,
`pairT(A+a,B+b,i,k) = pairT(A,B,i,k)`, without restrictions on the group sizes or variances. -/
@[simp] theorem pairT_shift (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i k : G) :
    pairT (shift A a) (shift B b) i k = pairT A B i k := by simp [pairT]

private lemma mean_delta (X : G → Fin n → ℝ) (i k : G) :
    sampleMean (delta X i k) = sampleMean (X i) - sampleMean (X k) := by
  simp [sampleMean_eq_sum_div, delta, Finset.sum_sub_distrib, sub_div]

/-- For any two real expression arrays and genes `i,k`, the group contrast of deltas is
`mean(Aᵢ−Aₖ) − mean(Bᵢ−Bₖ) = (mean Aᵢ−mean Bᵢ) − (mean Aₖ−mean Bₖ)`. This includes empty
groups under the zero-mean convention. -/
theorem delta_contrast (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i k : G) :
    sampleMean (delta A i k) - sampleMean (delta B i k) =
      (sampleMean (A i) - sampleMean (B i)) - (sampleMean (A k) - sampleMean (B k)) := by
  rw [mean_delta, mean_delta]
  ring

/-- For every pair of genes and all real expression arrays, `pairT(A,B,k,i) = −pairT(A,B,i,k)`.
Both sides are zero if the shared standard error vanishes. -/
theorem pairT_swap (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i k : G) :
    pairT A B k i = -pairT A B i k := by
  have hc : pooledCov (A k) (A i) (B k) (B i) = pooledCov (A i) (A k) (B i) (B k) := by
    simp only [pooledCov, sxy, mul_comm]
  change twoSampleTStatistic 0 (A k - A i) (B k - B i) =
    -twoSampleTStatistic 0 (A i - A k) (B i - B k)
  rw [twoSampleTStatistic_sub, twoSampleTStatistic_sub, hc,
    add_comm (pooledVariance (A k) (B k)) (pooledVariance (A i) (B i)), ← neg_div]
  congr 1
  ring

/-- For any real expression arrays and target `i`, `pairT(A,B,i,i) = 0`, including for empty
groups: all within-sample differences vanish. -/
@[simp] theorem pairT_self (A : G → Fin m → ℝ) (B : G → Fin n → ℝ) (i : G) :
    pairT A B i i = 0 := by simp [pairT, delta, twoSampleTStatistic]

/-- For a finite gene type, real mean profiles `μA,μB` and any target `i`,
`(μAᵢ−mean μA) − (μBᵢ−mean μB) = (μAᵢ−μBᵢ) − mean(μA−μB)`. Thus subtracting each sample's
gene average in main-text equation (5) subtracts, rather than adds, the bias term of (6). -/
theorem centered_contrast [Fintype G] (μA μB : G → ℝ) (i : G) :
    (μA i - sampleMean μA) - (μB i - sampleMean μB) =
      (μA i - μB i) - sampleMean (fun k => μA k - μB k) := by
  simp only [sampleMean_eq_sum_div, Finset.sum_sub_distrib, sub_div]
  ring

open MeasureTheory in
/-- For independent noises `e ∼ N(0,u)` and `f ∼ N(0,v)` on the same measure space,
`(μ+e+b)−(ν+f+b) ∼ N(μ−ν,u+v)` for any real `μ,ν`, nonnegative variances `u,v`, and any
random shift `b`, not necessarily measurable (Additional file 1, equation (4)). -/
theorem hasLaw_delta_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e f : Ω → ℝ} {u v : NNReal} (he : HasLaw e (gaussianReal 0 u) P)
    (hf : HasLaw f (gaussianReal 0 v) P) (hef : IndepFun e f P) (μ ν : ℝ) (b : Ω → ℝ) :
    HasLaw (fun ω => (μ + e ω + b ω) - (ν + f ω + b ω)) (gaussianReal (μ - ν) (u + v)) P := by
  have h : HasLaw (e + -f) (gaussianReal 0 (u + v)) P :=
    ⟨he.aemeasurable.add hf.aemeasurable.neg, by
      simpa using gaussianReal_add_gaussianReal_of_indepFun hef.neg_right he (gaussianReal_neg hf)⟩
  have h' := gaussianReal_const_add h (μ - ν)
  simp only [zero_add] at h'
  exact h'.congr (ae_of_all _ fun ω => by simp only [Pi.add_apply, Pi.neg_apply]; ring)

open MeasureTheory in
/-- If `e,f` are independent under `P`, each with Gaussian law `N(0,v)`, then
`Var_P((μ+e+b)−(ν+f+b)) = 2v` for all real `μ,ν`, every `v ≥ 0`, and any shared shift `b`,
without a measurability or independence assumption on `b`. -/
theorem variance_delta_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e f : Ω → ℝ} {v : NNReal}
    (he : HasLaw e (gaussianReal 0 v) P) (hf : HasLaw f (gaussianReal 0 v) P)
    (hef : IndepFun e f P) (μ ν : ℝ) (b : Ω → ℝ) :
    variance (fun ω => (μ + e ω + b ω) - (ν + f ω + b ω)) P = 2 * (v : ℝ) := by
  rw [(hasLaw_delta_model he hf hef μ ν b).variance_eq, variance_id_gaussianReal]
  push_cast
  ring

/-- For two real arrays, a target `i` and a list of genes with decidable equality, return
`[pairT(A,B,i,k) | k in panel]` after keeping the first occurrence of each gene and deleting
`i`. Distinct genes with equal scores still contribute separate entries. -/
noncomputable def referenceScores [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (i : G) (panel : List G) : List ℝ :=
  (panel.reverse.dedup.reverse.filter (· != i)).map (pairT A B i)

/-- For a gene type with decidable equality, any arrays `A,B`, target `i`, and `k ∈ panel`,
`referenceScores(A,B,i,panel ++ [k]) = referenceScores(A,B,i,panel)`, as ordered lists. -/
theorem referenceScores_append_repeat [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (i : G) {panel : List G} {k : G} (hk : k ∈ panel) :
    referenceScores A B i (panel ++ [k]) = referenceScores A B i panel := by
  simp [referenceScores, List.reverse_append, List.dedup_cons_of_mem (List.mem_reverse.mpr hk)]

/-- For any gene type with decidable equality, target `i`, panel and two real expression
arrays with arbitrary sample offsets `a,b`, `referenceScores(A+a,B+b,i,panel)` equals
`referenceScores(A,B,i,panel)` entry by entry, with the same order. -/
@[simp] theorem referenceScores_shift [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i : G) (panel : List G) :
    referenceScores (shift A a) (shift B b) i panel = referenceScores A B i panel := by
  simp [referenceScores, pairT_shift]

/-- For genes with decidable equality, arbitrary arrays `A,B`, target `i`, panel, and
natural numbers `drop,r`, suppose the zero-based rank `r` of the retained reference scores is
`some z`. Then some `k ∈ panel` has `k ≠ i` and `pairT(A,B,i,k) = z`. This applies to each
central rank separately, not necessarily to their midpoint. -/
theorem exists_pairing_gene [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (i : G) (panel : List G) (drop r : ℕ) {z : ℝ}
    (h : (retainedScores drop (referenceScores A B i panel))[r]? = some z) :
    ∃ k ∈ panel, k ≠ i ∧ pairT A B i k = z := by
  obtain ⟨hr, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have hz := List.getElem_mem hr
  unfold retainedScores at hz
  have hm := (List.mem_insertionSort _).mp (List.mem_of_mem_take ((List.mem_insertionSort _).mp hz))
  obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
  have hk' := List.mem_filter.mp hk
  exact ⟨k, by simpa using hk'.1, by simpa using hk'.2, he⟩

/-- For any reference scores and natural trim count `d`, the super-delta statistic of
main-text equation (10) is `√2` times the midpoint median after trimming by magnitude.
It is `none` when no scores remain. -/
noncomputable def foldTrimMedian (drop : ℕ) (scores : List ℝ) : Option ℝ :=
  (trimmedMedian drop scores).map (Real.sqrt 2 * ·)

/-- For any reference scores, this mean variant returns `√2` times the arithmetic mean after
trimming `d` by magnitude, or `none` if none remain. With `d = 0` it gives the paper's
untrimmed mean comparison; equation (10) itself uses the median. -/
noncomputable def foldTrimMean (drop : ℕ) (scores : List ℝ) : Option ℝ :=
  (trimmedMean drop scores).map (Real.sqrt 2 * ·)

/-- For a gene type with decidable equality, any target `i`, panel, trim count `d`, arrays
`A,B`, and sample shifts `a,b`, applying `foldTrimMedian d` to the scores for `A+a,B+b`
gives the same option as applying it to the scores for `A,B`, including `none`. -/
theorem foldTrimMedian_shift [DecidableEq G] (A : G → Fin m → ℝ) (B : G → Fin n → ℝ)
    (a : Fin m → ℝ) (b : Fin n → ℝ) (i : G) (panel : List G) (drop : ℕ) :
    foldTrimMedian drop (referenceScores (shift A a) (shift B b) i panel) =
      foldTrimMedian drop (referenceScores A B i panel) := by rw [referenceScores_shift]

section Limits

open Filter MeasureTheory
open scoped Topology

private lemma inv_sqrt_gap {s r : ℝ} (hr : 0 < r) (hs : 1 / r ≤ s - 1) (hs₂ : s ≤ 2) :
    1 / (16 * r) ≤ 1 / Real.sqrt (1 + s) - 1 / Real.sqrt (2 * s) := by
  have hs₁ : 1 ≤ s := by linarith [one_div_pos.mpr hr]
  let u := Real.sqrt (1 + s)
  let w := Real.sqrt (2 * s)
  have up : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have wp : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have u₂ : u ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have w₂ : w ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have huv : (w - u) * (w + u) = s - 1 := by
    nlinarith only [Real.sq_sqrt (show 0 ≤ 1 + s by linarith),
      Real.sq_sqrt (show 0 ≤ 2 * s by linarith)]
  have hden : u * w * (w + u) ≤ 16 := by
    calc u * w * (w + u) ≤ 2 * 2 * (2 + 2 : ℝ) := by gcongr
      _ = 16 := by norm_num
  have hid : 1 / u - 1 / w = (s - 1) / (u * w * (w + u)) := by
    rw [← huv]
    field_simp
  change 1 / (16 * r) ≤ 1 / u - 1 / w
  rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [(div_le_iff₀ hr).mp hs]

/-- Let `Z,Q` be independent integrable real variables under a probability law, with `Q>0`
almost surely and `1/√Q` integrable. If `r>0`, `1/r ≤ s−1`, `s ≤ 2`, `E[Q] = 1+s` and
`r/4 ≤ E[Z]`, then `E[Z/√Q] − E[Z]/√(2s) ≥ 1/64`. This finite-sample bound does not assert
an asymptotic rate in the Gaussian model. -/
theorem mean_div_sqrt_gap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z Q : Ω → ℝ) (hZ : Integrable Z P) (hQ : Integrable Q P)
    (hpositive : ∀ᵐ ω ∂P, 0 < Q ω) (hrec : Integrable (fun ω => 1 / Real.sqrt (Q ω)) P)
    (hind : IndepFun Z Q P) {s r : ℝ} (hr : 0 < r) (hs : 1 / r ≤ s - 1) (hs₂ : s ≤ 2)
    (hmean : ∫ ω, Q ω ∂P = 1 + s) (hlarge : r / 4 ≤ ∫ ω, Z ω ∂P) :
    1 / 64 ≤ (∫ ω, Z ω / Real.sqrt (Q ω) ∂P) - (∫ ω, Z ω ∂P) / Real.sqrt (2 * s) := by
  have hz : 0 ≤ ∫ ω, Z ω ∂P := by linarith
  have hj := mean_div_sqrt_ge Z Q hZ hQ hpositive hrec hind hz
  rw [hmean] at hj
  calc
    1 / 64 = (r / 4) * (1 / (16 * r)) := by field_simp; ring
    _ ≤ _ := mul_le_mul hlarge (inv_sqrt_gap hr hs hs₂) (by positivity) hz
    _ ≤ _ := by rw [mul_sub, mul_one_div, mul_one_div]; exact sub_le_sub_right hj _

private lemma centered_moment_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) (h₂ : MemLp (X 0) 2 P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hd : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleVar (fun i : Fin n => X i ω)) atTop
      (𝓝 (variance (X 0) P)) := by
  have h₁ := strong_law_ae_real X (h₂.integrable (by norm_num)) hi hd
  have hs : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
  have h₂' := strong_law_ae_real (fun i ω => X i ω ^ 2) h₂.integrable_sq
    (fun i j hij => (hi hij).comp hs hs) (fun i => (hd i).comp hs)
  filter_upwards [h₁, h₂'] with ω h₁ω h₂ω
  rw [variance_eq_sub h₂]
  apply (h₂ω.sub (h₁ω.pow 2)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [sampleVar, sum_sq_sub_sampleMean (fun i : Fin n => X i ω)]
  simp only [sampleMean_eq_sum_div, Fintype.card_fin]
  rw [← Fin.sum_univ_eq_sum_range (fun i => X i ω ^ 2),
    ← Fin.sum_univ_eq_sum_range (fun i => X i ω)]
  field_simp

/-- The oracle's pooled empirical variance converges almost surely to the common variance.
Both group sizes may grow at different rates. Pairwise independence and identical distribution
are needed only within each group; the groups can have different means. -/
private theorem pooledVariance_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℝ) (hX : MemLp (X 0) 2 P) (hY : MemLp (Y 0) 2 P)
    (hiX : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hiY : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    (hdX : ∀ i, IdentDistrib (X i) (X 0) P P) (hdY : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    {v : ℝ} (hvX : variance (X 0) P = v) (hvY : variance (Y 0) P = v)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun t => pooledVariance (fun i : Fin (a t) => X i ω)
      (fun j : Fin (b t) => Y j ω)) atTop (𝓝 v) := by
  filter_upwards [centered_moment_ae X hX hiX hdX, centered_moment_ae Y hY hiY hdY] with ω hx hy
  rw [hvX] at hx
  rw [hvY] at hy
  let u t := sampleVar (fun i : Fin (a t) => X i ω)
  let w t := sampleVar (fun j : Fin (b t) => Y j ω)
  have hu : Tendsto u atTop (𝓝 v) := hx.comp ha
  have hw : Tendsto w atTop (𝓝 v) := hy.comp hb
  have hsum : Tendsto (fun t => a t + b t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_add_right (a t) (b t)) ha
  let c t := ((a t : ℝ) + b t) / ((a t : ℝ) + b t - 2)
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa [c, Nat.cast_add, sub_eq_add_neg, Function.comp_def] using
      (tendsto_natCast_div_add_atTop (-2 : ℝ)).comp hsum
  have hlo : Tendsto (fun t => min (u t) (w t) * c t) atTop (𝓝 v) := by
    simpa using (hu.min hw).mul hc
  have hhi : Tendsto (fun t => max (u t) (w t) * c t) atTop (𝓝 v) := by
    simpa using (hu.max hw).mul hc
  have hbds : ∀ᶠ t in atTop, min (u t) (w t) * c t ≤
      pooledVariance (fun i : Fin (a t) => X i ω) (fun j : Fin (b t) => Y j ω) ∧
      pooledVariance (fun i : Fin (a t) => X i ω) (fun j : Fin (b t) => Y j ω) ≤
        max (u t) (w t) * c t := by
    filter_upwards [ha.eventually_ge_atTop 2, hb.eventually_ge_atTop 2] with t hat hbt
    have hA : (2 : ℝ) ≤ a t := by exact_mod_cast hat
    have hB : (2 : ℝ) ≤ b t := by exact_mod_cast hbt
    have hA' : (a t : ℝ) ≠ 0 := by linarith
    have hB' : (b t : ℝ) ≠ 0 := by linarith
    have hden : 0 < (a t : ℝ) + b t - 2 := by linarith
    have hp : pooledVariance (fun i : Fin (a t) => X i ω) (fun j : Fin (b t) => Y j ω) =
        ((a t : ℝ) * u t + b t * w t) / ((a t : ℝ) + b t - 2) := by
      simp only [pooledVariance_eq_sampleMean, u, w, sampleVar, Fintype.card_fin]
      field_simp
    rw [hp]
    simp only [c, ← mul_div_assoc, div_le_div_iff_of_pos_right hden, mul_add]
    rw [mul_comm (min (u t) (w t)) (a t : ℝ), mul_comm (min (u t) (w t)) (b t : ℝ),
      mul_comm (max (u t) (w t)) (a t : ℝ), mul_comm (max (u t) (w t)) (b t : ℝ)]
    constructor <;> gcongr
    · exact min_le_left ..
    · exact min_le_right ..
    · exact le_max_left ..
    · exact le_max_right ..
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi (hbds.mono fun _ h => h.1)
    (hbds.mono fun _ h => h.2)

private lemma mean_reference_sample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : ℕ} (hs : s ≠ 0) {Z : Fin s → Ω → ℝ} {μ : ℝ}
    (hint : ∀ j, Integrable (Z j) P) (hmean : ∀ j, (∫ ω, Z j ω ∂P) = μ) :
    Integrable (fun ω => sampleMean (fun j => Z j ω)) P ∧
      (∫ ω, sampleMean (fun j => Z j ω) ∂P) = μ := by
  simp only [sampleMean_eq_sum_div, Fintype.card_fin]
  refine ⟨(integrable_finsetSum _ (fun j _ => hint j)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun j _ => hint j)]
  simp only [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- For fixed arrays `x, y` of positive lengths `m, n` and a probability law `P`, suppose
all reference observations `Rⱼ, Sⱼ` are integrable with the same mean `μ`. Then
`E[mean(x − R) − mean(y − S)] = mean(x) − mean(y)` (Additional file 1, Proposition 1.3, null
reference). Neither Gaussianity nor independence is required. -/
theorem nullReference_mean_numerator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≠ 0) (hn : n ≠ 0) (x : Fin m → ℝ) (y : Fin n → ℝ)
    {R : Fin m → Ω → ℝ} {S : Fin n → Ω → ℝ} {μ : ℝ}
    (hR : ∀ j, Integrable (R j) P) (hS : ∀ j, Integrable (S j) P)
    (hmR : ∀ j, (∫ ω, R j ω ∂P) = μ) (hmS : ∀ j, (∫ ω, S j ω ∂P) = μ) :
    (∫ ω, sampleMean (fun j => x j - R j ω) - sampleMean (fun j => y j - S j ω) ∂P) =
      sampleMean x - sampleMean y := by
  obtain ⟨h₁, h₂⟩ := mean_reference_sample hm hR hmR
  obtain ⟨h₃, h₄⟩ := mean_reference_sample hn hS hmS
  have sub (s : ℕ) (f g : Fin s → ℝ) : sampleMean (fun j => f j - g j) =
      sampleMean f - sampleMean g := by
    simp [sampleMean_eq_sum_div, Finset.sum_sub_distrib, sub_div]
  simp only [sub]
  have hx : Integrable (fun ω => sampleMean x - sampleMean (fun j => R j ω)) P :=
    (integrable_const (sampleMean x)).sub h₁
  have hy : Integrable (fun ω => sampleMean y - sampleMean (fun j => S j ω)) P :=
    (integrable_const (sampleMean y)).sub h₃
  rw [integral_sub hx hy, integral_sub (integrable_const (sampleMean x)) h₁,
    integral_sub (integrable_const (sampleMean y)) h₃, h₂, h₄]
  simp

private lemma gaussian_pooled_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℝ) {μ ν : ℝ} {v : NNReal}
    (hX : ∀ j, HasLaw (X j) (gaussianReal μ v) P) (hY : ∀ j, HasLaw (Y j) (gaussianReal ν v) P)
    (hiX : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hiY : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun t => pooledVariance (fun i : Fin (a t) => X i ω)
      (fun j : Fin (b t) => Y j ω)) atTop (𝓝 (v : ℝ)) :=
  pooledVariance_ae_tendsto X Y ((hX 0).memLp (memLp_id_gaussianReal' 2 (by simp)))
    ((hY 0).memLp (memLp_id_gaussianReal' 2 (by simp))) hiX hiY
    (fun i => (hX i).identDistrib (hX 0)) (fun i => (hY i).identDistrib (hY 0))
    ((hX 0).variance_eq.trans variance_id_gaussianReal)
    ((hY 0).variance_eq.trans variance_id_gaussianReal) ha hb

/-- For real `s>0` and arbitrary real `v,d,h`,
`d/(√(s+v) h) = √(s/(s+v)) · d/(√s h)`. In the null-reference leading term of Additional file 1,
equation (11), `s` is the target pooled variance and `v` the reference variance. All square
roots and divisions use their total real definitions. -/
theorem nullReference_oracle_factor {s : ℝ} (hs : 0 < s) (v d h : ℝ) :
    d / (Real.sqrt (s + v) * h) = Real.sqrt (s / (s + v)) * (d / (Real.sqrt s * h)) := by
  rw [Real.sqrt_div hs.le]
  have hn := (Real.sqrt_pos.mpr hs).ne'
  simp only [div_eq_mul_inv, mul_inv]
  linear_combination -(d * (Real.sqrt (s + v))⁻¹ * h⁻¹) * (mul_inv_cancel₀ hn)

/-- On a probability space let the two groups of one target gene have respective laws
`Xⱼ ∼ N(μA,v)`, `Yⱼ ∼ N(μB,v)`, with common `v>0` and pairwise independence within each
group. For natural group sizes `a(t), b(t) → ∞`, let `sₜ` be the pooled variance of the two
prefixes. Then `√(sₜ/(sₜ+v)) → 1/√2` in probability. The means need not agree and the groups
need not be independent of one another. -/
theorem oracleFactor_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X Y : ℕ → Ω → ℝ) {μA μB : ℝ} {v : NNReal} (hv : v ≠ 0)
    (hX : ∀ i, HasLaw (X i) (gaussianReal μA v) P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal μB v) P)
    (hiX : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hiY : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    TendstoInMeasure P (fun t ω =>
      let s := pooledVariance (fun i : Fin (a t) => X i ω) (fun j : Fin (b t) => Y j ω)
      Real.sqrt (s / (s + v))) atTop (fun _ => 1 / Real.sqrt 2) := by
  have h := gaussian_pooled_ae X Y hX hY hiX hiY ha hb
  have hpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  apply tendstoInMeasure_of_tendsto_ae
  · intro t
    have mx (i : Fin (a t)) := (hX i).aemeasurable
    have my (j : Fin (b t)) := (hY j).aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    unfold pooledVariance
    fun_prop
  · filter_upwards [h] with ω hω
    have hlim := (hω.div (hω.add_const (v : ℝ)) (by positivity)).sqrt
    have heq : (v : ℝ) / (v + v : ℝ) = 1 / 2 := by field_simp; ring
    simpa only [Pi.div_apply, heq, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      using hlim

private lemma median_tendsto_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} (hm : ∀ t, AEMeasurable (F t) P) {c : ℝ}
    (hlim : TendstoInMeasure P F atTop (fun _ => c)) {med : ℕ → ℝ}
    (hmed : ∀ t, IsMedian (P.map (F t)) (med t)) : Tendsto med atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht := (tendstoInMeasure_iff_measureReal_dist.mp hlim ε hε).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [ht] with t ht
  let E := {ω | ε ≤ dist (F t ω) c}
  change P.real E < 1 / 2 at ht
  have hlo := (hmed t).1
  have hhi := (hmed t).2
  change 1 / 2 ≤ (P.map (F t)).real {x | x ≤ med t} at hlo
  change 1 / 2 ≤ (P.map (F t)).real {x | med t ≤ x} at hhi
  rw [← (hasLaw_map (hm t)).measureReal_eq (p := (· ≤ med t)) measurableSet_Iic] at hlo
  rw [← (hasLaw_map (hm t)).measureReal_eq (p := (med t ≤ ·)) measurableSet_Ici] at hhi
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra! h
    have hsub : {ω | F t ω ≤ med t} ⊆ E := fun ω hω => by
      change ε ≤ dist (F t ω) c
      rw [Real.dist_eq]
      change F t ω ≤ med t at hω
      linarith [neg_le_abs (F t ω - c)]
    exact ht.not_ge (hlo.trans (measureReal_mono hsub))
  · by_contra! h
    have hsub : {ω | med t ≤ F t ω} ⊆ E := fun ω hω => by
      change ε ≤ dist (F t ω) c
      rw [Real.dist_eq]
      change med t ≤ F t ω at hω
      linarith [le_abs_self (F t ω - c)]
    exact ht.not_ge (hhi.trans (measureReal_mono hsub))

/-- With target vectors `x, y` and reference vectors `r, s` of the same respective lengths,
return `T(x − r, y − s) / T(x, y)`, where `T` is the pooled two-sample statistic for zero
contrast. For any real data this is defined; if the oracle statistic `T(x,y)` is zero the
ratio is zero by convention, not evidence for a statistical approximation. -/
noncomputable def pairOracleRatio (x r : Fin m → ℝ) (y s : Fin n → ℝ) : ℝ :=
  twoSampleTStatistic 0 (x - r) (y - s) / twoSampleTStatistic 0 x y

private theorem relative_centers_of_limits {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (x : ∀ t, Fin (a t) → ℝ) (y : ∀ t, Fin (b t) → ℝ)
    (R : ∀ t, Ω → Fin (a t) → ℝ) (S : ∀ t, Ω → Fin (b t) → ℝ)
    (hR : ∀ t j, AEMeasurable (fun ω => R t ω j) P)
    (hS : ∀ t j, AEMeasurable (fun ω => S t ω j) P) {d v : ℝ} (hd : d ≠ 0) (hv : 0 < v)
    (hx : Tendsto (fun t => sampleMean (x t) - sampleMean (y t)) atTop (𝓝 d))
    (hs : Tendsto (fun t => pooledVariance (x t) (y t)) atTop (𝓝 v))
    (hk : ∀ᵐ ω ∂P, Tendsto (fun t => sampleMean (R t ω) - sampleMean (S t ω)) atTop (𝓝 0))
    (hpair : ∀ᵐ ω ∂P, Tendsto (fun t => pooledVariance (x t - R t ω) (y t - S t ω))
      atTop (𝓝 (2 * v))) :
    let ratio t ω := twoSampleTStatistic 0 (x t - R t ω) (y t - S t ω) /
      twoSampleTStatistic 0 (x t) (y t)
    (∀ᵐ ω ∂P, Tendsto (fun t => ratio t ω) atTop (𝓝 (1 / Real.sqrt 2))) ∧
    (∀ med : ℕ → ℝ, (∀ t, IsMedian (P.map (ratio t)) (med t)) →
      Tendsto med atTop (𝓝 (1 / Real.sqrt 2))) ∧
    (∀ bound : Ω → ℝ, Integrable bound P → (∀ t, ∀ᵐ ω ∂P, ‖ratio t ω‖ ≤ bound ω) →
      Tendsto (fun t => ∫ ω, ratio t ω ∂P) atTop (𝓝 (1 / Real.sqrt 2))) := by
  intro ratio
  have hm t : AEMeasurable (ratio t) P := by
    dsimp [ratio, twoSampleTStatistic, pooledVariance]
    fun_prop
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun t => ratio t ω) atTop (𝓝 (1 / Real.sqrt 2)) := by
    filter_upwards [hk, hpair] with ω hkω hpω
    have h := ((hx.sub hkω).div hx hd).mul (hs.sqrt.div hpω.sqrt (by positivity))
    have he : (d - 0) / d * (Real.sqrt v / Real.sqrt (2 * v)) = 1 / Real.sqrt 2 := by
      rw [sub_zero, div_self hd, one_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [he] at h
    apply h.congr'
    filter_upwards [ha.eventually_ge_atTop 1, hb.eventually_ge_atTop 1] with t hat hbt
    have h1 : (0 : ℝ) < a t := Nat.cast_pos.mpr hat
    have h2 : (0 : ℝ) < b t := Nat.cast_pos.mpr hbt
    have h3 : (0 : ℝ) < 1 / (a t : ℝ) + 1 / (b t : ℝ) := by positivity
    dsimp only [ratio, Pi.mul_apply, Pi.div_apply, Pi.sub_apply, twoSampleTStatistic]
    simp only [Real.sqrt_mul' _ h3.le, sampleMean_eq_sum_div, Fintype.card_fin,
      Finset.sum_sub_distrib, sub_div (∑ j, x t j) (∑ j, R t ω j),
      sub_div (∑ j, y t j) (∑ j, S t ω j), sub_zero]
    generalize (∑ i, x t i) / (a t : ℝ) = A
    generalize (∑ i, y t i) / (b t : ℝ) = B
    generalize (∑ i, R t ω i) / (a t : ℝ) = C
    generalize (∑ i, S t ω i) / (b t : ℝ) = D
    rw [show A - C - (B - D) = (A - B) - (C - D) by ring]
    rw [div_div_div_comm, mul_div_mul_right _ _ (Real.sqrt_pos.mpr h3).ne', div_div_eq_mul_div]
    ring
  refine ⟨hlim, ?_, ?_⟩
  · exact fun med hmed => median_tendsto_const hm
      (tendstoInMeasure_of_tendsto_ae (fun t => (hm t).aestronglyMeasurable) hlim) hmed
  · intro bound hint hbound
    simpa using tendsto_integral_of_dominated_convergence bound
      (fun t => (hm t).aestronglyMeasurable) hint hbound hlim

private lemma gaussian_mean_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ) {μ : ℝ} {v : NNReal}
    (hX : ∀ j, HasLaw (X j) (gaussianReal μ v) P)
    (hi : Pairwise fun i j => IndepFun (X i) (X j) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => sampleMean (fun i : Fin n => X i ω)) atTop (𝓝 μ) := by
  have h := strong_law_ae_real X
    (((hX 0).memLp (memLp_id_gaussianReal' 2 (by simp))).integrable (by norm_num)) hi
    (fun i => (hX i).identDistrib (hX 0))
  filter_upwards [h] with ω hω
  simpa only [sampleMean_eq_sum_div, Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun i => X i ω),
    (hX 0).integral_eq, integral_id_gaussianReal] using hω

private lemma product_difference_law {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : Ω → ℝ} {R : Ξ → ℝ} {μ ν : ℝ} {v : NNReal}
    (hX : HasLaw X (gaussianReal μ v) P) (hR : HasLaw R (gaussianReal ν v) Q) :
    HasLaw (fun z : Ω × Ξ => X z.1 - R z.2) (gaussianReal (μ - ν) (v + v)) (P.prod Q) := by
  have hx := hX.fun_comp (measurePreserving_fst (ν := Q)).hasLaw
  have hr := hR.fun_comp (measurePreserving_snd (μ := P)).hasLaw
  have hi := indepFun_prod₀ hX.aemeasurable hR.aemeasurable
  refine ⟨hx.aemeasurable.sub hr.aemeasurable, ?_⟩
  simpa only [sub_eq_add_neg, Pi.add_def, Pi.neg_def] using
    gaussianReal_add_gaussianReal_of_indepFun hi.neg_right hx (gaussianReal_neg hr)

private lemma shuffle_law (A B C D : Measure ℝ) [IsProbabilityMeasure A] [IsProbabilityMeasure B]
    [IsProbabilityMeasure C] [IsProbabilityMeasure D] :
    HasLaw (fun z : (ℝ × ℝ) × ℝ × ℝ => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((A.prod C).prod (B.prod D)) ((A.prod B).prod (C.prod D)) := by
  have mid := (measurePreserving_prodAssoc C B D).comp
    (((Measure.measurePreserving_swap (μ := B) (ν := C)).prod (MeasurePreserving.id D)).comp
      ((measurePreserving_prodAssoc B C D).symm _))
  exact (((measurePreserving_prodAssoc A C (B.prod D)).symm _).comp
    (((MeasurePreserving.id A).prod mid).comp (measurePreserving_prodAssoc A B (C.prod D)))).hasLaw

private lemma independent_differences {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X Y : Ω → ℝ} {R S : Ξ → ℝ} {A B C D : Measure ℝ} [IsProbabilityMeasure A]
    [IsProbabilityMeasure B] [IsProbabilityMeasure C] [IsProbabilityMeasure D]
    (hx : HasLaw X A P) (hy : HasLaw Y B P) (hr : HasLaw R C Q) (hs : HasLaw S D Q)
    (hxy : IndepFun X Y P) (hrs : IndepFun R S Q) :
    IndepFun (fun z : Ω × Ξ => X z.1 - R z.2) (fun z => Y z.1 - S z.2) (P.prod Q) := by
  have pair {U V : Type} [MeasurableSpace U] [MeasurableSpace V] {u : Ω → U} {v : Ξ → V}
      {M : Measure U} {N : Measure V} (hu : HasLaw u M P) (hv : HasLaw v N Q) :
      HasLaw (fun z : Ω × Ξ => (u z.1, v z.2)) (M.prod N) (P.prod Q) :=
    (indepFun_prod₀ hu.aemeasurable hv.aemeasurable).hasLaw_prod
      (hu.fun_comp measurePreserving_fst.hasLaw) (hv.fun_comp measurePreserving_snd.hasLaw)
  have h := (shuffle_law A B C D).fun_comp (pair (hxy.hasLaw_prod hx hy) (hrs.hasLaw_prod hr hs))
  have hi := (indepFun_iff_hasLaw_prodMk_prod (pair hx hr) (pair hy hs)).mpr h
  exact hi.comp (φ := fun p : ℝ × ℝ => p.1 - p.2) (ψ := fun p : ℝ × ℝ => p.1 - p.2)
    (by fun_prop) (by fun_prop)

/-- Relative calibration for an independent null reference and a target of nonzero effect.
Let `Xⱼ, Yⱼ` be the target's two groups on a probability space with law `P`, and `Rⱼ, Sⱼ`
the reference groups on a separate probability space with law `Q` (joint law `P × Q`).
Within each of the four sequences observations are pairwise independent, with respective
Gaussian laws `N(μA,v), N(μB,v), N(μ₀,v), N(μ₀,v)`, where `μA ≠ μB` and `v > 0`.
No independence between groups of the same gene is needed. For group sizes `a(t), b(t) → ∞`,
form the pooled pair/oracle ratio `Lₜ = T(X−R,Y−S)/T(X,Y)` on those prefixes, zero when
the oracle is zero. For `P`-almost every fixed target, `Lₜ → 1/√2` `Q`-almost surely and
every choice of medians of its reference laws tends to `1/√2`. If `|Lₜ| ≤ H` `Q`-almost
surely for each `t` with a single `Q`-integrable `H`, then `E_Q[Lₜ] → 1/√2` as well. -/
theorem nullReference_relative_centers {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X Y : ℕ → Ω → ℝ) (R S : ℕ → Ξ → ℝ) {μA μB μ₀ : ℝ} {v : NNReal}
    (hd : μA ≠ μB) (hv : v ≠ 0)
    (hX : ∀ j, HasLaw (X j) (gaussianReal μA v) P)
    (hY : ∀ j, HasLaw (Y j) (gaussianReal μB v) P)
    (hR : ∀ j, HasLaw (R j) (gaussianReal μ₀ v) Q)
    (hS : ∀ j, HasLaw (S j) (gaussianReal μ₀ v) Q)
    (hiX : Pairwise fun i j => IndepFun (X i) (X j) P)
    (hiY : Pairwise fun i j => IndepFun (Y i) (Y j) P)
    (hiR : Pairwise fun i j => IndepFun (R i) (R j) Q)
    (hiS : Pairwise fun i j => IndepFun (S i) (S j) Q)
    {a b : ℕ → ℕ} (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    ∀ᵐ x ∂P, let L t r := pairOracleRatio (fun i : Fin (a t) => X i x) (fun i => R i r)
              (fun j : Fin (b t) => Y j x) (fun j => S j r)
            (∀ᵐ r ∂Q, Tendsto (fun t => L t r) atTop (𝓝 (1 / Real.sqrt 2))) ∧
            (∀ med : ℕ → ℝ, (∀ t, IsMedian (Q.map (L t)) (med t)) →
              Tendsto med atTop (𝓝 (1 / Real.sqrt 2))) ∧
            (∀ H : Ξ → ℝ, Integrable H Q → (∀ t, ∀ᵐ r ∂Q, ‖L t r‖ ≤ H r) →
              Tendsto (fun t => ∫ r, L t r ∂Q) atTop (𝓝 (1 / Real.sqrt 2))) := by
  let D j (z : Ω × Ξ) := X j z.1 - R j z.2
  let E j (z : Ω × Ξ) := Y j z.1 - S j z.2
  have hD j : HasLaw (D j) (gaussianReal (μA - μ₀) (v + v)) (P.prod Q) :=
    product_difference_law (hX j) (hR j)
  have hE j : HasLaw (E j) (gaussianReal (μB - μ₀) (v + v)) (P.prod Q) :=
    product_difference_law (hY j) (hS j)
  have hpair := gaussian_pooled_ae D E hD hE
    (fun i j hij => independent_differences (hX i) (hX j) (hR i) (hR j) (hiX hij) (hiR hij))
    (fun i j hij => independent_differences (hY i) (hY j) (hS i) (hS j) (hiY hij) (hiS hij)) ha hb
  have href := (gaussian_mean_ae R hR hiR).and (gaussian_mean_ae S hS hiS)
  filter_upwards [gaussian_mean_ae X hX hiX, gaussian_mean_ae Y hY hiY,
    gaussian_pooled_ae X Y hX hY hiX hiY ha hb, Measure.ae_ae_of_ae_prod hpair] with x hx hy hs hp
  apply relative_centers_of_limits ha hb (fun t (j : Fin (a t)) => X j x)
    (fun t (j : Fin (b t)) => Y j x) (fun t r (j : Fin (a t)) => R j r)
    (fun t r (j : Fin (b t)) => S j r) (fun _ j => (hR j).aemeasurable)
    (fun _ j => (hS j).aemeasurable) (sub_ne_zero.mpr hd)
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)) ((hx.comp ha).sub (hy.comp hb)) hs
  · filter_upwards [href] with r hr
    simpa only [Function.comp_apply, Pi.sub_apply, sub_self] using (hr.1.comp ha).sub (hr.2.comp hb)
  · simpa only [D, E, NNReal.coe_add, two_mul, Pi.sub_def] using hp

end Limits

end Domains.Biology.Omics.SuperDeltaTStat
