/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DetectionPower
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Penalized pairwise-difference clustering of cellular prevalence

CliP models variant read counts as binomial. It fits logit prevalences by a Pearson-type
loss with the **fitted** binomial variance, plus a penalty on each pair of logits. Equal
fitted logits give equal cellular prevalences. The penalty is a parameter: in particular it
need not be convex (MCP and SCAD are options). The paper selects the tuning parameter and
merges small clusters after fitting; neither operation is part of the objective.

We distinguish this profile fit from quadratic clustering of already estimated prevalences.
Only the latter has a fixed-weight squared-error loss and an absolute-difference penalty.
Its mean-preservation and complete-fusion conclusions are not statements about CliP.

## Reference

S. C. Dentro, I. Leshchiner, K. Haase et al., “Characterizing genetic intra-tumor
heterogeneity across 2,658 human cancer genomes”, *Cell* 184(8) (2021), 2239–2254.e39,
<https://doi.org/10.1016/j.cell.2021.03.009>. STAR Methods, “CliP (Clonal structure
identification through Penalizing on pairwise difference)”, by K. Yu, H. Zhu and W. Wang.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering

open Finset Set MathlibExt.Biology.CancerGenomics.Absolute

noncomputable section

/-- CliP read counts and the clonal total copy number at one SNV. -/
structure Variant where
  /-- Total number of reads. -/
  depth : ℕ
  /-- Reads supporting the variant allele. -/
  reads : ℕ
  /-- Clonal total copy number. -/
  copies : ℕ
  depth_pos : 0 < depth
  reads_le : reads ≤ depth

/-- Nearest integer multiplicity, floored at one. At a half-integer `round` rounds up. -/
def multiplicity (ρ : ℝ) (v : Variant) : ℤ :=
  max 1 (round (v.reads / ((v.depth : ℝ) * ρ) * mixCopy ρ v.copies))

/-- Model VAF: cellular prevalence times multiplicity divided by mixture copy number.
Unlike a cancer cell fraction, cellular prevalence does not acquire another purity factor. -/
def expectedVAF (ρ : ℝ) (v : Variant) (ω : ℝ) : ℝ :=
  Real.sigmoid ω * (multiplicity ρ v : ℝ) / mixCopy ρ v.copies

/-- Binomial probability of the observed read count under CliP's mean model. -/
def readLikelihood (ρ : ℝ) (v : Variant) (ω : ℝ) : ℝ :=
  MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf v.depth (expectedVAF ρ v ω) v.reads

/-- Every admissible fitted VAF assigns positive binomial probability to the observations. -/
theorem readLikelihood_pos {ρ ω : ℝ} (v : Variant) (h : expectedVAF ρ v ω ∈ Set.Ioo 0 1) :
    0 < readLikelihood ρ v ω :=
  MathlibExt.Biology.CancerGenomics.DetectionPower.binomPmf_pos h.1 h.2 v.reads_le

/-- CliP's per-variant fidelity before the factor `1/2`. Its statistical domain is `0 < θ < 1`. -/
def profileTerm (v : Variant) (θ : ℝ) : ℝ :=
  v.depth * (θ - v.reads / (v.depth : ℝ)) ^ 2 / (θ * (1 - θ))

/-- The paper's penalized profile objective on logit prevalences. We keep the printed
`i ≤ j` convention; its diagonal is zero for all the named penalties. -/
def clipObjective {n : ℕ} (ρ : ℝ) (v : Fin n → Variant) (penalty : ℝ → ℝ)
    (ω : Fin n → ℝ) : ℝ :=
  (∑ i, profileTerm (v i) (expectedVAF ρ (v i) (ω i))) / 2 +
    ∑ i, ∑ j ∈ Finset.Ici i, penalty |ω i - ω j|

/-- A CliP fit minimizes the profile objective over logits with admissible binomial variances. -/
def IsClipFit {n : ℕ} (ρ : ℝ) (v : Fin n → Variant) (penalty : ℝ → ℝ)
    (ω : Fin n → ℝ) : Prop :=
  let D := {u : Fin n → ℝ | ∀ i, expectedVAF ρ (v i) (u i) ∈ Set.Ioo 0 1}
  ρ ∈ Set.Ioc 0 1 ∧ ω ∈ D ∧ IsMinOn (clipObjective ρ v penalty) D ω

/-- When all empirical VAFs are attainable in the interior, an unpenalized CliP fit is
exactly a coordinatewise match to those VAFs. Attainability matters for finite logits. -/
theorem clipFit_zero_iff {n : ℕ} {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1) (v : Fin n → Variant)
    (u : Fin n → ℝ) (hu : ∀ i, expectedVAF ρ (v i) (u i) ∈ Set.Ioo 0 1)
    (hy : ∀ i, expectedVAF ρ (v i) (u i) = (v i).reads / ((v i).depth : ℝ))
    (ω : Fin n → ℝ) (hω : ∀ i, expectedVAF ρ (v i) (ω i) ∈ Set.Ioo 0 1) :
    IsClipFit ρ v (fun _ => 0) ω ↔
      ∀ i, expectedVAF ρ (v i) (ω i) = (v i).reads / ((v i).depth : ℝ) := by
  have hn (z : Fin n → ℝ) (hz : ∀ i, expectedVAF ρ (v i) (z i) ∈ Set.Ioo 0 1) (i : Fin n) :
      0 ≤ profileTerm (v i) (expectedVAF ρ (v i) (z i)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (mul_nonneg (hz i).1.le (sub_nonneg.mpr (hz i).2.le))
  constructor
  · intro h i
    have hle : clipObjective ρ v (fun _ => 0) ω ≤ clipObjective ρ v (fun _ => 0) u := h.2.2 hu
    simp only [clipObjective, profileTerm, hy, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_div, sum_const_zero, add_zero] at hle
    have hterm := single_le_sum (fun j _ => hn ω hω j) (mem_univ i)
    have hzero : profileTerm (v i) (expectedVAF ρ (v i) (ω i)) = 0 := by
      apply le_antisymm _ (hn ω hω i); unfold profileTerm at *; linarith only [hle, hterm]
    have hd := mul_pos (hω i).1 (sub_pos.mpr (hω i).2)
    have hh := (div_eq_zero_iff.mp hzero).resolve_right hd.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hh).resolve_left
      (Nat.cast_ne_zero.mpr (v i).depth_pos.ne')))
  · intro h
    refine ⟨hρ, hω, ?_⟩
    intro z hz
    simpa [clipObjective, profileTerm, h] using div_nonneg (sum_nonneg fun i _ => hn z hz i)
      (by norm_num : (0 : ℝ) ≤ 2)

/-- Fitted prevalences and fitted logits induce the same clusters. -/
theorem sameCluster_iff {n : ℕ} (ω : Fin n → ℝ) (i j : Fin n) :
    Real.sigmoid (ω i) = Real.sigmoid (ω j) ↔ ω i = ω j := Real.sigmoid_inj

section Quadratic

open scoped NNReal

variable {ι : Type*} [Fintype ι]

/-- Weighted unsquared distances between all fitted pairs. The half counts each unordered
pair once for symmetric weights; for other weights it averages the two orientations. -/
def fusionPenalty (w : ι → ι → ℝ≥0) (x : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, (w i j : ℝ) * |x i - x j|) / 2

/-- Fixed-precision quadratic clustering of estimated prevalences `y`. The fidelity weights
`a` must be positive for identification; the edge weights and tuning parameter are nonnegative. -/
def quadraticObjective (a y : ι → ℝ) (w : ι → ι → ℝ≥0) (lam : ℝ≥0) (x : ι → ℝ) : ℝ :=
  (∑ i, a i * (x i - y i) ^ 2) / 2 + lam * fusionPenalty w x

private theorem fusionPenalty_nonneg (w : ι → ι → ℝ≥0) (x : ι → ℝ) : 0 ≤ fusionPenalty w x := by
  unfold fusionPenalty
  positivity

/-- Nonnegative pair weights make the absolute-difference penalty convex. -/
theorem convexOn_fusionPenalty (w : ι → ι → ℝ≥0) :
    ConvexOn ℝ Set.univ (fusionPenalty w) := by
  refine ⟨convex_univ, fun x _ z _ s t hs ht _ => ?_⟩
  simp only [fusionPenalty, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h (i j : ι) : (w i j : ℝ) * |s * x i + t * z i - (s * x j + t * z j)| ≤
      s * ((w i j : ℝ) * |x i - x j|) + t * ((w i j : ℝ) * |z i - z j|) := by
    rw [show s * x i + t * z i - (s * x j + t * z j) =
      s * (x i - x j) + t * (z i - z j) by ring]
    have hh := abs_add_le (s * (x i - x j)) (t * (z i - z j))
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (w i j).coe_nonneg]
  have hh := sum_le_sum (s := Finset.univ) (fun i _ =>
    sum_le_sum (s := Finset.univ) (fun j _ => h i j))
  simp only [sum_add_distrib, ← mul_sum] at hh
  linarith only [hh]

/-- Strictly convex fidelity remains strictly convex after adding the LASSO fusion term. -/
theorem strictConvexOn_add_fusion {f : (ι → ℝ) → ℝ} (hf : StrictConvexOn ℝ Set.univ f)
    (w : ι → ι → ℝ≥0) (lam : ℝ≥0) :
    StrictConvexOn ℝ Set.univ (fun x => f x + lam * fusionPenalty w x) :=
  hf.add_convexOn ((convexOn_fusionPenalty w).smul lam.coe_nonneg)

/-- Positive fidelity weights give strict convexity, even for disconnected or zero edge weights. -/
theorem strictConvexOn_quadraticObjective (a y : ι → ℝ) (ha : ∀ i, 0 < a i)
    (w : ι → ι → ℝ≥0) (lam : ℝ≥0) : StrictConvexOn ℝ Set.univ (quadraticObjective a y w lam) := by
  apply strictConvexOn_add_fusion (f := fun x => (∑ i, a i * (x i - y i) ^ 2) / 2)
  refine ⟨convex_univ, fun x _ z _ hxz s t hs ht hst => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, x k ≠ z k := not_forall.mp (fun h => hxz (funext h))
  have gap (i : ι) : s * (a i * (x i - y i) ^ 2) + t * (a i * (z i - y i) ^ 2) -
      a i * (s * x i + t * z i - y i) ^ 2 = a i * s * t * (x i - z i) ^ 2 := by
    rw [show s = 1 - t by linarith]; ring
  have h := sum_lt_sum (s := Finset.univ) (fun i _ => sub_nonneg.mp <| (gap i) ▸
    mul_nonneg (mul_nonneg (mul_nonneg (ha i).le hs.le) ht.le) (sq_nonneg _))
    ⟨k, mem_univ k, sub_pos.mp <| (gap k) ▸
      mul_pos (mul_pos (mul_pos (ha k) hs) ht) (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))⟩
  simp only [sum_add_distrib, ← mul_sum] at h
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [h]

private theorem mem_box_of_le (a y : ι → ℝ) (ha : ∀ i, 0 < a i)
    (w : ι → ι → ℝ≥0) (lam : ℝ≥0) {x : ι → ℝ} {c : ℝ}
    (hx : quadraticObjective a y w lam x ≤ c) :
    x ∈ Set.univ.pi (fun i => Set.Icc (y i - √(2 * c / a i)) (y i + √(2 * c / a i))) := by
  refine Set.mem_univ_pi.mpr fun i => ?_
  have hs := single_le_sum (f := fun j => a j * (x j - y j) ^ 2)
    (fun j _ => mul_nonneg (ha j).le (sq_nonneg _)) (mem_univ i)
  have hp := mul_nonneg lam.coe_nonneg (fusionPenalty_nonneg w x)
  unfold quadraticObjective at hx
  have hsq : (x i - y i) ^ 2 ≤ 2 * c / a i := (le_div_iff₀ (ha i)).mpr (by linarith)
  have hu := Real.le_sqrt_of_sq_le hsq
  have hl := Real.le_sqrt_of_sq_le (x := -(x i - y i)) (by simpa only [neg_sq] using hsq)
  exact ⟨by linarith, by linarith⟩

/-- For every dataset and every nonnegative tuning parameter the positive-weight quadratic
problem has exactly one global minimizer. No fit or bounded search region is assumed. -/
theorem existsUnique_quadraticFit (a y : ι → ℝ) (ha : ∀ i, 0 < a i)
    (w : ι → ι → ℝ≥0) (lam : ℝ≥0) : ∃! x, IsMinOn (quadraticObjective a y w lam) Set.univ x := by
  let F := quadraticObjective a y w lam
  let K := Set.univ.pi (fun i => Set.Icc (y i - √(2 * F y / a i)) (y i + √(2 * F y / a i)))
  have bound {x} (hx : F x ≤ F y) : x ∈ K := mem_box_of_le a y ha w lam hx
  have hc : Continuous F := by unfold F quadraticObjective fusionPenalty; fun_prop
  obtain ⟨x, _, hx⟩ := (isCompact_univ_pi (fun i => isCompact_Icc) : IsCompact K).exists_isMinOn
    ⟨y, bound le_rfl⟩ hc.continuousOn
  have hmin : IsMinOn F Set.univ x := isMinOn_univ_iff.mpr fun z => by
    rcases le_total (F z) (F y) with hz | hz
    · exact hx (bound hz)
    · exact (hx (bound le_rfl)).trans hz
  exact ⟨x, hmin, fun z hz => (strictConvexOn_quadraticObjective a y ha w lam).eq_of_isMinOn
    hz hmin (Set.mem_univ z) (Set.mem_univ x)⟩

/-- Turning off the penalty recovers every observed value, not merely their mean. -/
theorem quadraticFit_zero_iff (a y : ι → ℝ) (ha : ∀ i, 0 < a i) (w : ι → ι → ℝ≥0)
    (x : ι → ℝ) : IsMinOn (quadraticObjective a y w 0) Set.univ x ↔ x = y := by
  have h : IsMinOn (quadraticObjective a y w 0) Set.univ y := by
    apply isMinOn_univ_iff.mpr
    intro z
    simp only [quadraticObjective, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, sum_const_zero, zero_div, NNReal.coe_zero, zero_mul, add_zero]
    exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (ha i).le (sq_nonneg _)) (by norm_num)
  exact ⟨fun hx => (strictConvexOn_quadraticObjective a y ha w 0).eq_of_isMinOn hx h
    (Set.mem_univ _) (Set.mem_univ _), fun e => e ▸ h⟩

private theorem lineDeriv (b d : ℝ) : HasDerivAt (fun t : ℝ => b + t * d) d 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add b

private theorem pairDeriv (u v s t : ℝ) (h : u = v → s = t) :
    HasDerivAt (fun r : ℝ => |(u + r * s) - (v + r * t)|)
      ((SignType.sign (u - v) : ℝ) * (s - t)) 0 := by
  by_cases huv : u = v
  · rw [huv, h huv]
    simp [hasDerivAt_const]
  · have hh := (lineDeriv u s).sub (lineDeriv v t)
    have hn : u + 0 * s - (v + 0 * t) ≠ 0 := by simpa using sub_ne_zero.mpr huv
    simpa [Function.comp_def, Pi.sub_apply] using (hasDerivAt_abs hn).comp 0 hh

/-- Balance equation along any displacement constant within fitted clusters. Taking the
indicator of one cluster gives its weighted residual sum plus its signed external pull. -/
theorem clusterBalance (a y : ι → ℝ) (w : ι → ι → ℝ≥0) (lam : ℝ≥0) {x : ι → ℝ}
    (hx : IsMinOn (quadraticObjective a y w lam) Set.univ x) (d : ι → ℝ)
    (hd : ∀ i j, x i = x j → d i = d j) :
    (∑ i, a i * (x i - y i) * d i) + lam * ((∑ i, ∑ j,
      (w i j : ℝ) * ((SignType.sign (x i - x j) : ℝ) * (d i - d j))) / 2) = 0 := by
  let F := fun t : ℝ => quadraticObjective a y w lam (fun i => x i + t * d i)
  have hm : IsLocalMin F 0 := Filter.Eventually.of_forall fun t => by
    simpa [F] using isMinOn_univ_iff.mp hx (fun i => x i + t * d i)
  have hq (i : ι) := (lineDeriv (x i) (d i)).sub_const (y i)
  have hq' (i : ι) : HasDerivAt (fun t : ℝ => a i * (x i + t * d i - y i) ^ 2)
      (2 * (a i * (x i - y i) * d i)) 0 := by
    convert ((hq i).mul (hq i)).const_mul (a i) using 1 <;> simp [sq]
    ring
  have h₁ := (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hq' i)).mul_const (2 : ℝ)⁻¹
  have h₂ := ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => HasDerivAt.fun_sum
    (u := Finset.univ) (fun j _ => (pairDeriv _ _ _ _ (hd i j)).const_mul (w i j : ℝ)))).mul_const
      (2 : ℝ)⁻¹).const_mul (lam : ℝ)
  apply hm.hasDerivAt_eq_zero
  have half (b : ℝ) : 2 * b * 2⁻¹ = b := by ring
  simpa [F, quadraticObjective, fusionPenalty, div_eq_mul_inv, Pi.add_def, ← mul_sum, half] using
    h₁.add h₂

/-- A fitted cluster has the weighted mean of its observations **minus the external pull**
divided by its total precision. Its mean need not be the raw mean before complete fusion. -/
theorem clusterMean_eq (a y : ι → ℝ) (ha : ∀ i, 0 < a i) (w : ι → ι → ℝ≥0)
    (lam : ℝ≥0) {x : ι → ℝ} (hx : IsMinOn (quadraticObjective a y w lam) Set.univ x)
    (k : ι) :
    let C := Finset.univ.filter fun i => x i = x k
    let d := fun i => if x i = x k then (1 : ℝ) else 0
    x k = ((∑ i ∈ C, a i * y i) - lam * ((∑ i, ∑ j,
      (w i j : ℝ) * ((SignType.sign (x i - x j) : ℝ) * (d i - d j))) / 2)) / ∑ i ∈ C, a i := by
  intro C d
  have hd (i j : ι) (h : x i = x j) : d i = d j := by simp only [d, h]
  have hm := clusterBalance a y w lam hx d hd
  have hs : ∑ i, a i * (x i - y i) * d i = (∑ i ∈ C, a i) * x k - ∑ i ∈ C, a i * y i := by
    calc ∑ i, a i * (x i - y i) * d i = ∑ i ∈ C, a i * (x k - y i) := by
           rw [sum_filter]; refine sum_congr rfl fun i _ => ?_
           by_cases h : x i = x k <;> simp [d, h]
         _ = _ := by simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [hs] at hm
  have hC : C.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  apply (eq_div_iff (sum_pos (fun i _ => ha i) hC).ne').mpr
  linarith only [hm]

/-- Translating the entire fit changes no pair differences, so it preserves the weighted sum. -/
theorem weightedSum_eq (a y : ι → ℝ) (w : ι → ι → ℝ≥0) (lam : ℝ≥0) {x : ι → ℝ}
    (hx : IsMinOn (quadraticObjective a y w lam) Set.univ x) :
    ∑ i, a i * x i = ∑ i, a i * y i := by
  have h := clusterBalance a y w lam hx (fun _ => 1) (fun _ _ _ => rfl)
  simpa [mul_sub, sum_sub_distrib, sub_eq_zero] using h

/-- In particular the ordinary sum of fitted prevalences is preserved for equal precisions. -/
theorem sum_eq (y : ι → ℝ) (w : ι → ι → ℝ≥0) (lam : ℝ≥0) {x : ι → ℝ}
    (hx : IsMinOn (quadraticObjective (fun _ => 1) y w lam) Set.univ x) : ∑ i, x i = ∑ i, y i := by
  simpa using weightedSum_eq (fun _ => 1) y w lam hx

private theorem star_bound (w : ι → ι → ℝ≥0) (lam : ℝ≥0) (b x : ι → ℝ) (k : ι)
    (hk : ∀ i, i ≠ k → |b i| ≤ (lam : ℝ) * w i k / 2) :
    -(∑ i, b i * (x i - x k)) ≤ lam * fusionPenalty w x := by
  have hh (i : ι) : -(b i * (x i - x k)) ≤
      (lam : ℝ) * (∑ j, (w i j : ℝ) * |x i - x j|) / 2 := by
    have hrow := single_le_sum (f := fun j => (w i j : ℝ) * |x i - x j|)
      (fun j _ => mul_nonneg (w i j).coe_nonneg (abs_nonneg _)) (mem_univ k)
    by_cases he : i = k
    · subst i
      simp only [sub_self, abs_zero, mul_zero, neg_zero] at hrow ⊢
      exact div_nonneg (mul_nonneg lam.coe_nonneg hrow) (by norm_num)
    · have hb := mul_le_mul_of_nonneg_right (hk i he) (abs_nonneg (x i - x k))
      have hab := neg_le_abs (b i * (x i - x k))
      rw [abs_mul] at hab
      linarith only [hab, hb, mul_le_mul_of_nonneg_left hrow lam.coe_nonneg]
  have hsum := sum_le_sum (s := Finset.univ) fun i _ => hh i
  simpa only [fusionPenalty, sum_neg_distrib, ← sum_div, ← mul_sum, mul_div_assoc] using hsum

/-- A sufficient finite tuning bound: edges to one variant alone can pay for all deviations
from the weighted centroid. The other edges can have arbitrary nonnegative weights. -/
theorem completeFusion_of_bound (a y : ι → ℝ) (ha : ∀ i, 0 < a i) (w : ι → ι → ℝ≥0)
    (lam : ℝ≥0) (k : ι) (c : ℝ) (hc : c * (∑ i, a i) = ∑ i, a i * y i)
    (hk : ∀ i, i ≠ k → |a i * (c - y i)| ≤ (lam : ℝ) * w i k / 2) (x : ι → ℝ) :
    IsMinOn (quadraticObjective a y w lam) Set.univ x ↔ x = fun _ => c := by
  have hzero : ∑ i, a i * (c - y i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]; linarith
  have hm : IsMinOn (quadraticObjective a y w lam) Set.univ (fun _ => c) := by
    apply isMinOn_univ_iff.mpr
    intro z
    have hshift : ∑ i, a i * (c - y i) * (z i - z k) = ∑ i, a i * (c - y i) * (z i - c) := by
      simp only [mul_sub (a _ * _) _ _, sum_sub_distrib, ← sum_mul, hzero, zero_mul]
    have h := star_bound w lam (fun i => a i * (c - y i)) z k hk
    rw [hshift] at h
    have hsq (i : ι) : a i * (c - y i) ^ 2 + 2 * (a i * (c - y i) * (z i - c)) ≤
        a i * (z i - y i) ^ 2 := by nlinarith only [mul_nonneg (ha i).le (sq_nonneg (z i - c))]
    have hs := sum_le_sum (s := Finset.univ) fun i _ => hsq i
    simp only [sum_add_distrib, ← mul_sum] at hs
    simp only [quadraticObjective, fusionPenalty, sub_self, abs_zero, mul_zero, sum_const_zero,
      zero_div, add_zero] at h ⊢
    linarith only [h, hs]
  exact ⟨fun hx => (strictConvexOn_quadraticObjective a y ha w lam).eq_of_isMinOn hx hm
    (Set.mem_univ _) (Set.mem_univ _), fun e => e ▸ hm⟩

/-- For a positive-weight star (in particular a positive complete graph), all sufficiently
large tuning parameters give exactly one cluster at the weighted sample mean. -/
theorem eventually_completeFusion (a y : ι → ℝ) (ha : ∀ i, 0 < a i) (w : ι → ι → ℝ≥0)
    (k : ι) (hw : ∀ i, i ≠ k → 0 < w i k) : ∃ L : ℝ≥0, ∀ lam ≥ L, ∀ x : ι → ℝ,
    IsMinOn (quadraticObjective a y w lam) Set.univ x ↔
      x = fun _ => (∑ i, a i * y i) / ∑ i, a i := by
  let c := (∑ i, a i * y i) / ∑ i, a i
  let g := fun i => 2 * |a i * (c - y i)| / (w i k : ℝ)
  have hg (i : ι) : 0 ≤ g i := div_nonneg (by positivity) (w i k).coe_nonneg
  refine ⟨Real.toNNReal (∑ i, g i), fun lam hL x =>
    completeFusion_of_bound a y ha w lam k c ?_ ?_ x⟩
  · exact div_mul_cancel₀ _ (sum_pos (fun i _ => ha i) ⟨k, mem_univ k⟩).ne'
  · intro i hik
    have h : (∑ i, g i) ≤ (lam : ℝ) := by
      simpa only [Real.coe_toNNReal _ (sum_nonneg fun i _ => hg i)] using
        (show ((Real.toNNReal (∑ i, g i) : ℝ≥0) : ℝ) ≤ lam from hL)
    have hi := (single_le_sum (fun j _ => hg j) (mem_univ i)).trans h
    have key := (div_le_iff₀ (show (0 : ℝ) < w i k from hw i hik)).mp hi
    linarith only [key]

private theorem uniformPenalty_perm (x : ι → ℝ) (e : Equiv.Perm ι) :
    fusionPenalty (fun _ _ => 1) (x ∘ e) = fusionPenalty (fun _ _ => 1) x := by
  simp only [fusionPenalty, Function.comp_apply, NNReal.coe_one, one_mul]
  congr 1
  calc ∑ i, ∑ j, |x (e i) - x (e j)| = ∑ i, ∑ j, |x (e i) - x j| := by
         exact sum_congr rfl (fun i _ => Equiv.sum_comp e (fun j => |x (e i) - x j|))
       _ = _ := Equiv.sum_comp e (fun i => ∑ j, |x i - x j|)

/-- With equal precisions and uniform pair weights, observed order (including ties) is
preserved. Arbitrary edge weights need not be invariant under swapping two variants. -/
theorem order_preserved (y : ι → ℝ) (lam : ℝ≥0) {x : ι → ℝ}
    (hx : IsMinOn (quadraticObjective (fun _ => 1) y (fun _ _ => 1) lam) Set.univ x)
    {i j : ι} (hij : y i ≤ y j) : x i ≤ x j := by
  classical
  by_contra! hinv
  have hne : i ≠ j := fun e => lt_irrefl _ (e ▸ hinv)
  let e := Equiv.swap i j
  let z := x ∘ e
  have dz (k : ι) : (z k - y k) ^ 2 - (x k - y k) ^ 2 =
      (if k = i then (x j - y i) ^ 2 - (x i - y i) ^ 2 else 0) +
      (if k = j then (x i - y j) ^ 2 - (x j - y j) ^ 2 else 0) := by
    by_cases hi : k = i
    · subst k; simp [z, e, hne]
    by_cases hj : k = j
    · subst k; simp [z, e, hne.symm]
    simp [z, e, Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  have hsum := sum_congr (s₁ := Finset.univ) rfl (fun k _ => dz k)
  simp only [sum_sub_distrib, sum_add_distrib, sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  let F := quadraticObjective (fun _ => 1) y (fun _ _ => 1) lam
  have hzx : F z ≤ F x := by
    simp only [F, quadraticObjective, one_mul, z, uniformPenalty_perm]
    change (∑ k, (z k - y k) ^ 2) / 2 + _ ≤ _
    nlinarith only [hsum, mul_nonneg (sub_nonneg.mpr hij) (sub_nonneg.mpr hinv.le)]
  have hz : IsMinOn F Set.univ z := isMinOn_univ_iff.mpr fun u =>
    hzx.trans (isMinOn_univ_iff.mp hx u)
  have he := (strictConvexOn_quadraticObjective _ y (fun _ => zero_lt_one) _ lam).eq_of_isMinOn
    hz hx (Set.mem_univ _) (Set.mem_univ _)
  exact hinv.ne (by simpa [z, e] using congrFun he i)

end Quadratic

end

end Domains.Biology.CancerGenomics.PenalizedPrevalenceClustering
