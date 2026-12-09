/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.ReadDepthMultiplicity
public import MathlibExt.Probability.Statistics.MidpointMedian
public import MathlibExt.Probability.Statistics.Slutsky

/-!
# Contig multiplicity from read depth

We use the circular Lander–Waterman model for the expected depth of a collapsed base. There are
two distinct copy indices: copies of the replicon per cell, and copies of the sequence on each
replicon. The expected depth depends only on their product.

Wick, Judd, Gorrie and Holt, *Unicycler* (2017), “Multiplicity”, use both depth and graph
connections. The rounded ratio below is a depth-only estimator. Its consistency is conditional
on the two normalized depth statistics converging in probability; expected depth alone does not
establish either limit. The median counterexample counts assembled bases, not contigs, and uses
exact depths on the two-copy bases, not just their expectations.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Bioinformatics.ContigReadDepthMultiplicity

open Cslib.Bioinformatics.Assembly.ReadDepthMultiplicity
open Filter MeasureTheory Topology

/-- For natural genome length `G`, read count `N`, read length `L`, positive replicon copy number
`n` and positive within-replicon multiplicity `k`, let `p r c : Fin G` be the genomic position of
one contig base in copy `c` of replicon `r`. Average its summed read depths over the `G ^ N`
start tuples, counting every indexed copy even if positions coincide. The divisor is nonzero
because `p` has a nonempty domain. This finite average uses Lander and Waterman (1988) for
uniform circular placement and Wick et al. (2017), “Multiplicity”, for pooling reads;
the two-index aggregation is defined here. -/
noncomputable def meanCollapsedDepth {G : ℕ} (N L : ℕ) (n k : ℕ+)
    (p : Fin n → Fin k → Fin G) : ℝ :=
  (∑ starts : Fin N → Fin G, ∑ r, (contigDepth L starts (p r) : ℝ)) / (G : ℝ) ^ N

/-- For `N` independent uniform read starts on a circle of length `G`, reads of length `L ≤ G`,
positive integers `n, k`, and any copy positions `p : Fin n → Fin k → Fin G`, the expected depth
of the collapsed base is `n k (N L / G)`. In particular the factor for a once-present replicon is
`k`. The circular single-copy depth is from the Lander–Waterman model (1988); the product law
for the pooling convention of Wick et al. (2017), “Multiplicity”, is derived here. -/
theorem meanCollapsedDepth_eq {G N L : ℕ} (hL : L ≤ G) (n k : ℕ+)
    (p : Fin n → Fin k → Fin G) :
    meanCollapsedDepth N L n k p = (n : ℕ) * (k : ℕ) * ((N : ℝ) * L / G) := by
  have hsingle (r : Fin n) :
      (∑ starts : Fin N → Fin G, (contigDepth L starts (p r) : ℝ)) / (G : ℝ) ^ N =
        (k : ℕ) * ((N : ℝ) * L / G) :=
    (round_medianContigDepth_div_eq_multiplicity k.property (fun _ => G) (fun _ => N)
      (fun _ => L) (fun _ => 1) (fun _ => hL) (fun _ => one_pos) (fun _ _ => p r)
      (fun _ => (N : ℝ) * L / G) (fun _ => rfl) (fun _ _ => 0)).1 0 0
  unfold meanCollapsedDepth
  rw [Finset.sum_comm, Finset.sum_div]
  simp [hsingle, mul_assoc]

/-- Fix a natural read count `N` and read length `L ≤ G` on a circular genome of length `G`.
For positive replicon counts `n₁, n₂`, positive within-replicon multiplicities `k₁, k₂`, and
arbitrary positions `p₁, p₂` for the respective copies, equality of the integer products
`n₁ k₁ = n₂ k₂` implies equality of the two expected depths under uniform placement.
This non-identifiability of the factors from expected depth is derived here from the depth
model of Lander and Waterman (1988) and Wick et al. (2017), “Multiplicity”. -/
theorem meanCollapsedDepth_eq_of_copyProduct_eq {G N L : ℕ} (hL : L ≤ G)
    {n₁ k₁ n₂ k₂ : ℕ+} (hp : (n₁ : ℕ) * k₁ = (n₂ : ℕ) * k₂)
    (p₁ : Fin n₁ → Fin k₁ → Fin G) (p₂ : Fin n₂ → Fin k₂ → Fin G) :
    meanCollapsedDepth N L n₁ k₁ p₁ = meanCollapsedDepth N L n₂ k₂ p₂ := by
  have hcast : ((n₁ : ℕ) : ℝ) * (k₁ : ℕ) = ((n₂ : ℕ) : ℝ) * (k₂ : ℕ) := by exact_mod_cast hp
  simp only [meanCollapsedDepth_eq hL, hcast]

/-- On a probability space let `D m > 0` be the deterministic single-copy depth. Let `d m` and
`B m` be measurable real statistics (contig median depth and estimated baseline, respectively).
For any positive integer `k`, if `d m / D m → k` and `B m / D m → 1` in probability, then
the probability that `|d m / B m - k| < 1/2` tends to one, as does the probability that
`round (d m / B m) = k`.
Division is totalized at zero; no separate positivity hypothesis on `B m` is needed. Half-integer
ties round upward and are excluded from the first event. Wick et al. (2017), “Multiplicity”,
motivate the depth ratio, not these convergence hypotheses or conclusions; the consistency of
the rounded depth-only rule is derived here. -/
theorem roundedRatio_consistent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (k : ℕ+) (D : ℕ → ℝ) (hD : ∀ m, 0 < D m)
    (d B : ℕ → Ω → ℝ) (hd : ∀ m, Measurable (d m)) (hB : ∀ m, Measurable (B m))
    (hx : TendstoInMeasure μ (fun m ω => d m ω / D m) atTop (fun _ => ((k : ℕ) : ℝ)))
    (hy : TendstoInMeasure μ (fun m ω => B m ω / D m) atTop (fun _ => (1 : ℝ))) :
    Tendsto (fun m => μ.real {ω | |d m ω / B m ω - (k : ℕ)| < 1 / 2}) atTop (𝓝 1) ∧
      Tendsto (fun m => μ.real {ω | round (d m ω / B m ω) = (k : ℕ)}) atTop (𝓝 1) := by
  let q (m : ℕ) (ω : Ω) := d m ω / B m ω
  have cancel (m : ℕ) (x y : ℝ) : (x / D m) / (y / D m) = x / y := by
    by_cases hy0 : y = 0
    · simp [hy0]
    · field_simp [(hD m).ne', hy0]
  have hpair : TendstoInMeasure μ (fun m ω => (d m ω / D m, B m ω / D m)) atTop
      (fun _ => (((k : ℕ) : ℝ), (1 : ℝ))) := by
    rw [tendstoInMeasure_iff_dist] at hx hy ⊢
    intro ε hε
    have h := (hx ε hε).add (hy ε hε)
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => zero_le) fun m => ?_
    simpa only [Prod.dist_eq, le_max_iff, Set.ofPred_or] using
      (measure_union_le (μ := μ) {ω | ε ≤ dist (d m ω / D m) ((k : ℕ) : ℝ)}
        {ω | ε ≤ dist (B m ω / D m) (1 : ℝ)})
  have hdiv : ContinuousAt (fun z : ℝ × ℝ => z.1 / z.2) (((k : ℕ) : ℝ), (1 : ℝ)) :=
    continuousAt_fst.div continuousAt_snd one_ne_zero
  have hq : TendstoInMeasure μ q atTop (fun _ => ((k : ℕ) : ℝ)) := by
    simpa only [q, cancel, div_one] using hpair.comp_const_of_continuousAt hdiv
  have hbad := tendstoInMeasure_iff_dist.1 hq (1 / 2) (by norm_num)
  have hreal : Tendsto (fun m => μ.real {ω | 1 / 2 ≤ |q m ω - (k : ℕ)|}) atTop (𝓝 0) := by
    simpa only [Measure.real, Function.comp_def, Real.dist_eq, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal (by simp : (0 : ENNReal) ≠ ⊤)).comp hbad
  have hgood : Tendsto (fun m => μ.real {ω | |q m ω - (k : ℕ)| < 1 / 2}) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hreal
    rw [sub_zero] at h
    refine h.congr fun m => ?_
    have hm : Measurable (q m) := (hd m).div (hB m)
    have hmeas : MeasurableSet {ω | 1 / 2 ≤ |q m ω - (k : ℕ)|} :=
      measurableSet_le measurable_const (by fun_prop)
    rw [← probReal_compl_eq_one_sub hmeas]
    congr 1
    ext ω
    simp
  refine ⟨hgood, tendsto_of_tendsto_of_tendsto_of_le_of_le hgood tendsto_const_nhds ?_ ?_⟩
  · intro m
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)
    intro ω hω
    have h := abs_lt.mp (show |q m ω - (k : ℕ)| < 1 / 2 from hω)
    change round (q m ω) = ((k : ℕ) : ℤ)
    rw [round_eq_iff, Set.mem_Ico, Int.cast_natCast]
    constructor <;> linarith [h.1, h.2]
  · intro m
    rw [← probReal_univ (μ := μ)]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))

/-- Let `D > 0`. Suppose `j` assembled positions each have depth exactly `2D`, as for noiseless
two-copy sequence, and the remaining positions have an arbitrary finite multiset `rest` of
real depths with `rest.card < j`. The midpoint median of all positions (both central order
statistics averaged, with repetitions counted) is `2D`. Rounding a two-copy contig depth `2D`
divided by this median returns `1`, not `2`. Wick et al. (2017), “Multiplicity”, use an assembly
median as a baseline; this strict-majority failure of the depth-only estimator is derived here. -/
theorem twoCopyMajority_median_failure {D : ℝ} (hD : 0 < D) {j : ℕ} (rest : Multiset ℝ)
    (hmajor : rest.card < j) :
    let s := Multiset.replicate j (2 * D) + rest
    s.midpointMedian = 2 * D ∧ round (2 * D / s.midpointMedian) = 1 := by
  let t := 2 * D
  let s := Multiset.replicate j t + rest
  have countCopies (a : ℝ) (n : ℕ) :
      ((Multiset.replicate n t).filter (· ≤ a)).card = if t ≤ a then n else 0 := by
    induction n with
    | zero => simp
    | succ n ih => by_cases h : t ≤ a <;> simp [Multiset.replicate_succ, h, ih]
  have hb (a : ℝ) (ha : a < t) : s.midpointMedian ∈ Set.Ioc a t := by
    apply Multiset.midpointMedian_mem_Ioc
    · have hc := Multiset.card_le_card (Multiset.filter_le (fun x => x ≤ a) rest)
      simp [s, countCopies, ha.not_ge]
      omega
    · simp [s, countCopies]
      omega
  have hm : s.midpointMedian = t := by
    apply le_antisymm (hb (t - 1) (by linarith)).2
    exact le_of_not_gt fun h => (lt_irrefl _) (hb _ h).1
  change s.midpointMedian = t ∧ round (t / s.midpointMedian) = 1
  exact ⟨hm, by rw [hm, div_self (by dsimp [t]; positivity), round_one]⟩

end Domains.Biology.Bioinformatics.ContigReadDepthMultiplicity
