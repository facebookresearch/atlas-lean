/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import PhyslibExt.StatisticalMechanics.RandomCluster.OpenCountDeviation
public import PhyslibExt.StatisticalMechanics.RandomCluster.DensityFiniteToInfinite
public import PhyslibExt.StatisticalMechanics.RandomCluster.AvgDensityCollapse
public import PhyslibExt.StatisticalMechanics.RandomCluster.UniformBulkDeviation
public import PhyslibExt.StatisticalMechanics.RandomCluster.FreeTranslationInvariance

/-!
# Open-edge count deviations from edge densities in a box

For the `q = 2` random-cluster model on the box `Λₙ = [-n, n]ᵈ ⊆ ℤᵈ` with `0 < p < 1` and at least
one edge, write `|E|` for its number of edges and `a` (`b`) for the average over its edges of the
infinite-volume free (wired) edge density on `ℤᵈ`. Under the free (boundary-wired) box measure, the
number of open edges is at most `(a + ε) |E|` (at least `(b - ε) |E|`) with probability at least
`ε`, for `0 < ε ≤ 1 - a` (`0 < ε ≤ b`).

## i. Overview

For `q = 2`, the infinite-volume free (wired) edge densities bound the finite-box free (wired) edge
marginals from above (below), so the mean open-edge count under the free (wired) box measure is at
most (at least) the average free (wired) density times the number of edges. A reverse Markov
inequality for a count bounded by the number of edges then turns each mean bound into a lower bound
on the probability that the count stays at most `(a + ε) |E|` (at least `(b - ε) |E|`). All results
are proved unconditionally, under `0 < p < 1` and, where they are used, a nonempty edge set and
`0 < ε ≤ 1 - a` (free) or `0 < ε ≤ b` (wired); the non-averaged versions instead assume that every
free (wired) edge density of the box equals a common value `a ≥ 0` (`b ≤ 1`).

## ii. Key results

- `free_openCount_le_avgDensity_add_prob_ge` : under the free measure, the open-edge count is at
  most `(a + ε) |E|` with probability at least `ε` for `0 < ε ≤ 1 - a`, where `a` is the average
  free density.
- `wired_openCount_ge_avgDensity_sub_prob_ge` : under the wired measure, the open-edge count is at
  least `(b - ε) |E|` with probability at least `ε` for `0 < ε ≤ b`, where `b` is the average wired
  density.
- `den_openCount_upper_deviation_iv`, `den_openCount_lower_deviation_iv` : the same bounds when all
  edge densities equal a common value.

## iii. Table of contents

- A. Mean open-edge counts
- B. Deviation bounds under a common edge density
- C. Average edge densities
- D. Deviation bounds for the average density

## iv. References

- G. Grimmett, *The Random-Cluster Model*, Springer (2006).
-/

@[expose] public section

open MeasureTheory Filter Topology SimpleGraph Set
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace StatMech

namespace FK

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Mean open-edge counts -/

lemma ivd_freeMeanOpenCount_le (n : ℕ) {p a : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hhom : ∀ e ∈ (boxGraph d n).edgeFinset, freeEdgeDensity d 2 (edgeIncl d n e) p = a) :
    fkMeanOpenCount (boxGraph d n) p 2 ≤ a * ((boxGraph d n).edgeFinset.card : ℝ) := by
  rw [fkMeanOpenCount_eq_sum_marginals]
  calc ∑ e ∈ (boxGraph d n).edgeFinset, edgeMarginalOpen (boxGraph d n) p 2 e
      = ∑ e ∈ (boxGraph d n).edgeFinset, edgeMargProb (fkProb (boxGraph d n) p 2) e :=
        Finset.sum_congr rfl fun e _ => (edgeMargProb_fkProb (boxGraph d n) p 2 e).symm
    _ ≤ ∑ e ∈ (boxGraph d n).edgeFinset, a := by
        refine Finset.sum_le_sum fun e he => ?_
        have h1 := dfi_free_per_edge_le n n (le_refl n) e hp hp1
        rw [bdp_innerEdgeLE_refl n e] at h1
        rw [← hhom e he]; exact h1
    _ = a * ((boxGraph d n).edgeFinset.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma ivd_wiredMeanOpenCount_eq_sum_marginals (n : ℕ) (p : ℝ) :
    (∑ ω : ConfigSpace (Sym2 (boxVerts d n)),
        (chOpenCount (boxGraph d n) ω : ℝ)
          * wiredFkProb (boxGraph d n) (boxBoundary d n) p 2 ω)
      = ∑ e ∈ (boxGraph d n).edgeFinset,
          edgeMargProb (wiredFkProb (boxGraph d n) (boxBoundary d n) p 2) e := by
  have hexp : ∀ ω : ConfigSpace (Sym2 (boxVerts d n)),
      (chOpenCount (boxGraph d n) ω : ℝ)
          * wiredFkProb (boxGraph d n) (boxBoundary d n) p 2 ω
        = ∑ e ∈ (boxGraph d n).edgeFinset,
            (if ω e = true then wiredFkProb (boxGraph d n) (boxBoundary d n) p 2 ω else 0) := by
    intro ω
    rw [chOpenCount_eq_sum_indicator (boxGraph d n) ω, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => by split <;> ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold edgeMargProb
  exact (Finset.sum_congr rfl fun ω _ => by split <;> simp_all)

lemma ivd_wiredMeanOpenCount_ge (n : ℕ) {p b : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hhom : ∀ e ∈ (boxGraph d n).edgeFinset, wiredEdgeDensity d 2 (edgeIncl d n e) p = b) :
    b * ((boxGraph d n).edgeFinset.card : ℝ)
      ≤ ∑ ω : ConfigSpace (Sym2 (boxVerts d n)),
          (chOpenCount (boxGraph d n) ω : ℝ)
            * wiredFkProb (boxGraph d n) (boxBoundary d n) p 2 ω := by
  rw [ivd_wiredMeanOpenCount_eq_sum_marginals]
  calc b * ((boxGraph d n).edgeFinset.card : ℝ)
      = ∑ _e ∈ (boxGraph d n).edgeFinset, b := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ (boxGraph d n).edgeFinset,
          edgeMargProb (wiredFkProb (boxGraph d n) (boxBoundary d n) p 2) e := by
        refine Finset.sum_le_sum fun e he => ?_
        have h1 := dfi_wired_per_edge_ge n n (le_refl n) e hp hp1
        rw [bdp_innerEdgeLE_refl n e] at h1
        rw [← hhom e he]; exact h1

/-- The probability that at least `s` edges of the box `Λₙ = [-n, n]ᵈ` are open, under the `q = 2`
random-cluster measure on `Λₙ` with edge parameter `p`, wired along its vertex boundary. The sum is
a probability for `0 < p < 1`. -/
noncomputable def ivd_wiredOpenCountGeProb (d n : ℕ) (p : ℝ) (s : ℝ) : ℝ :=
  ∑ ω ∈ Finset.univ.filter
      (fun ω : ConfigSpace (Sym2 (boxVerts d n)) => s ≤ (chOpenCount (boxGraph d n) ω : ℝ)),
    wiredFkProb (boxGraph d n) (boxBoundary d n) p 2 ω

/-! ## B. Deviation bounds under a common edge density -/

/-- Under the free `q = 2` box measure on `Λₙ` with `0 < p < 1`, if `Λₙ` has an edge and the mean
open-edge count is at most `μ |E|` with `0 ≤ μ`, then for `0 < ε ≤ 1 - μ` the open-edge count is
at most `(μ + ε) |E|` with probability at least `ε`. -/
private lemma ivd_free_prob_ge_of_mean_le (n : ℕ) {p μ ε : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hμ : 0 ≤ μ) (hε : 0 < ε) (hμε : μ + ε ≤ 1)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ))
    (hmean : fkMeanOpenCount (boxGraph d n) p 2 ≤ μ * ((boxGraph d n).edgeFinset.card : ℝ)) :
    ε ≤ fkOpenCountLeProb (boxGraph d n) p 2 ((μ + ε) * ((boxGraph d n).edgeFinset.card : ℝ)) := by
  have hrm := reverse_markov_upper
      (fun ω : ConfigSpace (Sym2 (boxVerts d n)) => fkProb (boxGraph d n) p 2 ω)
      (fun ω => (chOpenCount (boxGraph d n) ω : ℝ))
      (fun ω => fkProb_nonneg (boxGraph d n) hp hp1 (by norm_num) ω)
      (fkProb_sum_eq_one (boxGraph d n) hp hp1 (by norm_num))
      (fun ω => by positivity)
      (M := ((boxGraph d n).edgeFinset.card : ℝ)) (μ := μ) (ε := ε) hmean hμ hε hEpos
  have hε_le : ε ≤ ε / (μ + ε) := by
    rw [le_div_iff₀ (by linarith : (0:ℝ) < μ + ε)]
    nlinarith
  exact le_trans hε_le hrm

/-- For the `q = 2` random-cluster model on `Λₙ` with `0 < p < 1`: if every edge of `Λₙ` has
infinite-volume free edge density `a ≥ 0` on `ℤᵈ`, then under the free box measure the number of
open edges is at most `(a + ε) |E|` with probability at least `ε`, for `0 < ε ≤ 1 - a`, provided
`Λₙ` has an edge (`|E|` is its number of edges). -/
lemma den_openCount_upper_deviation_iv (n : ℕ) {p a : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (ha0 : 0 ≤ a)
    (hhom : ∀ e ∈ (boxGraph d n).edgeFinset, freeEdgeDensity d 2 (edgeIncl d n e) p = a)
    {ε : ℝ} (hε : 0 < ε) (hεa : ε ≤ 1 - a)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ)) :
    ε ≤ fkOpenCountLeProb (boxGraph d n) p 2 ((a + ε) * ((boxGraph d n).edgeFinset.card : ℝ)) :=
  ivd_free_prob_ge_of_mean_le n hp hp1 ha0 hε (by linarith) hEpos
    (ivd_freeMeanOpenCount_le n hp hp1 hhom)

/-- Under the wired `q = 2` box measure on `Λₙ` with `0 < p < 1`, if `Λₙ` has an edge and the mean
open-edge count is at least `ν |E|` with `ν ≤ 1`, then for `0 < ε ≤ ν` the open-edge count is at
least `(ν - ε) |E|` with probability at least `ε`. -/
private lemma ivd_wired_prob_ge_of_mean_ge (n : ℕ) {p ν ε : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hν1 : ν ≤ 1) (hε : 0 < ε) (hεν : ε ≤ ν)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ))
    (hmean : ν * ((boxGraph d n).edgeFinset.card : ℝ)
      ≤ ∑ ω : ConfigSpace (Sym2 (boxVerts d n)),
          (chOpenCount (boxGraph d n) ω : ℝ)
            * wiredFkProb (boxGraph d n) (boxBoundary d n) p 2 ω) :
    ε ≤ ivd_wiredOpenCountGeProb d n p ((ν - ε) * ((boxGraph d n).edgeFinset.card : ℝ)) := by
  have hrm := reverse_markov_lower
      (fun ω : ConfigSpace (Sym2 (boxVerts d n)) =>
        wiredFkProb (boxGraph d n) (boxBoundary d n) p 2 ω)
      (fun ω => (chOpenCount (boxGraph d n) ω : ℝ))
      (M := ((boxGraph d n).edgeFinset.card : ℝ))
      (fun ω => wiredFkProb_nonneg (boxGraph d n) (boxBoundary d n) hp hp1 (by norm_num) ω)
      (wiredFkProb_sum_eq_one (boxGraph d n) (boxBoundary d n) hp hp1 (by norm_num))
      (fun ω => by unfold chOpenCount; exact_mod_cast Finset.card_filter_le _ _)
      (ν := ν) (ε := ε) hmean hν1 hε hEpos
  have hε_le : ε ≤ ε / (1 - ν + ε) := by
    rw [le_div_iff₀ (by linarith : (0:ℝ) < 1 - ν + ε)]
    nlinarith
  exact le_trans hε_le hrm

/-- For the `q = 2` random-cluster model on `Λₙ` with `0 < p < 1`: if every edge of `Λₙ` has
infinite-volume wired edge density `b ≤ 1` on `ℤᵈ`, then under the box measure wired along the
vertex boundary the number of open edges is at least `(b - ε) |E|` with probability at least `ε`,
for `0 < ε ≤ b`, provided `Λₙ` has an edge (`|E|` is its number of edges). -/
lemma den_openCount_lower_deviation_iv (n : ℕ) {p b : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hb1 : b ≤ 1)
    (hhom : ∀ e ∈ (boxGraph d n).edgeFinset, wiredEdgeDensity d 2 (edgeIncl d n e) p = b)
    {ε : ℝ} (hε : 0 < ε) (hεb : ε ≤ b)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ)) :
    ε ≤ ivd_wiredOpenCountGeProb d n p ((b - ε) * ((boxGraph d n).edgeFinset.card : ℝ)) :=
  ivd_wired_prob_ge_of_mean_ge n hp hp1 hb1 hε hεb hEpos
    (ivd_wiredMeanOpenCount_ge n hp hp1 hhom)

/-! ## C. Average edge densities -/

lemma ivd_freeEdgeDensity_nonneg (n : ℕ) (e : Sym2 (boxVerts d n)) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : 0 ≤ freeEdgeDensity d 2 (edgeIncl d n e) p :=
  ge_of_tendsto (dfi_free_density_eq_limit n e hp hp1)
    (Filter.Eventually.of_forall fun k =>
      adc_edgeMargProb_fkProb_nonneg (boxGraph d (n + k)) hp hp1 (by norm_num) _)

lemma ivd_freeEdgeDensity_le_one (n : ℕ) (e : Sym2 (boxVerts d n)) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : freeEdgeDensity d 2 (edgeIncl d n e) p ≤ 1 :=
  le_of_tendsto (dfi_free_density_eq_limit n e hp hp1)
    (Filter.Eventually.of_forall fun k =>
      adc_edgeMargProb_fkProb_le_one (boxGraph d (n + k)) hp hp1 (by norm_num) _)

lemma ivd_wiredEdgeDensity_le_one (n : ℕ) (e : Sym2 (boxVerts d n)) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1) : wiredEdgeDensity d 2 (edgeIncl d n e) p ≤ 1 :=
  le_of_tendsto (dfi_wired_density_eq_limit n e hp hp1)
    (Filter.Eventually.of_forall fun k =>
      ubd_edgeMargProb_wiredFkProb_le_one (boxGraph d (n + k)) (boxBoundary d (n + k))
        hp hp1 (by norm_num) _)

/-- The average over the edges `e` of the box `Λₙ = [-n, n]ᵈ` of the free infinite-volume `q = 2`
edge density `φ⁰_{p,2}(e open)` on `ℤᵈ`. It is `0` if `Λₙ` has no edge, and `0` unless
`0 < p < 1` (the convention of `freeEdgeDensity`). -/
noncomputable def ivd_freeAvgDensity (d n : ℕ) (p : ℝ) : ℝ :=
  (∑ e ∈ (boxGraph d n).edgeFinset, freeEdgeDensity d 2 (edgeIncl d n e) p)
    / ((boxGraph d n).edgeFinset.card : ℝ)

/-- The average over the edges `e` of the box `Λₙ = [-n, n]ᵈ` of the wired infinite-volume `q = 2`
edge density `φ¹_{p,2}(e open)` on `ℤᵈ`. It is `0` if `Λₙ` has no edge, and `0` unless
`0 < p < 1` (the convention of `wiredEdgeDensity`). -/
noncomputable def ivd_wiredAvgDensity (d n : ℕ) (p : ℝ) : ℝ :=
  (∑ e ∈ (boxGraph d n).edgeFinset, wiredEdgeDensity d 2 (edgeIncl d n e) p)
    / ((boxGraph d n).edgeFinset.card : ℝ)

lemma ivd_freeAvgDensity_nonneg (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    0 ≤ ivd_freeAvgDensity d n p := by
  unfold ivd_freeAvgDensity
  exact div_nonneg (Finset.sum_nonneg fun e _ => ivd_freeEdgeDensity_nonneg n e hp hp1)
    (by positivity)

lemma ivd_freeAvgDensity_le_one (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ)) :
    ivd_freeAvgDensity d n p ≤ 1 := by
  unfold ivd_freeAvgDensity
  rw [div_le_one hEpos]
  calc ∑ e ∈ (boxGraph d n).edgeFinset, freeEdgeDensity d 2 (edgeIncl d n e) p
      ≤ ∑ _e ∈ (boxGraph d n).edgeFinset, (1:ℝ) :=
        Finset.sum_le_sum fun e _ => ivd_freeEdgeDensity_le_one n e hp hp1
    _ = ((boxGraph d n).edgeFinset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

lemma ivd_wiredAvgDensity_le_one (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ)) :
    ivd_wiredAvgDensity d n p ≤ 1 := by
  unfold ivd_wiredAvgDensity
  rw [div_le_one hEpos]
  calc ∑ e ∈ (boxGraph d n).edgeFinset, wiredEdgeDensity d 2 (edgeIncl d n e) p
      ≤ ∑ _e ∈ (boxGraph d n).edgeFinset, (1:ℝ) :=
        Finset.sum_le_sum fun e _ => ivd_wiredEdgeDensity_le_one n e hp hp1
    _ = ((boxGraph d n).edgeFinset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

lemma ivd_freeMeanOpenCount_le_avg (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ)) :
    fkMeanOpenCount (boxGraph d n) p 2
      ≤ ivd_freeAvgDensity d n p * ((boxGraph d n).edgeFinset.card : ℝ) := by
  unfold ivd_freeAvgDensity
  rw [div_mul_cancel₀ _ (ne_of_gt hEpos), fkMeanOpenCount_eq_sum_marginals]
  refine Finset.sum_le_sum fun e he => ?_
  rw [(edgeMargProb_fkProb (boxGraph d n) p 2 e).symm]
  have h1 := dfi_free_per_edge_le n n (le_refl n) e hp hp1
  rwa [bdp_innerEdgeLE_refl n e] at h1

lemma ivd_wiredMeanOpenCount_ge_avg (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ)) :
    ivd_wiredAvgDensity d n p * ((boxGraph d n).edgeFinset.card : ℝ)
      ≤ ∑ ω : ConfigSpace (Sym2 (boxVerts d n)),
          (chOpenCount (boxGraph d n) ω : ℝ)
            * wiredFkProb (boxGraph d n) (boxBoundary d n) p 2 ω := by
  unfold ivd_wiredAvgDensity
  rw [div_mul_cancel₀ _ (ne_of_gt hEpos), ivd_wiredMeanOpenCount_eq_sum_marginals]
  refine Finset.sum_le_sum fun e he => ?_
  have h1 := dfi_wired_per_edge_ge n n (le_refl n) e hp hp1
  rwa [bdp_innerEdgeLE_refl n e] at h1

/-! ## D. Deviation bounds for the average density -/

/-- Under the free `q = 2` box measure on `Λₙ` with `0 < p < 1`, the open-edge count is at most
`(a + ε) |E|` with probability at least `ε`, for `0 < ε ≤ 1 - a`, where `a` is the average free
edge density, provided `Λₙ` has an edge. -/
lemma free_openCount_le_avgDensity_add_prob_ge (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {ε : ℝ} (hε : 0 < ε) (hεa : ε ≤ 1 - ivd_freeAvgDensity d n p)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ)) :
    ε ≤ fkOpenCountLeProb (boxGraph d n) p 2
        ((ivd_freeAvgDensity d n p + ε) * ((boxGraph d n).edgeFinset.card : ℝ)) :=
  ivd_free_prob_ge_of_mean_le n hp hp1 (ivd_freeAvgDensity_nonneg n hp hp1) hε (by linarith)
    hEpos (ivd_freeMeanOpenCount_le_avg n hp hp1 hEpos)

/-- Under the wired `q = 2` box measure on `Λₙ` with `0 < p < 1`, the open-edge count is at least
`(b - ε) |E|` with probability at least `ε`, for `0 < ε ≤ b`, where `b` is the average wired edge
density, provided `Λₙ` has an edge. -/
lemma wired_openCount_ge_avgDensity_sub_prob_ge (n : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p < 1)
    {ε : ℝ} (hε : 0 < ε) (hεb : ε ≤ ivd_wiredAvgDensity d n p)
    (hEpos : 0 < ((boxGraph d n).edgeFinset.card : ℝ)) :
    ε ≤ ivd_wiredOpenCountGeProb d n p
        ((ivd_wiredAvgDensity d n p - ε) * ((boxGraph d n).edgeFinset.card : ℝ)) :=
  ivd_wired_prob_ge_of_mean_ge n hp hp1 (ivd_wiredAvgDensity_le_one n hp hp1 hEpos) hε hεb
    hEpos (ivd_wiredMeanOpenCount_ge_avg n hp hp1 hEpos)

end FK

end StatMech
