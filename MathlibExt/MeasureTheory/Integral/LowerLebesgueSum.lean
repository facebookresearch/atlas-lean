/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Lower Lebesgue sums over finite measurable partitions

A partition gives a step function bounded by the integrand: on each cell use the infimum
there. Conversely the fibers of a measurable simple minorant give a partition whose lower
sum dominates its integral, even if the original function is not measurable.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- **Lower Lebesgue sum on finite cells.** For a measure $\mu$, a function
$f:X\to[0,\infty]$, and a finite collection $P$ of subsets of $X$, the lower sum is
$\sum_{A\in P}(\inf_{x\in A}f(x))\,\mu(A)$. An empty cell has infimum $\infty$ and contributes
zero. For a cell not assumed measurable, $\mu(A)$ denotes its outer measure.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, Definitions
3.1–3.2, p. 74, https://measure.axler.net/; the formula without the source's measurability
and partition conditions is used here. -/
noncomputable def lowerLebesgueSum (μ : Measure X) (f : X → ℝ≥0∞) (P : Finset (Set X)) : ℝ≥0∞ :=
  ∑ s ∈ P, (⨅ x ∈ s, f x) * μ s

/-- **Integral of weighted indicators without a disjointness condition.** On a measure space
$X$, let $E_i$ be measurable for every $i$ in a finite index set $J$ and let $c_i\in[0,\infty]$.
The integral of $\sum_{i\in J} c_i\mathbf 1_{E_i}$ is $\sum_{i\in J}c_i\mu(E_i)$, with zero
times infinity taken as zero.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, result 3.15,
p. 80, https://measure.axler.net/. -/
theorem lintegral_sum_indicator_const {ι : Type*} (J : Finset ι) (E : ι → Set X)
    (c : ι → ℝ≥0∞) (hm : ∀ i ∈ J, MeasurableSet (E i)) :
    ∫⁻ x, (∑ i ∈ J, (E i).indicator (fun _ ↦ c i) x) ∂μ = ∑ i ∈ J, c i * μ (E i) := by
  rw [lintegral_finsetSum J (fun i hi ↦ measurable_const.indicator (hm i hi))]
  exact Finset.sum_congr rfl fun i hi ↦ lintegral_indicator_const (hm i hi) _

private noncomputable abbrev step (f : X → ℝ≥0∞) (P : Finset (Set X)) (x : X) :=
  ∑ s ∈ P, s.indicator (fun _ ↦ ⨅ y ∈ s, f y) x

private lemma lintegral_step (f : X → ℝ≥0∞) {P : Finset (Set X)}
    (hm : ∀ s ∈ P, MeasurableSet s) : ∫⁻ x, step f P x ∂μ = lowerLebesgueSum μ f P :=
  lintegral_sum_indicator_const P (fun s ↦ s) (fun s ↦ ⨅ x ∈ s, f x) hm

omit [MeasurableSpace X] in
private lemma step_eq {P : Finset (Set X)} {s : Set X} {x : X} (f : X → ℝ≥0∞)
    (hd : (P : Set (Set X)).PairwiseDisjoint id) (hs : s ∈ P) (hx : x ∈ s) :
    step f P x = ⨅ y ∈ s, f y := by
  classical
  rw [step, Finset.sum_eq_single_of_mem s hs, indicator_of_mem hx]
  rintro t ht hne
  exact indicator_of_notMem (fun h ↦ Set.disjoint_left.mp (hd ht hs hne) h hx) _

/-- **A disjoint lower sum bounds the lower integral from below.** For $f:X\to[0,\infty]$ on
a measure space and a finite collection $P$ of pairwise disjoint measurable cells, its lower
sum is at most $\int_X f\,d\mu$, interpreted as the lower Lebesgue integral. The cells need
not cover $X$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, 3.2–3.3,
p. 74, https://measure.axler.net/; the bound for arbitrary integrands and partial covers
is derived here. -/
theorem lowerLebesgueSum_le_lintegral (f : X → ℝ≥0∞) {P : Finset (Set X)}
    (hm : ∀ s ∈ P, MeasurableSet s) (hd : (P : Set (Set X)).PairwiseDisjoint id) :
    lowerLebesgueSum μ f P ≤ ∫⁻ x, f x ∂μ := by
  rw [← lintegral_step f hm]
  apply lintegral_mono
  intro x
  change step f P x ≤ f x
  by_cases hx : ∃ s ∈ P, x ∈ s
  · obtain ⟨s, hs, hxs⟩ := hx
    exact (step_eq f hd hs hxs).trans_le (iInf_le_of_le x (iInf_le _ hxs))
  · push Not at hx
    exact (Finset.sum_eq_zero fun s hs ↦ indicator_of_notMem (hx s hs) _).trans_le zero_le

/-- **Refinement increases the lower sum.** Let $P$ and $Q$ be finite partitions of a measure
space $X$ into disjoint measurable cells. If each cell of $Q$ lies in a cell of $P$, the
lower sum for $P$ is at most the lower sum for $Q$ for every $f:X\to[0,\infty]$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, Exercise 6,
p. 85, https://measure.axler.net/; the result for an arbitrary integrand is derived here. -/
theorem lowerLebesgueSum_mono_refinement (f : X → ℝ≥0∞) {P Q : Finset (Set X)}
    (hP : ∀ s ∈ P, MeasurableSet s) (dP : (P : Set (Set X)).PairwiseDisjoint id)
    (hQ : ∀ s ∈ Q, MeasurableSet s) (dQ : (Q : Set (Set X)).PairwiseDisjoint id)
    (cov : ⋃ s ∈ Q, s = univ) (href : ∀ t ∈ Q, ∃ s ∈ P, t ⊆ s) :
    lowerLebesgueSum μ f P ≤ lowerLebesgueSum μ f Q := by
  rw [← lintegral_step f hP, ← lintegral_step f hQ]
  apply lintegral_mono
  intro x
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp (cov ▸ mem_univ x : x ∈ ⋃ t ∈ Q, t)
  obtain ⟨s, hs, hts⟩ := href t ht
  change step f P x ≤ step f Q x
  rw [step_eq f dP hs (hts hxt), step_eq f dQ ht hxt]
  exact le_iInf fun y ↦ le_iInf fun hy ↦ iInf_le_of_le y (iInf_le _ (hts hy))

/-- **Partition formula for the lower Lebesgue integral.** For a measure $\mu$ and arbitrary
$f:X\to[0,\infty]$, the lower Lebesgue integral equals the supremum of the lower sums over
finite collections of pairwise disjoint measurable sets covering $X$. Empty cells are allowed.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3A, Definitions
3.2–3.3, p. 74, https://measure.axler.net/; the identification with the lower integral,
including the case of a nonmeasurable integrand, is derived here. -/
theorem lintegral_eq_iSup_lowerLebesgueSum (μ : Measure X) (f : X → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ = ⨆ (P : Finset (Set X)) (_ : ∀ s ∈ P, MeasurableSet s)
      (_ : (P : Set (Set X)).PairwiseDisjoint id) (_ : ⋃ s ∈ P, s = univ),
      lowerLebesgueSum μ f P := by
  classical
  apply le_antisymm
  · rw [lintegral_def]
    refine iSup_le fun g ↦ iSup_le fun hgf ↦ ?_
    let F (v : ℝ≥0∞) := (g : X → ℝ≥0∞) ⁻¹' {v}
    let P := g.range.image F
    have hm : ∀ s ∈ P, MeasurableSet s := by
      rintro s hs
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
      exact g.measurableSet_fiber v
    have hd : (P : Set (Set X)).PairwiseDisjoint id := by
      intro s hs t ht hst
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ht
      apply Set.disjoint_left.mpr
      rintro x (hx : g x = v) (hx' : g x = w)
      exact hst (congrArg F (hx.symm.trans hx'))
    have hcov : ⋃ s ∈ P, s = univ := eq_univ_of_forall fun x ↦ mem_iUnion₂.mpr
      ⟨F (g x), Finset.mem_image_of_mem F (g.mem_range_self x), rfl⟩
    apply le_trans _ (le_iSup_of_le P (le_iSup_of_le hm (le_iSup_of_le hd (le_iSup _ hcov))))
    rw [SimpleFunc.lintegral, lowerLebesgueSum, Finset.sum_image]
    · apply Finset.sum_le_sum
      intro v hv
      gcongr
      exact le_iInf fun x ↦ le_iInf fun (hx : g x = v) ↦ hx ▸ hgf x
    · intro v hv w _ hEq
      obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp hv
      exact hx.symm.trans (show x ∈ F w from hEq ▸ (show x ∈ F v from hx))
  · exact iSup_le fun P ↦ iSup_le fun hm ↦ iSup_le fun hd ↦ iSup_le fun _ ↦
      lowerLebesgueSum_le_lintegral f hm hd

end MeasureTheory
