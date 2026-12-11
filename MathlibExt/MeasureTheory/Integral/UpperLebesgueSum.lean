/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Upper Lebesgue sums over measurable partitions

A bounded integrand has decreasing measurable simple majorants: subtract simple approximations
to the complementary height from the bound. On a finite measure space their integrals converge
to the integral of the original function. An infinite cell in a finite partition of the natural
numbers explains both failures when one of the hypotheses is omitted.
-/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Upper Lebesgue sum.**
For a measure $\mu$ on $X$, a function $f:X\to[0,\infty]$ and a finite family $P$ of subsets
of $X$, the upper sum is $\sum_{A\in P}\mu(A)\sup_{x\in A} f(x)$. Here $\mu$ evaluates
arbitrary sets by outer measure, the supremum on an empty cell is zero, and $0\cdot\infty=0$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 4(a),
p. 99, https://measure.axler.net/; the exercise uses finite measurable partitions. -/
noncomputable def upperLebesgueSum (μ : Measure X) (f : X → ℝ≥0∞) (P : Finset (Set X)) : ℝ≥0∞ :=
  ∑ s ∈ P, (⨆ x ∈ s, f x) * μ s

/-- **Infimum of upper sums over measurable partitions.**
Given a measure $\mu$ on $X$ and any $f:X\to[0,\infty]$, take the infimum of
$\sum_{A\in P}\mu(A)\sup_{x\in A} f(x)$ over finite collections $P$ of pairwise disjoint
measurable sets whose union is $X$. Empty cells may be used and contribute zero.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 4,
p. 99, https://measure.axler.net/; this definition names the infimum in the exercise. -/
noncomputable def upperPartitionIntegral (μ : Measure X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (P : Finset (Set X)) (_ : ∀ s ∈ P, MeasurableSet s)
      (_ : (P : Set (Set X)).PairwiseDisjoint id) (_ : ⋃ s ∈ P, s = univ), upperLebesgueSum μ f P

/-- **Every upper sum on a finite measurable cover bounds the integral.**
Let $\mu$ be a measure on $X$, let $f:X\to[0,\infty]$, and let $P$ be a finite collection of
measurable sets covering $X$. The lower Lebesgue integral of $f$ is at most its upper sum on
$P$. Neither disjointness of the cells nor measurability of the function is required.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 4(a),
p. 99, https://measure.axler.net/; the inequality for a general finite cover is derived here. -/
theorem lintegral_le_upperLebesgueSum (μ : Measure X) (f : X → ℝ≥0∞) {P : Finset (Set X)}
    (hm : ∀ s ∈ P, MeasurableSet s) (hc : ⋃ s ∈ P, s = univ) :
    ∫⁻ x, f x ∂μ ≤ upperLebesgueSum μ f P := by
  classical
  let c (s : Set X) := ⨆ x ∈ s, f x
  calc
    _ ≤ ∫⁻ x, (∑ s ∈ P, s.indicator (fun _ ↦ c s) x) ∂μ := by
      apply lintegral_mono
      intro x
      obtain ⟨s, hs, hx⟩ := mem_iUnion₂.mp (hc ▸ mem_univ x : x ∈ ⋃ s ∈ P, s)
      apply le_trans _ (Finset.single_le_sum (f := fun s : Set X ↦ s.indicator (fun _ ↦ c s) x)
        (fun _ _ ↦ zero_le) hs)
      rw [indicator_of_mem hx]
      exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    _ = _ := by
      rw [lintegral_finsetSum P (fun s hs ↦ measurable_const.indicator (hm s hs))]
      exact Finset.sum_congr rfl fun s hs ↦ lintegral_indicator_const (hm s hs) _

private lemma upper_le_simple (μ : Measure X) (f : X → ℝ≥0∞) (g : SimpleFunc X ℝ≥0∞)
    (hle : ∀ x, f x ≤ g x) : upperPartitionIntegral μ f ≤ ∫⁻ x, g x ∂μ := by
  classical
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
  calc
    upperPartitionIntegral μ f ≤ upperLebesgueSum μ f P :=
      iInf_le_of_le P (iInf_le_of_le hm (iInf_le_of_le hd (iInf_le_of_le hcov le_rfl)))
    _ ≤ g.lintegral μ := by
      rw [SimpleFunc.lintegral, upperLebesgueSum, Finset.sum_image]
      · apply Finset.sum_le_sum
        intro v _
        apply mul_le_mul_of_nonneg_right _ zero_le
        exact iSup_le fun x ↦ iSup_le fun (hx : g x = v) ↦ (hle x).trans_eq hx
      · intro v hv w _ he
        obtain ⟨x, hx⟩ := SimpleFunc.mem_range.mp hv
        exact hx.symm.trans (show x ∈ F w from he ▸ (show x ∈ F v from hx))
    _ = _ := (g.lintegral_eq_lintegral μ).symm

/-- **Upper partition formula for bounded nonnegative measurable functions.**
Let $(X,\mathcal S,\mu)$ be a finite measure space and let $f:X\to[0,\infty]$ be measurable.
If $f(x)\le C$ for all $x$ for some finite $C$, then $\int f\,d\mu$ equals the infimum of
$\sum_{A\in P}\mu(A)\sup_{x\in A}f(x)$ over finite measurable partitions $P$ of $X$.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 4(a),
p. 99, https://measure.axler.net/. -/
theorem lintegral_eq_upperPartitionIntegral (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ≥0∞}
    (hf : Measurable f) (C : ℝ≥0) (hb : ∀ x, f x ≤ C) :
    (∫⁻ x, f x ∂μ) = upperPartitionIntegral μ f := by
  apply le_antisymm
  · exact le_iInf fun _ ↦ le_iInf fun hm ↦ le_iInf fun _ ↦ le_iInf fun hc ↦
      lintegral_le_upperLebesgueSum μ f hm hc
  · let h (x : X) := (C : ℝ≥0∞) - f x
    have mh : Measurable h := measurable_const.sub hf
    let g (n : ℕ) := (SimpleFunc.eapprox h n).map (fun y ↦ (C : ℝ≥0∞) - y)
    have hinf (x : X) : (⨅ n, g n x) = f x := by
      change (⨅ n, (C : ℝ≥0∞) - SimpleFunc.eapprox h n x) = f x
      rw [← ENNReal.sub_iSup ENNReal.coe_ne_top, SimpleFunc.iSup_eapprox_apply mh]
      exact ENNReal.sub_sub_cancel ENNReal.coe_ne_top (hb x)
    have hanti : Antitone (fun n ↦ (g n : X → ℝ≥0∞)) := fun _ _ hij x ↦
      tsub_le_tsub_left (SimpleFunc.monotone_eapprox h hij x) _
    have hCint : (∫⁻ _ : X, (C : ℝ≥0∞) ∂μ) ≠ ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top μ univ)
    have hleC (x : X) : g 0 x ≤ (C : ℝ≥0∞) := by
      change (C : ℝ≥0∞) - SimpleFunc.eapprox h 0 x ≤ C
      exact tsub_le_self
    have hfin := ne_top_of_le_ne_top hCint (lintegral_mono hleC)
    calc
      _ ≤ ⨅ n, ∫⁻ x, g n x ∂μ := le_iInf fun n ↦ upper_le_simple μ f (g n) (fun x ↦
        (hinf x).symm.trans_le (iInf_le _ n))
      _ = ∫⁻ x, ⨅ n, g n x ∂μ := (lintegral_iInf (fun n ↦ (g n).measurable) hanti hfin).symm
      _ = _ := lintegral_congr fun x ↦ hinf x

private lemma infinite_cell {P : Finset (Set ℕ)} (hc : ⋃ s ∈ P, s = univ) :
    ∃ s ∈ P, s.Infinite := by
  by_contra! h
  have hfin := P.finite_toSet.biUnion (fun s hs ↦ h s hs)
  exact Set.infinite_univ (hc ▸ hfin)

private lemma upper_top_of_infinite_cell (μ : Measure ℕ) (f : ℕ → ℝ≥0∞)
    (h : ∀ s : Set ℕ, s.Infinite → (⨆ n ∈ s, f n) * μ s = ∞) :
    upperPartitionIntegral μ f = ∞ := by
  apply top_unique
  refine le_iInf fun P ↦ le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hc ↦ ?_
  obtain ⟨s, hs, hinf⟩ := infinite_cell hc
  calc
    ∞ = (⨆ n ∈ s, f n) * μ s := (h s hinf).symm
    _ ≤ upperLebesgueSum μ f P := Finset.single_le_sum
      (f := fun t : Set ℕ ↦ (⨆ n ∈ t, f n) * μ t) (fun _ _ ↦ zero_le) hs

private lemma sup_nat_add_one {s : Set ℕ} (hs : s.Infinite) :
    (⨆ n ∈ s, ((n : ℝ≥0∞) + 1)) = ∞ := by
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun n ↦ ?_
  obtain ⟨k, hk, hnk⟩ := hs.exists_gt n
  calc
    (n : ℝ≥0∞) ≤ k := by exact_mod_cast hnk.le
    _ ≤ (k : ℝ≥0∞) + 1 := le_self_add
    _ ≤ _ := le_iSup_of_le k (le_iSup (fun _ : k ∈ s ↦ (k : ℝ≥0∞) + 1) hk)

/-- **Integrability cannot replace boundedness in the finite-measure upper partition formula.**
There is a finite measure $\mu$ on the natural numbers with their power-set σ-algebra and
an unbounded nonnegative measurable function $f$ with finite values such that $\int f\,d\mu=2$,
but the infimum of its upper sums over all finite measurable partitions is infinite.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 4(b),
p. 99, https://measure.axler.net/; the source asks for failure without boundedness. The
weighted counting example and its integral are derived here. -/
theorem exists_finite_measure_upperPartitionIntegral_top :
    ∃ (μ : Measure ℕ) (f : ℕ → ℝ≥0∞), IsFiniteMeasure μ ∧ Measurable f ∧
      (∀ n, f n ≠ ∞) ∧ (⨆ n, f n) = ∞ ∧ (∫⁻ n, f n ∂μ) = 2 ∧ upperPartitionIntegral μ f = ∞ := by
  let f (n : ℕ) := (n : ℝ≥0∞) + 1
  let w (n : ℕ) := (2⁻¹ : ℝ≥0∞) ^ n / f n
  let μ := Measure.sum (fun n ↦ w n • Measure.dirac n)
  have hf₀ (n : ℕ) : f n ≠ 0 := by simp [f]
  have hft (n : ℕ) : f n ≠ ∞ := by simp [f]
  have hInt : ∫⁻ n, f n ∂μ = 2 := calc
    _ = ∑' n, w n * f n := by
      simp [μ, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac]
    _ = ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n := tsum_congr fun n ↦ ENNReal.div_mul_cancel (hf₀ n) (hft n)
    _ = _ := ENNReal.tsum_geometric_two
  have hm : IsFiniteMeasure μ := by
    constructor
    calc
      μ univ = ∫⁻ _ : ℕ, 1 ∂μ := by simp
      _ ≤ ∫⁻ n, f n ∂μ := lintegral_mono fun _ ↦ le_add_self
      _ = 2 := hInt
      _ < ∞ := by norm_num
  refine ⟨μ, f, hm, Measurable.of_discrete, hft, ?_, hInt, ?_⟩
  · simpa [f] using sup_nat_add_one (s := univ) Set.infinite_univ
  · apply upper_top_of_infinite_cell
    intro s hs
    have hsup : (⨆ n ∈ s, f n) = ∞ := sup_nat_add_one hs
    obtain ⟨n, hn⟩ := hs.nonempty
    have hpoint : μ {n} = w n := Measure.sum_smul_dirac_singleton
    have hpos : 0 < w n := ENNReal.div_pos (ENNReal.pow_pos (by simp) n).ne' (hft n)
    have hμs := hpos.trans_le (hpoint.symm.trans_le (measure_mono (singleton_subset_iff.mpr hn)))
    rw [hsup, ENNReal.top_mul hμs.ne']

/-- **Without finite total measure a bounded integrand can have infinite upper sums.**
Let $\mu$ be counting measure on the natural numbers. It has infinite total mass, and there is
a measurable $f$ with $0<f(n)\le 1$ for all $n$ and $\int f\,d\mu=2$ such that the infimum
of its upper sums over finite measurable partitions is infinite.

Source: Sheldon Axler, *Measure, Integration & Real Analysis*, GTM 282, §3B, Exercise 4(c),
p. 99, https://measure.axler.net/; the source asks for failure without finite total measure.
The geometric sequence with counting measure is derived here. -/
theorem exists_bounded_upperPartitionIntegral_count_top :
    Measure.count (univ : Set ℕ) = ∞ ∧ ∃ f : ℕ → ℝ≥0∞, Measurable f ∧
      (∀ n, 0 < f n ∧ f n ≤ 1) ∧ (∫⁻ n, f n ∂Measure.count) = 2 ∧
      upperPartitionIntegral Measure.count f = ∞ := by
  let f (n : ℕ) := (2⁻¹ : ℝ≥0∞) ^ n
  have hf (n : ℕ) : 0 < f n := ENNReal.pow_pos (by simp) n
  refine ⟨Measure.count_apply_infinite Set.infinite_univ, f, Measurable.of_discrete,
    fun n ↦ ⟨hf n, pow_le_one₀ zero_le (by norm_num)⟩, ?_, ?_⟩
  · rw [lintegral_count]
    exact ENNReal.tsum_geometric_two
  · apply upper_top_of_infinite_cell
    intro s hs
    obtain ⟨n, hn⟩ := hs.nonempty
    have hpos := (hf n).trans_le (le_iSup_of_le n (le_iSup_of_le hn le_rfl) : f n ≤ ⨆ k ∈ s, f k)
    rw [Measure.count_apply_infinite hs, ENNReal.mul_top hpos.ne']

end MeasureTheory
