/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Data.Set.SymmDiff

/-!
# Limits in measure of indicator functions

Two indicators differ by one precisely on the symmetric difference of their sets. A subsequence
converging almost everywhere detects the two possible values of any limit in measure, even when
the ambient measure is infinite.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology symmDiff

namespace MeasureTheory

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "χ" => (fun S ↦ Set.indicator S (fun _ ↦ (1 : ℝ)))

omit [MeasurableSpace X] in
private lemma indicator_bad_set {S T : Set X} {ε : ℝ} (hε : 0 < ε) :
    {x | ε ≤ dist (χ S x) (χ T x)} = if ε ≤ 1 then S ∆ T else ∅ := by
  classical
  ext x
  by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;> by_cases h₁ : ε ≤ 1 <;>
    simp [hx, hy, h₁, hε.not_ge, mem_symmDiff, Real.dist_eq]

/-- **Convergence of indicators in measure is detected by symmetric differences.**
For a measure $\mu$, sets $A_i,A$, and a filter on the index set, the real indicators of
$A_i$ converge in measure to the indicator of $A$ exactly when $\mu(A_i\mathbin\triangle A)$
tends to zero along that filter. The set measures here are outer measures, so no measurability
of the sets is required.

Source: derived here. The question about measurable representatives of indicator limits is
posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0,
§10.2, Exercise 10.4, p. 87, https://bass.math.uconn.edu/. -/
theorem tendstoInMeasure_indicator_one_iff_symmDiff {S : ι → Set X} {T : Set X} {l : Filter ι} :
    TendstoInMeasure μ (fun i ↦ χ (S i)) l (χ T) ↔ Tendsto (fun i ↦ μ (S i ∆ T)) l (𝓝 0) := by
  rw [tendstoInMeasure_iff_dist]
  constructor
  · intro h
    simpa only [indicator_bad_set one_pos, ite_eq_left le_rfl] using h 1 one_pos
  · intro h ε hε
    simp_rw [indicator_bad_set hε]
    by_cases h₁ : ε ≤ 1
    · simpa only [ite_eq_left h₁] using h
    · simpa only [ite_eq_right h₁, measure_empty] using
        (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ≥0∞)) l (𝓝 0))

/-- **A limit in measure of finite-mass indicators has a finite-mass representative.**
On a measure space $(X,\mathcal A,\mu)$ let $A_n$ be measurable sets of finite mass. If their
real indicators converge in measure to $g:X\to\mathbb R$, some measurable $A$ of finite mass
has $g=1_A$ almost everywhere and $\mu(A_n\mathbin\triangle A)\to0$. No measurability of the
chosen representative $g$ is assumed.

Source: the measurable-indicator conclusion is posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §10.2, Exercise 10.4, p. 87,
https://bass.math.uconn.edu/. The finite mass of the chosen set, the symmetric-difference
conclusion and the formulation for arbitrary representatives are derived here. -/
theorem exists_finite_measure_indicator_limit {S : ℕ → Set X} {g : X → ℝ}
    (hm : ∀ n, MeasurableSet (S n)) (hfin : ∀ n, μ (S n) ≠ ∞)
    (h : TendstoInMeasure μ (fun n ↦ χ (S n)) atTop g) :
    ∃ A : Set X, MeasurableSet A ∧ μ A ≠ ∞ ∧ g =ᵐ[μ] χ A ∧
      Tendsto (fun n ↦ μ (S n ∆ A)) atTop (𝓝 0) := by
  have hg := h.aemeasurable (fun n ↦ (measurable_const.indicator (hm n)).aemeasurable)
  let G := hg.mk g
  let A := G ⁻¹' {1}
  have hA : MeasurableSet A := hg.measurable_mk (measurableSet_singleton 1)
  obtain ⟨u, _, hu⟩ := h.exists_seq_tendsto_ae
  have hz : g =ᵐ[μ] χ A := by
    filter_upwards [hg.ae_eq_mk, hu] with x hx hux
    have hclosed : IsClosed ({0, 1} : Set ℝ) := ((finite_singleton (1 : ℝ)).insert 0).isClosed
    change g x = G x at hx
    have h01 : g x ∈ ({0, 1} : Set ℝ) := hclosed.mem_of_tendsto hux (Eventually.of_forall fun n ↦ by
      by_cases hs : x ∈ S (u n) <;> simp [hs])
    rcases h01 with h0 | h1
    · have hnot : x ∉ A := by change G x ≠ 1; rw [← hx, h0]; norm_num
      simp [h0, hnot]
    · have hone : g x = 1 := h1
      have hmem : x ∈ A := hx.symm.trans hone
      simp [hmem, hone]
  have hdiff := tendstoInMeasure_indicator_one_iff_symmDiff.mp (h.congr_right hz)
  obtain ⟨n, hn⟩ := (hdiff.eventually_lt_const (by simp : (0 : ℝ≥0∞) < 1)).exists
  have hsub : A ⊆ S n ∪ (S n ∆ A) := by
    intro x hx
    by_cases hxs : x ∈ S n
    · exact Or.inl hxs
    · exact Or.inr (mem_symmDiff.mpr (Or.inr ⟨hx, hxs⟩))
  have hAfinite : μ A ≠ ∞ := ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨(hfin n).lt_top, hn.trans ENNReal.one_lt_top⟩) |>.ne
  exact ⟨A, hA, hAfinite, hz, hdiff⟩

/-- **A real limit in measure of indicators is an indicator almost everywhere.**
Let $A_n$ be measurable subsets of a measure space with $\mu(A_n)<\infty$ for each $n$.
If the real indicators $1_{A_n}$ converge in measure to a measurable real function $g$, there
is a measurable set $A$ such that $g=1_A$ almost everywhere. Convergence is tested by strict
positive error thresholds.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*,
version 5.0, §10.2, Exercise 10.4, p. 87, with Definition 10.1, §10.1, p. 83,
https://bass.math.uconn.edu/. -/
theorem exists_indicator_of_strict_level_convergence {S : ℕ → Set X} {g : X → ℝ}
    (hm : ∀ n, MeasurableSet (S n)) (hfin : ∀ n, μ (S n) ≠ ∞) (hg : Measurable g)
    (h : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ μ {x | a < |χ (S n) x - g x|}) atTop (𝓝 0)) :
    ∃ A : Set X, MeasurableSet A ∧ g =ᵐ[μ] χ A := by
  have hi : TendstoInMeasure μ (fun n ↦ χ (S n)) atTop g := by
    apply tendstoInMeasure_iff_dist.mpr
    intro ε hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h _ (half_pos hε))
      (fun _ ↦ zero_le) (fun n ↦ measure_mono ?_)
    intro x hx
    exact (half_lt_self hε).trans_le (by simpa only [mem_ofPred_eq, Real.dist_eq] using hx)
  obtain ⟨A, _, _, he, _⟩ := exists_finite_measure_indicator_limit hm hfin hi
  refine ⟨g ⁻¹' {1}, hg (measurableSet_singleton _), ?_⟩
  filter_upwards [he] with x hx
  by_cases ha : x ∈ A
  · have hone : g x = 1 := by simpa [ha] using hx
    simp [hone]
  · have hzero : g x = 0 := by simpa [ha] using hx
    simp [hzero]

end MeasureTheory
