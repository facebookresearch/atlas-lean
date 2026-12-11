/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.Measure.Lebesgue.SmithVolterraCantor
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Closed maximizer sets and mass on the trait space

Lebesgue measure of a set in the closure of the trait space is not the measure seen by
trait densities. This distinction matters for strong convergence, but does not rule out
convergence to a measure on the closure in a weaker topology.
-/

@[expose] public section

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace ClonalSelfRenewal

/-- For a closed nowhere-dense nonempty subset `F` of `[0,1]`, remove it from `(0,1)`.
The remaining open bounded trait space has closure `[0,1]`. The specified continuous fitness
is strictly between zero and one there and attains its maximum `3/4` exactly on `F`.
Sources: Busse, Gwiazda and Marciniak-Czochra, *Mass concentration in a nonlocal model
of clonal selection* (2016), Eq. (4) and Assumption 1; construction derived here. -/
theorem boundary_maximizers {F : Set ℝ} (hF : IsClosed F) (hthin : interior F = ∅)
    (hsub : F ⊆ Icc 0 1) (hne : F.Nonempty) :
    let Ω := Ioo 0 1 \ F
    let a := fun x : ℝ => 3 / 4 - (1 / 4) * infDist x F
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ closure Ω = Icc 0 1 ∧ Continuous a ∧
    (∀ x ∈ closure Ω, 0 < a x ∧ a x < 1) ∧
    IsGreatest (a '' closure Ω) (3 / 4) ∧ {x ∈ closure Ω | a x = 3 / 4} = F := by
  dsimp only
  have hcl : closure (Ioo 0 1 \ F) = Icc 0 1 := by
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact (closure_mono sdiff_subset).antisymm (closure_minimal
      ((interior_eq_empty_iff_dense_compl.mp hthin).open_subset_closure_inter isOpen_Ioo)
      isClosed_closure)
  obtain ⟨y, hy⟩ := hne
  have hyI := hsub hy
  refine ⟨isOpen_Ioo.sdiff hF, (Metric.isBounded_Ioo 0 1).subset sdiff_subset,
    hcl, continuous_const.sub (continuous_const.mul (continuous_infDist_pt F)), ?_⟩
  rw [hcl]
  refine ⟨?_, ⟨⟨y, hyI, by simp [infDist_zero_of_mem hy]⟩, ?_⟩, ?_⟩
  · intro x hx
    have h := infDist_le_dist_of_mem (x := x) hy
    rw [Real.dist_eq] at h
    have hd : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hyI.2], by linarith [hx.2, hyI.1]⟩
    constructor <;> linarith [infDist_nonneg (x := x) (s := F)]
  · rintro _ ⟨x, _, rfl⟩
    linarith [infDist_nonneg (x := x) (s := F)]
  · ext x
    constructor
    · rintro ⟨_, hx⟩
      exact (hF.mem_iff_infDist_zero ⟨y, hy⟩).mpr (by linarith)
    · intro hx
      exact ⟨hsub hx, by simp [infDist_zero_of_mem hx]⟩

/-- On a measurable trait space `Ω`, let `u(t)` converge strongly in `L¹(volume.restrict Ω)`
to `g`, which vanishes almost everywhere outside `F`. If `Ω` and `F` are disjoint, the limit
is zero in `L¹` and the integrals of `u(t)` tend to zero. No sign assumption is needed.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Theorem 1(ii) and Corollary 2;
compatibility obstruction derived here using continuity of the integral. -/
theorem zero_mass_of_boundary_support {Ω F : Set ℝ} (hΩ : MeasurableSet Ω)
    (hd : Disjoint Ω F) {u : ℝ → ℝ →₁[volume.restrict Ω] ℝ} {g : ℝ →₁[volume.restrict Ω] ℝ}
    (hu : Tendsto u atTop (𝓝 g)) (hs : ∀ᵐ x ∂volume.restrict Ω, x ∉ F → g x = 0) :
    g = 0 ∧ Tendsto (fun t => ∫ x, u t x ∂volume.restrict Ω) atTop (𝓝 0) := by
  have hg : g = 0 := by
    apply Lp.ext
    filter_upwards [ae_restrict_mem hΩ, hs, Lp.coeFn_zero ℝ 1 (volume.restrict Ω)] with x hx h z
    rw [z]
    exact h (fun hf => disjoint_left.mp hd hx hf)
  refine ⟨hg, ?_⟩
  have ht := (L1.continuous_integral.tendsto g).comp hu
  rw [hg, L1.integral_zero] at ht
  simpa only [Function.comp_def, L1.integral_eq_integral] using ht

/-- With the centered Smith–Volterra–Cantor set removed from `(0,1)`, the maximizers on the
closure have ambient measure `1/2`, yet are disjoint from the open bounded trait space.
For any strongly convergent family of integrable densities whose limit is supported on those
maximizers, its total mass cannot tend to `1/2`, the positive equilibrium value for
`p = d = K = 1` and maximum `3/4`.
Sources: Busse, Gwiazda and Marciniak-Czochra (2016), Eq. (3), Assumption 1(iv), Theorem 1(ii)
and Corollary 2; counterexample to simultaneous conclusions derived here. -/
theorem smithVolterraCantor_counterexample :
    let F := SmithVolterraCantor.carrier
    let Ω := Ioo 0 1 \ F
    let a := fun x : ℝ => 3 / 4 - (1 / 4) * infDist x F
    let M := {x ∈ closure Ω | a x = 3 / 4}
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ closure Ω = Icc 0 1 ∧ Continuous a ∧
    (∀ x ∈ closure Ω, 0 < a x ∧ a x < 1) ∧ IsGreatest (a '' closure Ω) (3 / 4) ∧
    M = F ∧ volume M = ENNReal.ofReal (1 / 2) ∧ 0 < volume M ∧ M ∩ Ω = ∅ ∧
    ∀ (u : ℝ → ℝ →₁[volume.restrict Ω] ℝ) (g : ℝ →₁[volume.restrict Ω] ℝ),
      Tendsto u atTop (𝓝 g) → (∀ᵐ x ∂volume.restrict Ω, x ∉ M → g x = 0) →
      ¬ Tendsto (fun t => ∫ x, u t x ∂volume.restrict Ω) atTop (𝓝 (1 / 2)) := by
  obtain ⟨hc, hsub, hi, hv⟩ := SmithVolterraCantor.carrier_properties
  have hpos : 0 < volume SmithVolterraCantor.carrier := by rw [hv]; positivity
  obtain ⟨ho, hb, hcl, ha, har, hm, he⟩ := boundary_maximizers hc hi hsub
    (nonempty_of_measure_ne_zero hpos.ne')
  dsimp only
  rw [he]
  have hd : Disjoint (Ioo 0 1 \ SmithVolterraCantor.carrier) SmithVolterraCantor.carrier :=
    disjoint_left.mpr fun _ hx hf => hx.2 hf
  refine ⟨ho, hb, hcl, ha, har, hm, rfl, hv, hpos, hd.symm.inter_eq, ?_⟩
  intro u g hu hs hmass
  have hzero := (zero_mass_of_boundary_support ho.measurableSet hd hu hs).2
  have := tendsto_nhds_unique hzero hmass
  norm_num at this

end ClonalSelfRenewal
