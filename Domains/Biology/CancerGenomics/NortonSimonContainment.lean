/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tumor containment for sensitive–resistant models

A tumor has `N` cells, `R` of them fully resistant to treatment, and is treated at level `L`.
Its total size and resistant population evolve as `dN/dt = f_N(N, R, L)` and
`dR/dt = f_R(N, R)`, from `N(0) = N₀` and `R(0) = R₀`, with a treatment level in `[0, L_max]`.
On the region `R₀ ≤ R ≤ N` (and `0 ≤ L ≤ L_max` for `f_N`) the growth rates satisfy: `f_N` is
non-increasing in `L` and positive at `L = 0`, `f_R` is positive and non-increasing in `N`, and
`f_N` and `f_R` are `C¹` on open sets containing these regions. Solutions are continuous on
`[0, ∞)`, have the right derivatives given by the equations at every `t ≥ 0`, and keep
`R(t) < N(t)`. No monotonicity of the sensitive growth rate in `R` is assumed.

Containment at a tolerable size `N_tol` does not treat while `N < N_tol`, treats at `L_max` while
`N > N_tol`, and at `N = N_tol` uses a dose in `[0, L_max]` with `f_N = 0` when one exists and
`L_max` otherwise. An alternative treatment is any treatment at `L_max` whenever `N > N_tol`.

Comparing two treatments started from the same resistant population `R₀`, the main tool is the
comparison of tumor sizes at equal resistant populations: if the first tumor starts at least as
large, and the first treatment is no stronger than the second whenever the first tumor is the
smaller one at the moment both resistant populations equal the same value, then at equal
resistant populations the first tumor is at least as large and, at every time, it has at most as
many resistant cells.

## Main results

All results assume the hypotheses on the growth rates.

* `clock_comparison`: for two solutions with `N₂(0) ≤ N₁(0)` whose treatments satisfy
  `L₁(t₁) ≤ L₂(t₂)` whenever `t₁, t₂ ≥ 0`, `R₁(t₁) = R₂(t₂)` and `N₁(t₁) < N₂(t₂)`, the
  inequality `N₂(t₂) ≤ N₁(t₁)` holds whenever `R₁(t₁) = R₂(t₂)`, and `R₁(t) ≤ R₂(t)` for all
  `t ≥ 0`.
* `resistant_le_of_dose_le`: for two solutions from the same initial size with
  `L₁(t) ≤ L̄ ≤ L₂(t)` for all `t ≥ 0`, `R₁(t) ≤ R₂(t)` for all `t ≥ 0`.
* `resistant_le_of_const_dose_le` and `resistant_delayed_le`: from the same initial size, a
  constant dose `c₁` gives at most the resistant population of a constant dose `c₂ ≥ c₁`, and a
  dose `c` started once the tumor first reaches a size `Nstart` gives at most the resistant
  population of the constant dose `c`.
* `resistant_containment_chain`: from the same initial size, no treatment, containment at
  `N_tol`, any treatment at `L_max` whenever `N > N_tol`, and the constant treatment `L_max` give
  resistant populations `R_noTreat(t) ≤ R_Cont(t) ≤ R_alt(t) ≤ R_MTD(t)` for all `t ≥ 0`.

## References

* F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models", arXiv:2211.17041
  (2022): Section 2 (Model 4 and the treatments), Propositions 1–4, Lemmas 10–11. Published
  version: "Tumor containment: a more general mathematical analysis", *Journal of Mathematical
  Biology* 88 (2024), no. 4, 41; the locators cite the preprint numbering.
-/

@[expose] public section

open Filter Set Topology

namespace Domains.Biology.CancerGenomics.NortonSimonContainment

/-- **Sensitive–resistant tumor model in total-size coordinates.** The model consists of the
absolute growth rate `fN N R L` of the total tumor size `N` of a tumor with `R` resistant cells
under treatment level `L`, the absolute growth rate `fR N R` of its resistant cells, the initial
resistant population `R₀`, and the maximal tolerated dose `Lmax`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Section 2, Model 4. -/
structure Model where
  /-- The absolute growth rate `f_N(N, R, L)` of the total tumor size. -/
  fN : ℝ → ℝ → ℝ → ℝ
  /-- The absolute growth rate `f_R(N, R)` of the resistant population. -/
  fR : ℝ → ℝ → ℝ
  /-- The initial resistant population `R₀`. -/
  R₀ : ℝ
  /-- The maximal tolerated dose `L_max`. -/
  Lmax : ℝ

namespace Model

variable {M : Model}

/-- **Hypotheses on the growth rates.** The dose bound satisfies `0 ≤ Lmax`; for
`R₀ ≤ R ≤ N` and `0 ≤ L ≤ L' ≤ Lmax`, `fN N R L' ≤ fN N R L` and `0 < fN N R 0`; for
`R₀ ≤ R ≤ N ≤ N'`, `0 < fR N R` and `fR N' R ≤ fR N R`; the map `(N, R, L) ↦ fN N R L` is `C¹`
on an open set containing `{R₀ ≤ R ≤ N, 0 ≤ L ≤ Lmax}`, and `(N, R) ↦ fR N R` is `C¹` on an
open set containing `{R₀ ≤ R ≤ N}`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Section 2, assumptions on Model 4. -/
structure Hypotheses (M : Model) : Prop where
  /-- `0 ≤ Lmax`. -/
  Lmax_nonneg : 0 ≤ M.Lmax
  /-- `fN N R L' ≤ fN N R L` for `R₀ ≤ R ≤ N` and `0 ≤ L ≤ L' ≤ Lmax`. -/
  fN_antitone : ∀ N R L L', M.R₀ ≤ R → R ≤ N → 0 ≤ L → L ≤ L' → L' ≤ M.Lmax →
    M.fN N R L' ≤ M.fN N R L
  /-- `0 < fN N R 0` for `R₀ ≤ R ≤ N`. -/
  fN_pos_zero : ∀ N R, M.R₀ ≤ R → R ≤ N → 0 < M.fN N R 0
  /-- `0 < fR N R` for `R₀ ≤ R ≤ N`. -/
  fR_pos : ∀ N R, M.R₀ ≤ R → R ≤ N → 0 < M.fR N R
  /-- `fR N' R ≤ fR N R` for `R₀ ≤ R ≤ N ≤ N'`. -/
  fR_antitone : ∀ N N' R, M.R₀ ≤ R → R ≤ N → N ≤ N' → M.fR N' R ≤ M.fR N R
  /-- `(N, R, L) ↦ fN N R L` is `C¹` on an open set containing `{R₀ ≤ R ≤ N, 0 ≤ L ≤ Lmax}`. -/
  fN_contDiff : ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧
    {p | M.R₀ ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ M.Lmax} ⊆ U ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ => M.fN p.1 p.2.1 p.2.2) U
  /-- `(N, R) ↦ fR N R` is `C¹` on an open set containing `{R₀ ≤ R ≤ N}`. -/
  fR_contDiff : ∃ V : Set (ℝ × ℝ), IsOpen V ∧ {p | M.R₀ ≤ p.2 ∧ p.2 ≤ p.1} ⊆ V ∧
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => M.fR p.1 p.2) V

/-- **Solution under a treatment.** The functions `N` and `R` solve the model from
`N(0) = N₀`, `R(0) = R₀` under the treatment `L`: `L t ∈ [0, Lmax]` for `t ≥ 0`, `N` and `R` are
continuous on `[0, ∞)`, at every `t ≥ 0` they have right derivatives `fN (N t) (R t) (L t)` and
`fR (N t) (R t)`, and `R t < N t` for `t ≥ 0`; values at negative times are unconstrained.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Section 2, Model 4. -/
structure IsSolution (M : Model) (N₀ : ℝ) (L N R : ℝ → ℝ) : Prop where
  /-- `N 0 = N₀`. -/
  N_zero : N 0 = N₀
  /-- `R 0 = R₀`. -/
  R_zero : R 0 = M.R₀
  /-- `L t ∈ [0, Lmax]` for `t ≥ 0`. -/
  dose_mem : ∀ t, 0 ≤ t → L t ∈ Icc 0 M.Lmax
  /-- `N` is continuous on `[0, ∞)`. -/
  continuousOn_N : ContinuousOn N (Ici 0)
  /-- `R` is continuous on `[0, ∞)`. -/
  continuousOn_R : ContinuousOn R (Ici 0)
  /-- `N` has right derivative `fN (N t) (R t) (L t)` at every `t ≥ 0`. -/
  hasDerivWithinAt_N : ∀ t, 0 ≤ t → HasDerivWithinAt N (M.fN (N t) (R t) (L t)) (Ici t) t
  /-- `R` has right derivative `fR (N t) (R t)` at every `t ≥ 0`. -/
  hasDerivWithinAt_R : ∀ t, 0 ≤ t → HasDerivWithinAt R (M.fR (N t) (R t)) (Ici t) t
  /-- `R t < N t` for `t ≥ 0`. -/
  R_lt_N : ∀ t, 0 ≤ t → R t < N t

/-- **Alternative treatment.** The treatment `L` applied to a tumor of size `N` treats at the
maximal tolerated dose whenever the size exceeds `Ntol`: `L t = Lmax` for `t ≥ 0` with
`Ntol < N t`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Section 2, "alternative treatment". -/
def IsAlternative (M : Model) (Ntol : ℝ) (L N : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → Ntol < N t → L t = M.Lmax

/-- **Containment at the tolerable size.** For every `t ≥ 0`: `L t = 0` if `N t < Ntol`;
`L t = Lmax` if `Ntol < N t`; if `N t = Ntol` and some dose `ℓ ∈ [0, Lmax]` has
`fN Ntol (R t) ℓ = 0`, then `fN Ntol (R t) (L t) = 0`; and if `N t = Ntol` and no such dose
exists, then `L t = Lmax`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Section 2, "Containment at `N_tol`". -/
def IsContainment (M : Model) (Ntol : ℝ) (L N R : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → (N t < Ntol → L t = 0) ∧ (Ntol < N t → L t = M.Lmax) ∧
    (N t = Ntol → (∃ ℓ ∈ Icc 0 M.Lmax, M.fN Ntol (R t) ℓ = 0) → M.fN Ntol (R t) (L t) = 0) ∧
    (N t = Ntol → (∀ ℓ ∈ Icc 0 M.Lmax, M.fN Ntol (R t) ℓ ≠ 0) → L t = M.Lmax)

/-! ### One-dimensional comparison tools -/

private lemma nonpos_of_deriv_right_le {w w' : ℝ → ℝ} {a b K : ℝ}
    (hw : ContinuousOn w (Icc a b)) (hw' : ∀ x ∈ Ico a b, HasDerivWithinAt w (w' x) (Ici x) x)
    (ha : w a ≤ 0) (hb : ∀ x ∈ Ico a b, 0 < w x → w' x ≤ K * w x) :
    ∀ x ∈ Icc a b, w x ≤ 0 := by
  intro x hx
  have key : ∀ ε : ℝ, 0 < ε → w x ≤ ε * Real.exp ((K + 1) * (x - a)) := by
    intro ε hε
    have hB : ∀ y, HasDerivAt (fun y => ε * Real.exp ((K + 1) * (y - a)))
        ((K + 1) * (ε * Real.exp ((K + 1) * (y - a)))) y := by
      intro y
      have := (((hasDerivAt_id' y).sub_const a).const_mul (K + 1)).exp.const_mul ε
      convert this using 1
      ring
    refine image_le_of_deriv_right_lt_deriv_boundary' (B := fun y => ε * Real.exp ((K + 1) *
      (y - a))) hw hw' ?_ (Continuous.continuousOn (by fun_prop))
      (fun y _ => (hB y).hasDerivWithinAt) ?_ hx
    · simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
      linarith
    · intro y hy hwy
      have hpos : 0 < ε * Real.exp ((K + 1) * (y - a)) := by positivity
      have h1 := hb y hy (hwy ▸ hpos)
      rw [hwy] at h1
      nlinarith
  by_contra hneg
  have hpos : 0 < w x := not_le.1 hneg
  have hC : 0 < Real.exp ((K + 1) * (x - a)) := Real.exp_pos _
  have h := key (w x / (2 * Real.exp ((K + 1) * (x - a)))) (by positivity)
  have e : w x / (2 * Real.exp ((K + 1) * (x - a))) * Real.exp ((K + 1) * (x - a)) = w x / 2 := by
    field_simp
  linarith

private lemma monotone_of_deriv_right_nonneg {R R' : ℝ → ℝ} (hc : ContinuousOn R (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt R (R' t) (Ici t) t) (hp : ∀ t, 0 ≤ t → 0 ≤ R' t) :
    ∀ s t, 0 ≤ s → s ≤ t → R s ≤ R t := by
  intro s t hs hst
  have := image_le_of_deriv_right_le_deriv_boundary (f := fun _ => R s) (f' := fun _ => 0)
    (a := s) (b := t) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) le_rfl
    (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hs)))
    (fun x hx => hd x (hs.trans hx.1)) (fun x hx => hp x (hs.trans hx.1))
  exact this ⟨hst, le_rfl⟩

private lemma strictMonoOn_of_deriv_right_pos {R R' : ℝ → ℝ} (hc : ContinuousOn R (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt R (R' t) (Ici t) t) (hp : ∀ t, 0 ≤ t → 0 < R' t) :
    StrictMonoOn R (Ici 0) := by
  intro s hs t ht hst
  have hs' : 0 ≤ s := hs
  have hmono := monotone_of_deriv_right_nonneg hc hd fun t ht => (hp t ht).le
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 (hd s hs'))
  obtain ⟨x, hx, hxI⟩ :=
    ((hsl.eventually (lt_mem_nhds (hp s hs'))).and (Ioo_mem_nhdsGT hst)).exists
  rw [slope_def_field] at hx
  have hxs : 0 < x - s := sub_pos.2 hxI.1
  have h1 : R s < R x := by
    have := (div_pos_iff_of_pos_right hxs).1 hx
    linarith
  exact h1.trans_le (hmono x t (hs'.trans hxI.1.le) hxI.2.le)

/-- The inverse of a function on `[0, ∞)`, used as the time at which a resistant level is
reached. -/
private noncomputable def clockInv (R : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn R (Ici 0)

private lemma clockInv_apply {R : ℝ → ℝ} (hm : StrictMonoOn R (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    clockInv R (R t) = t :=
  hm.injOn.leftInvOn_invFunOn ht

private lemma clockInv_mem_Icc {R : ℝ → ℝ} (hc : ContinuousOn R (Ici 0))
    (hm : StrictMonoOn R (Ici 0)) {s r : ℝ} (hs : 0 ≤ s) (hr : r ∈ Icc (R 0) (R s)) :
    clockInv R r ∈ Icc 0 s ∧ R (clockInv R r) = r := by
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc hs (hc.mono Icc_subset_Ici_self) hr
  rw [clockInv_apply hm hu.1]
  exact ⟨hu, rfl⟩

private lemma clockInv_continuousWithinAt {R : ℝ → ℝ} (hm : StrictMonoOn R (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : ContinuousWithinAt (clockInv R) (R '' Ici 0) (R t) := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hup : R t < R (t + ε) := hm ht (show (0 : ℝ) ≤ t + ε by linarith) (by linarith)
  by_cases hle : ε ≤ t
  · have hlo : R (t - ε) < R t := hm (show (0 : ℝ) ≤ t - ε by linarith) ht (by linarith)
    refine ⟨min (R (t + ε) - R t) (R t - R (t - ε)), lt_min (by linarith) (by linarith), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ hd
    have hs' : 0 ≤ s := hs
    rw [Real.dist_eq, abs_lt] at hd
    rw [clockInv_apply hm hs', clockInv_apply hm ht, Real.dist_eq, abs_lt]
    have m1 := min_le_left (R (t + ε) - R t) (R t - R (t - ε))
    have m2 := min_le_right (R (t + ε) - R t) (R t - R (t - ε))
    constructor
    · by_contra h
      have h' : s ≤ t - ε := by linarith [not_lt.1 h]
      have := hm.monotoneOn hs (show (0 : ℝ) ≤ t - ε by linarith) h'
      linarith
    · by_contra h
      have h' : t + ε ≤ s := by linarith [not_lt.1 h]
      have := hm.monotoneOn (show (0 : ℝ) ≤ t + ε by linarith) hs h'
      linarith
  · refine ⟨R (t + ε) - R t, by linarith, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ hd
    have hs' : 0 ≤ s := hs
    rw [Real.dist_eq, abs_lt] at hd
    rw [clockInv_apply hm hs', clockInv_apply hm ht, Real.dist_eq, abs_lt]
    constructor
    · linarith [not_le.1 hle]
    · by_contra h
      have h' : t + ε ≤ s := by linarith [not_lt.1 h]
      have := hm.monotoneOn (show (0 : ℝ) ≤ t + ε by linarith) hs h'
      linarith

private lemma hasDerivWithinAt_comp_clockInv {R N : ℝ → ℝ} (hc : ContinuousOn R (Ici 0))
    (hm : StrictMonoOn R (Ici 0)) {t R' N' : ℝ} (ht : 0 ≤ t)
    (hR : HasDerivWithinAt R R' (Ici t) t) (hR0 : 0 < R')
    (hN : HasDerivWithinAt N N' (Ici t) t) :
    HasDerivWithinAt (fun r => N (clockInv R r)) (N' / R') (Ici (R t)) (R t) := by
  have hup : R t < R (t + 1) := hm ht (show (0 : ℝ) ≤ t + 1 by linarith) (by linarith)
  have hsub : Ioo (R t) (R (t + 1)) ⊆ R '' Ici 0 := by
    intro r hr
    have h0 : R 0 ≤ r := (hm.monotoneOn (le_refl (0 : ℝ)) ht ht).trans hr.1.le
    have := clockInv_mem_Icc hc hm (show (0 : ℝ) ≤ t + 1 by linarith) ⟨h0, hr.2.le⟩
    exact ⟨_, this.1.1, this.2⟩
  have hτ : Tendsto (clockInv R) (𝓝[>] (R t)) (𝓝[>] t) := by
    have hS : R '' Ici 0 ∈ 𝓝[>] (R t) := mem_of_superset (Ioo_mem_nhdsGT hup) hsub
    have h1 := (clockInv_continuousWithinAt hm ht).tendsto.mono_left (nhdsWithin_le_of_mem hS)
    rw [clockInv_apply hm ht] at h1
    refine tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hup] with r hr
    obtain ⟨s, hs, rfl⟩ := hsub hr
    rw [clockInv_apply hm hs]
    exact (hm.lt_iff_lt ht hs).1 hr.1
  have hNs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 hN)
  have hRs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1
    (hasDerivWithinAt_Ioi_iff_Ici.2 hR)
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl _)]
  refine ((hNs.comp hτ).div (hRs.comp hτ) hR0.ne').congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hup] with r hr
  obtain ⟨s, hs, rfl⟩ := hsub hr
  have hs' : 0 ≤ s := hs
  have hts : t < s := (hm.lt_iff_lt ht hs).1 hr.1
  have h1 : s - t ≠ 0 := (sub_pos.2 hts).ne'
  have h2 : R s - R t ≠ 0 := (sub_pos.2 hr.1).ne'
  simp only [Function.comp, Pi.div_apply, clockInv_apply hm hs', clockInv_apply hm ht,
    slope_def_field]
  field_simp

/-! ### Facts on solutions -/

private lemma IsSolution.R₀_le (hM : M.Hypotheses) {N₀ : ℝ} {L N R : ℝ → ℝ}
    (h : M.IsSolution N₀ L N R) {t : ℝ} (ht : 0 ≤ t) : M.R₀ ≤ R t := by
  have := image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => M.R₀) (f' := fun _ => 0)
    (a := 0) (b := t) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _)
    h.R_zero.symm.le (h.continuousOn_R.mono Icc_subset_Ici_self)
    (fun x hx => h.hasDerivWithinAt_R x hx.1)
    (fun x hx hx' => hM.fR_pos _ _ hx'.le (h.R_lt_N x hx.1).le)
  exact this ⟨ht, le_rfl⟩

private lemma IsSolution.strictMonoOn (hM : M.Hypotheses) {N₀ : ℝ} {L N R : ℝ → ℝ}
    (h : M.IsSolution N₀ L N R) : StrictMonoOn R (Ici 0) :=
  strictMonoOn_of_deriv_right_pos h.continuousOn_R h.hasDerivWithinAt_R
    fun t ht => hM.fR_pos _ _ (h.R₀_le hM ht) (h.R_lt_N t ht).le

private lemma clock_facts (hM : M.Hypotheses) {N₀ : ℝ} {L N R : ℝ → ℝ}
    (h : M.IsSolution N₀ L N R) {s : ℝ} (hs : 0 ≤ s) :
    (∀ r ∈ Icc M.R₀ (R s), clockInv R r ∈ Icc 0 s ∧ R (clockInv R r) = r) ∧
    ContinuousOn (clockInv R) (Icc M.R₀ (R s)) ∧
    ContinuousOn (fun r => N (clockInv R r)) (Icc M.R₀ (R s)) ∧
    (∀ r ∈ Icc M.R₀ (R s), HasDerivWithinAt (fun r => N (clockInv R r))
      (M.fN (N (clockInv R r)) r (L (clockInv R r)) / M.fR (N (clockInv R r)) r) (Ici r) r) ∧
    (∀ r ∈ Icc M.R₀ (R s),
      HasDerivWithinAt (clockInv R) (1 / M.fR (N (clockInv R r)) r) (Ici r) r) := by
  have hm := h.strictMonoOn hM
  have hc := h.continuousOn_R
  have mem : ∀ r ∈ Icc M.R₀ (R s), clockInv R r ∈ Icc 0 s ∧ R (clockInv R r) = r := by
    intro r hr
    rw [← h.R_zero] at hr
    exact clockInv_mem_Icc hc hm hs hr
  have sub : Icc M.R₀ (R s) ⊆ R '' Ici 0 := fun r hr => ⟨_, (mem r hr).1.1, (mem r hr).2⟩
  have cont : ContinuousOn (clockInv R) (Icc M.R₀ (R s)) := by
    intro r hr
    have := clockInv_continuousWithinAt hm (mem r hr).1.1
    rw [(mem r hr).2] at this
    exact this.mono sub
  refine ⟨mem, cont, ?_, ?_, ?_⟩
  · intro r hr
    exact (h.continuousOn_N _ (mem r hr).1.1).comp (cont r hr) fun x hx => (mem x hx).1.1
  · intro r hr
    obtain ⟨⟨h0, -⟩, hR⟩ := mem r hr
    have := hasDerivWithinAt_comp_clockInv hc hm h0 (h.hasDerivWithinAt_R _ h0)
      (hM.fR_pos _ _ (h.R₀_le hM h0) (h.R_lt_N _ h0).le) (h.hasDerivWithinAt_N _ h0)
    rwa [hR] at this
  · intro r hr
    obtain ⟨⟨h0, -⟩, hR⟩ := mem r hr
    have := hasDerivWithinAt_comp_clockInv (N := fun x => x) hc hm h0
      (h.hasDerivWithinAt_R _ h0) (hM.fR_pos _ _ (h.R₀_le hM h0) (h.R_lt_N _ h0).le)
      (hasDerivWithinAt_id _ _)
    rw [hR] at this
    exact this

/-! ### Comparison at equal resistant populations -/

/-- **Comparison at equal resistant populations.** Assume the model hypotheses. Let
`(N₁, R₁)` solve the model from `N₁(0) = N₁₀` under the treatment `L₁` and `(N₂, R₂)` from
`N₂(0) = N₂₀` under `L₂`, with `N₂₀ ≤ N₁₀`, and assume that `L₁(t₁) ≤ L₂(t₂)` for all
`t₁, t₂ ≥ 0` with `R₁(t₁) = R₂(t₂)` and `N₁(t₁) < N₂(t₂)`. Then `N₂(t₂) ≤ N₁(t₁)` for all
`t₁, t₂ ≥ 0` with `R₁(t₁) = R₂(t₂)`, and `R₁(t) ≤ R₂(t)` for all `t ≥ 0`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Lemmas 10 and 11. -/
theorem clock_comparison (hM : M.Hypotheses) {N₁₀ N₂₀ : ℝ} {L₁ N₁ R₁ L₂ N₂ R₂ : ℝ → ℝ}
    (h₁ : M.IsSolution N₁₀ L₁ N₁ R₁) (h₂ : M.IsSolution N₂₀ L₂ N₂ R₂) (hN₀ : N₂₀ ≤ N₁₀)
    (hL : ∀ t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → R₁ t₁ = R₂ t₂ → N₁ t₁ < N₂ t₂ → L₁ t₁ ≤ L₂ t₂) :
    (∀ t₁ t₂, 0 ≤ t₁ → 0 ≤ t₂ → R₁ t₁ = R₂ t₂ → N₂ t₂ ≤ N₁ t₁) ∧
      ∀ t, 0 ≤ t → R₁ t ≤ R₂ t := by
  have hm₁ := h₁.strictMonoOn hM
  have hm₂ := h₂.strictMonoOn hM
  have e₁ : clockInv R₁ M.R₀ = 0 := by rw [← h₁.R_zero]; exact clockInv_apply hm₁ le_rfl
  have e₂ : clockInv R₂ M.R₀ = 0 := by rw [← h₂.R_zero]; exact clockInv_apply hm₂ le_rfl
  have main : ∀ s₁ s₂, 0 ≤ s₁ → 0 ≤ s₂ → R₁ s₁ = R₂ s₂ → ∀ r ∈ Icc M.R₀ (R₁ s₁),
      N₂ (clockInv R₂ r) ≤ N₁ (clockInv R₁ r) ∧ clockInv R₂ r ≤ clockInv R₁ r := by
    intro s₁ s₂ hs₁ hs₂ hb
    obtain ⟨mem₁, cτ₁, cN₁, dN₁, dτ₁⟩ := clock_facts hM h₁ hs₁
    obtain ⟨mem₂, cτ₂, cN₂, dN₂, dτ₂⟩ := clock_facts hM h₂ hs₂
    rw [← hb] at mem₂ cτ₂ cN₂ dN₂ dτ₂
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s₁)).exists_bound_of_continuousOn
      (h₁.continuousOn_N.mono Icc_subset_Ici_self)
    obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s₂)).exists_bound_of_continuousOn
      (h₂.continuousOn_N.mono Icc_subset_Ici_self)
    set Bd := max C₁ C₂ with hBd
    have bd₁ : ∀ r ∈ Icc M.R₀ (R₁ s₁), r < N₁ (clockInv R₁ r) ∧ N₁ (clockInv R₁ r) ≤ Bd := by
      intro r hr
      obtain ⟨hI, hR⟩ := mem₁ r hr
      refine ⟨hR.symm.trans_lt (h₁.R_lt_N _ hI.1), ?_⟩
      have := hC₁ _ hI
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_left _ _))
    have bd₂ : ∀ r ∈ Icc M.R₀ (R₁ s₁), r < N₂ (clockInv R₂ r) ∧ N₂ (clockInv R₂ r) ≤ Bd := by
      intro r hr
      obtain ⟨hI, hR⟩ := mem₂ r hr
      refine ⟨hR.symm.trans_lt (h₂.R_lt_N _ hI.1), ?_⟩
      have := hC₂ _ hI
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_max_right _ _))
    set K : Set (ℝ × ℝ × ℝ) :=
      {p | M.R₀ ≤ p.2.1 ∧ p.2.1 ≤ p.1 ∧ p.1 ≤ Bd ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ M.Lmax} with hK
    obtain ⟨U, -, hDU, hfN⟩ := hM.fN_contDiff
    obtain ⟨V, -, hDV, hfR⟩ := hM.fR_contDiff
    have hG : ContDiffOn ℝ 1 ((fun p : ℝ × ℝ × ℝ => M.fN p.1 p.2.1 p.2.2) /
        (fun p : ℝ × ℝ × ℝ => M.fR p.1 p.2.1)) K := by
      refine (hfN.mono (t := K) fun p (hp : p ∈ K) =>
        hDU ⟨hp.1, hp.2.1, hp.2.2.2.1, hp.2.2.2.2⟩).div ?_
        fun p (hp : p ∈ K) => (hM.fR_pos _ _ hp.1 hp.2.1).ne'
      exact hfR.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        fun p (hp : p ∈ K) => hDV ⟨hp.1, hp.2.1⟩
    have hKconv : Convex ℝ K := by
      intro x hx y hy a b ha hb hab
      obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hx
      obtain ⟨hy1, hy2, hy3, hy4, hy5⟩ := hy
      have e3 : ∀ c : ℝ, a * c + b * c = c := fun c => by rw [← add_mul, hab, one_mul]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · linarith [mul_le_mul_of_nonneg_left hx1 ha, mul_le_mul_of_nonneg_left hy1 hb, e3 M.R₀]
      · linarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]
      · linarith [mul_le_mul_of_nonneg_left hx3 ha, mul_le_mul_of_nonneg_left hy3 hb, e3 Bd]
      · linarith [mul_nonneg ha hx4, mul_nonneg hb hy4]
      · linarith [mul_le_mul_of_nonneg_left hx5 ha, mul_le_mul_of_nonneg_left hy5 hb, e3 M.Lmax]
    have hKcpt : IsCompact K := by
      refine ((isCompact_Icc (a := M.R₀) (b := Bd)).prod ((isCompact_Icc (a := M.R₀)
        (b := Bd)).prod (isCompact_Icc (a := (0 : ℝ)) (b := M.Lmax)))).of_isClosed_subset ?_ ?_
      · have e : K = {p : ℝ × ℝ × ℝ | M.R₀ ≤ p.2.1} ∩ ({p | p.2.1 ≤ p.1} ∩
            ({p | p.1 ≤ Bd} ∩ ({p | 0 ≤ p.2.2} ∩ {p | p.2.2 ≤ M.Lmax}))) := rfl
        rw [e]
        refine (isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter ((isClosed_le ?_ ?_).inter
          ((isClosed_le ?_ ?_).inter (isClosed_le ?_ ?_)))) <;> fun_prop
      · rintro p ⟨h1, h2, h3, h4, h5⟩
        exact ⟨⟨by linarith, h3⟩, ⟨h1, by linarith⟩, ⟨h4, h5⟩⟩
    obtain ⟨Kl, hKl⟩ := hG.exists_lipschitzOnWith one_ne_zero hKconv hKcpt
    have stepA : ∀ r ∈ Icc M.R₀ (R₁ s₁), N₂ (clockInv R₂ r) - N₁ (clockInv R₁ r) ≤ 0 := by
      refine nonpos_of_deriv_right_le (w := fun r => N₂ (clockInv R₂ r) - N₁ (clockInv R₁ r))
        (w' := fun r => M.fN (N₂ (clockInv R₂ r)) r (L₂ (clockInv R₂ r)) /
            M.fR (N₂ (clockInv R₂ r)) r -
          M.fN (N₁ (clockInv R₁ r)) r (L₁ (clockInv R₁ r)) / M.fR (N₁ (clockInv R₁ r)) r)
        (K := Kl) (cN₂.sub cN₁)
        (fun x hx => (dN₂ x (Ico_subset_Icc_self hx)).sub (dN₁ x (Ico_subset_Icc_self hx)))
        ?_ ?_
      · simp only [e₁, e₂, h₁.N_zero, h₂.N_zero]
        linarith
      · intro x hx hw
        have hxI := Ico_subset_Icc_self hx
        obtain ⟨hI₁, hR₁⟩ := mem₁ x hxI
        obtain ⟨hI₂, hR₂⟩ := mem₂ x hxI
        obtain ⟨lo₁, up₁⟩ := bd₁ x hxI
        obtain ⟨lo₂, up₂⟩ := bd₂ x hxI
        have d₁ := h₁.dose_mem _ hI₁.1
        have d₂ := h₂.dose_mem _ hI₂.1
        have hLle : L₁ (clockInv R₁ x) ≤ L₂ (clockInv R₂ x) :=
          hL _ _ hI₁.1 hI₂.1 (hR₁.trans hR₂.symm) (by linarith)
        have st1 : M.fN (N₂ (clockInv R₂ x)) x (L₂ (clockInv R₂ x)) / M.fR (N₂ (clockInv R₂ x)) x
            ≤ M.fN (N₂ (clockInv R₂ x)) x (L₁ (clockInv R₁ x)) / M.fR (N₂ (clockInv R₂ x)) x :=
          div_le_div_of_nonneg_right
            (hM.fN_antitone _ _ _ _ hx.1 lo₂.le d₁.1 hLle d₂.2)
            (hM.fR_pos _ _ hx.1 lo₂.le).le
        have hp : (N₂ (clockInv R₂ x), x, L₁ (clockInv R₁ x)) ∈ K :=
          ⟨hx.1, lo₂.le, up₂, d₁.1, d₁.2⟩
        have hq : (N₁ (clockInv R₁ x), x, L₁ (clockInv R₁ x)) ∈ K :=
          ⟨hx.1, lo₁.le, up₁, d₁.1, d₁.2⟩
        have hd := hKl.dist_le_mul _ hp _ hq
        simp only [Pi.div_apply, Prod.dist_eq, dist_self, Real.dist_eq] at hd
        rw [max_eq_left (abs_nonneg _), abs_of_pos hw] at hd
        have := le_abs_self (M.fN (N₂ (clockInv R₂ x)) x (L₁ (clockInv R₁ x)) /
            M.fR (N₂ (clockInv R₂ x)) x -
          M.fN (N₁ (clockInv R₁ x)) x (L₁ (clockInv R₁ x)) / M.fR (N₁ (clockInv R₁ x)) x)
        linarith
    have stepB : ∀ r ∈ Icc M.R₀ (R₁ s₁), clockInv R₂ r - clockInv R₁ r ≤ 0 := by
      intro r hr
      refine image_le_of_deriv_right_le_deriv_boundary
        (f := fun r => clockInv R₂ r - clockInv R₁ r)
        (f' := fun r => 1 / M.fR (N₂ (clockInv R₂ r)) r - 1 / M.fR (N₁ (clockInv R₁ r)) r)
        (B := fun _ => 0) (B' := fun _ => 0) (cτ₂.sub cτ₁)
        (fun x hx => (dτ₂ x (Ico_subset_Icc_self hx)).sub (dτ₁ x (Ico_subset_Icc_self hx)))
        (by simp [e₁, e₂]) continuousOn_const (fun x _ => hasDerivWithinAt_const _ _ _) ?_ hr
      intro x hx
      have hxI := Ico_subset_Icc_self hx
      obtain ⟨lo₁, -⟩ := bd₁ x hxI
      obtain ⟨lo₂, -⟩ := bd₂ x hxI
      have hA := stepA x hxI
      simp only [sub_nonpos]
      exact one_div_le_one_div_of_le (hM.fR_pos _ _ hx.1 lo₁.le)
        (hM.fR_antitone _ _ _ hx.1 lo₂.le (by linarith))
    intro r hr
    exact ⟨by linarith [stepA r hr], by linarith [stepB r hr]⟩
  refine ⟨fun t₁ t₂ ht₁ ht₂ he => ?_, fun t ht => ?_⟩
  · have := (main t₁ t₂ ht₁ ht₂ he _ ⟨h₁.R₀_le hM ht₁, le_rfl⟩).1
    rwa [clockInv_apply hm₁ ht₁, he, clockInv_apply hm₂ ht₂] at this
  · by_contra hlt
    rw [not_le] at hlt
    have hr : R₂ t ∈ Icc (R₁ 0) (R₁ t) := ⟨by rw [h₁.R_zero]; exact h₂.R₀_le hM ht, hlt.le⟩
    obtain ⟨s₁, hs₁, hs₁e⟩ :=
      intermediate_value_Icc ht (h₁.continuousOn_R.mono Icc_subset_Ici_self) hr
    have := (main s₁ t hs₁.1 ht hs₁e _ ⟨h₂.R₀_le hM ht, hs₁e.ge⟩).2
    rw [clockInv_apply hm₂ ht, ← hs₁e, clockInv_apply hm₁ hs₁.1] at this
    have := (hm₁.lt_iff_lt hs₁.1 ht).1 (hs₁e.trans_lt hlt)
    linarith

/-! ### Comparison of treatments -/

/-- **Dose ordering of resistant populations.** Assume the model hypotheses. Let `(N₁, R₁)` and
`(N₂, R₂)` solve the model from the same initial size `N₀` under the treatments `L₁` and `L₂`,
and let `L̄` be a constant with `L₁(t) ≤ L̄ ≤ L₂(t)` for all `t ≥ 0`. Then `R₁(t) ≤ R₂(t)` for
all `t ≥ 0`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Proposition 1. -/
theorem resistant_le_of_dose_le (hM : M.Hypotheses) {N₀ Lbar : ℝ} {L₁ N₁ R₁ L₂ N₂ R₂ : ℝ → ℝ}
    (h₁ : M.IsSolution N₀ L₁ N₁ R₁) (h₂ : M.IsSolution N₀ L₂ N₂ R₂)
    (hL₁ : ∀ t, 0 ≤ t → L₁ t ≤ Lbar) (hL₂ : ∀ t, 0 ≤ t → Lbar ≤ L₂ t) :
    ∀ t, 0 ≤ t → R₁ t ≤ R₂ t :=
  (clock_comparison hM h₁ h₂ le_rfl fun t₁ t₂ ht₁ ht₂ _ _ =>
    (hL₁ t₁ ht₁).trans (hL₂ t₂ ht₂)).2

/-- **Higher constant doses never reduce resistance.** Assume the model hypotheses. Let `(N₁, R₁)`
and `(N₂, R₂)` solve the model from the same initial size `N₀` under the constant treatments
`c₁` and `c₂` with `c₁ ≤ c₂`. Then `R₁(t) ≤ R₂(t)` for all `t ≥ 0`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Proposition 2 a). -/
theorem resistant_le_of_const_dose_le (hM : M.Hypotheses) {N₀ c₁ c₂ : ℝ}
    {N₁ R₁ N₂ R₂ : ℝ → ℝ} (hc : c₁ ≤ c₂) (h₁ : M.IsSolution N₀ (fun _ => c₁) N₁ R₁)
    (h₂ : M.IsSolution N₀ (fun _ => c₂) N₂ R₂) : ∀ t, 0 ≤ t → R₁ t ≤ R₂ t :=
  resistant_le_of_dose_le hM h₁ h₂ (Lbar := c₂) (fun _ _ => hc) fun _ _ => le_rfl

/-- **Delaying treatment never increases resistance.** Assume the model hypotheses. Let
`(N₁, R₁)` solve the model from the initial size `N₀` under a treatment `L₁` such that, for
every `t ≥ 0`, `L₁(t) = c` if `Nstart ≤ N₁(s)` for some `s ∈ [0, t]` and `L₁(t) = 0` otherwise,
and let `(N₂, R₂)` solve it from `N₀` under the constant treatment `c`. Then `R₁(t) ≤ R₂(t)`
for all `t ≥ 0`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Proposition 2 b). -/
theorem resistant_delayed_le (hM : M.Hypotheses) {N₀ c Nstart : ℝ} {L₁ N₁ R₁ N₂ R₂ : ℝ → ℝ}
    (h₁ : M.IsSolution N₀ L₁ N₁ R₁)
    (hL₁ : ∀ t, 0 ≤ t → ((∃ s ∈ Icc 0 t, Nstart ≤ N₁ s) → L₁ t = c) ∧
      ((¬ ∃ s ∈ Icc 0 t, Nstart ≤ N₁ s) → L₁ t = 0))
    (h₂ : M.IsSolution N₀ (fun _ => c) N₂ R₂) : ∀ t, 0 ≤ t → R₁ t ≤ R₂ t := by
  have hc : 0 ≤ c := (h₂.dose_mem 0 le_rfl).1
  refine resistant_le_of_dose_le hM h₁ h₂ (Lbar := c) (fun t ht => ?_) fun _ _ => le_rfl
  by_cases hs : ∃ s ∈ Icc 0 t, Nstart ≤ N₁ s
  · rw [(hL₁ t ht).1 hs]
  · rw [(hL₁ t ht).2 hs]
    exact hc

/-- **No treatment minimizes resistance.** Assume the model hypotheses. Let `(N₁, R₁)` solve the
model from the initial size `N₀` without treatment (`L = 0`) and `(N, R)` from `N₀` under any
treatment `L`. Then `R₁(t) ≤ R(t)` for all `t ≥ 0`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Proposition 3. -/
theorem resistant_noTreatment_le (hM : M.Hypotheses) {N₀ : ℝ} {N₁ R₁ L N R : ℝ → ℝ}
    (h₁ : M.IsSolution N₀ (fun _ => 0) N₁ R₁) (h : M.IsSolution N₀ L N R) :
    ∀ t, 0 ≤ t → R₁ t ≤ R t :=
  resistant_le_of_dose_le hM h₁ h (Lbar := 0) (fun _ _ => le_rfl) fun t ht => (h.dose_mem t ht).1

/-- **The maximal tolerated dose maximizes resistance.** Assume the model hypotheses. Let
`(N, R)` solve the model from the initial size `N₀` under any treatment `L` and `(N₂, R₂)` from
`N₀` under the constant treatment `Lmax`. Then `R(t) ≤ R₂(t)` for all `t ≥ 0`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Proposition 3. -/
theorem resistant_le_maxDose (hM : M.Hypotheses) {N₀ : ℝ} {L N R N₂ R₂ : ℝ → ℝ}
    (h : M.IsSolution N₀ L N R) (h₂ : M.IsSolution N₀ (fun _ => M.Lmax) N₂ R₂) :
    ∀ t, 0 ≤ t → R t ≤ R₂ t :=
  resistant_le_of_dose_le hM h h₂ (Lbar := M.Lmax) (fun t ht => (h.dose_mem t ht).2)
    fun _ _ => le_rfl

/-- **Containment minimizes resistance among alternative treatments.** Assume the model
hypotheses. Let `(N_c, R_c)` solve the model from the initial size `N₀` under a containment
treatment `L_c` at the tolerable size `Ntol`, and let `(N_a, R_a)` solve it from `N₀` under a
treatment `L_a` with `L_a(t) = Lmax` whenever `t ≥ 0` and `Ntol < N_a(t)`. Then
`R_c(t) ≤ R_a(t)` for all `t ≥ 0`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Proposition 4. -/
theorem resistant_containment_le (hM : M.Hypotheses) {N₀ Ntol : ℝ} {Lc Nc Rc La Na Ra : ℝ → ℝ}
    (hc : M.IsSolution N₀ Lc Nc Rc) (hcont : M.IsContainment Ntol Lc Nc Rc)
    (ha : M.IsSolution N₀ La Na Ra) (halt : M.IsAlternative Ntol La Na) :
    ∀ t, 0 ≤ t → Rc t ≤ Ra t := by
  refine (clock_comparison hM hc ha le_rfl fun t₁ t₂ ht₁ ht₂ _ hlt => ?_).2
  by_cases hN : Ntol < Na t₂
  · rw [halt t₂ ht₂ hN]
    exact (hc.dose_mem t₁ ht₁).2
  · rw [(hcont t₁ ht₁).1 (hlt.trans_le (not_lt.1 hN))]
    exact (ha.dose_mem t₂ ht₂).1

/-- **Containment ordering of resistant populations.** Assume the model hypotheses, and let four
solutions of the model start from the same initial size `N₀`: `(N_n, R_n)` without treatment
(`L = 0`), `(N_c, R_c)` under a containment treatment `L_c` at the tolerable size `Ntol`,
`(N_a, R_a)` under a treatment `L_a` with `L_a(t) = Lmax` whenever `t ≥ 0` and
`Ntol < N_a(t)`, and `(N_m, R_m)` under the constant treatment `Lmax`. Then for all `t ≥ 0`,
`R_n(t) ≤ R_c(t) ≤ R_a(t) ≤ R_m(t)`.

Source: F. E. Alvarez and Y. Viossat, "Tumor containment for Norton-Simon models",
arXiv:2211.17041 (2022), Propositions 3 and 4. -/
theorem resistant_containment_chain (hM : M.Hypotheses) {N₀ Ntol : ℝ}
    {Nn Rn Lc Nc Rc La Na Ra Nm Rm : ℝ → ℝ} (hn : M.IsSolution N₀ (fun _ => 0) Nn Rn)
    (hc : M.IsSolution N₀ Lc Nc Rc) (hcont : M.IsContainment Ntol Lc Nc Rc)
    (ha : M.IsSolution N₀ La Na Ra) (halt : M.IsAlternative Ntol La Na)
    (hm : M.IsSolution N₀ (fun _ => M.Lmax) Nm Rm) :
    ∀ t, 0 ≤ t → Rn t ≤ Rc t ∧ Rc t ≤ Ra t ∧ Ra t ≤ Rm t := fun t ht =>
  ⟨resistant_noTreatment_le hM hn hc t ht, resistant_containment_le hM hc hcont ha halt t ht,
    resistant_le_maxDose hM ha hm t ht⟩

end Model

end Domains.Biology.CancerGenomics.NortonSimonContainment
