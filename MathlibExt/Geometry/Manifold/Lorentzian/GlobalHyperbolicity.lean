/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Manifold.Lorentzian.ConvexNeighborhood
public import MathlibExt.Geometry.Manifold.ExhaustionFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Limit curves, global hyperbolicity, and achronal null generators

This file proves the global Lorentzian causality theorem needed for Penrose's singularity theorem:
in a connected, globally hyperbolic spacetime `(M, g)` (one admitting a Cauchy hypersurface `C`),
every point `x ∈ frontier (I⁺(K)) \ K` for a compact subset `K ⊆ M` is reached from `K` by a
future-directed null geodesic segment that never enters `I⁺(K)`.

## Main results

- `Spacetime.exists_unitSpeed_reparam`: reparametrization of any piecewise smooth future timelike
  curve by arclength in the proper complete Riemannian metric `S.completeMetric`, yielding a
  1-Lipschitz curve with a uniform local linear time lower bound inside every Whitehead half-ball.
- `Spacetime.exists_limit_curve_of_lipschitz`: Arzelà–Ascoli limit curve extraction in a proper
  metric space for a sequence of 1-Lipschitz curves with convergent basepoint.
- `Spacetime.exists_achronal_null_geodesic_of_mem_frontier`: for compact `K ⊆ M` and
  `x ∈ frontier (I⁺(K)) \ K` in a spacetime with a Cauchy hypersurface `C`, there exists a smooth
  future null geodesic from `K` to `x` disjoint from `I⁺(K)`.
-/

@[expose] public section

open Bundle Set Filter Topology Metric MeasureTheory Manifold
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Lorentzian

namespace Spacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### 1. Affine reparametrization and infinite piecewise-smooth timelike chains -/

/-- Affine reparametrization of a piecewise smooth future timelike curve from `[a, b]` onto
`[c, d]` (`c < d`). -/
theorem IsFutureTimelikeCurveOn.comp_affine [I.Boundaryless] {S : Spacetime I M}
    {γ : ℝ → M} {a b c d : ℝ} (hγ : S.IsFutureTimelikeCurveOn γ a b) (hcd : c < d) :
    S.IsFutureTimelikeCurveOn (fun t ↦ γ (a + (b - a) / (d - c) * (t - c))) c d := by
  rcases hγ with ⟨hab, hcont, B, hBfin, hpiece⟩
  set k : ℝ := (b - a) / (d - c)
  have hk : 0 < k := div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  let φ : ℝ → ℝ := fun t ↦ a + k * (t - c)
  have hφ_maps : MapsTo φ (Icc c d) (Icc a b) := fun t ht ↦ by
    refine ⟨by dsimp [φ]; nlinarith [ht.1], ?_⟩
    have h1 : t - c ≤ d - c := by linarith [ht.2]
    have h2 : k * (t - c) ≤ k * (d - c) := mul_le_mul_of_nonneg_left h1 hk.le
    have h3 : k * (d - c) = b - a := div_mul_cancel₀ _ (sub_pos.mpr hcd).ne'
    dsimp [φ]; linarith
  have hφ_cont : Continuous φ := by fun_prop
  refine ⟨hcd, hcont.comp hφ_cont.continuousOn hφ_maps, φ ⁻¹' B, ?_, ?_⟩
  · have hsub : φ ⁻¹' B ∩ Icc c d ⊆ (fun r ↦ c + (r - a) / k) '' (B ∩ Icc a b) := by
      intro t ⟨htB, htI⟩
      refine ⟨φ t, ⟨htB, hφ_maps htI⟩, ?_⟩
      dsimp [φ]; field_simp [hk.ne']; ring
    exact (hBfin.image _).subset hsub
  · intro u v hcu huv hvd hdisj
    have hφ_uv : φ u < φ v := by dsimp [φ]; nlinarith
    have hφ_sub : Icc (φ u) (φ v) ⊆ Icc a b :=
      Icc_subset_Icc (hφ_maps ⟨hcu, huv.le.trans hvd⟩).1 (hφ_maps ⟨hcu.trans huv.le, hvd⟩).2
    have hdisj' : Disjoint (Ioo (φ u) (φ v)) B := by
      rw [Set.disjoint_iff]
      intro r ⟨hr1, hr2⟩
      set t : ℝ := c + (r - a) / k
      have hφt : φ t = r := by dsimp [φ, t]; field_simp [hk.ne']; ring
      have ht_Ioo : t ∈ Ioo u v := by
        constructor
        · have : a + k * (u - c) < a + k * (t - c) := by simpa [φ, hφt] using hr1.1
          nlinarith
        · have : a + k * (t - c) < a + k * (v - c) := by simpa [φ, hφt] using hr1.2
          nlinarith
      exact Set.disjoint_left.mp hdisj ht_Ioo (by change φ t ∈ B; rw [hφt]; exact hr2)
    obtain ⟨hsm, htl⟩ := hpiece (φ u) (φ v) (hφ_maps ⟨hcu, huv.le.trans hvd⟩).1 hφ_uv
      (hφ_maps ⟨hcu.trans huv.le, hvd⟩).2 hdisj'
    have hφ_sm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ (Icc u v) := by
      rw [contMDiffOn_iff_contDiffOn]
      exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
    have hφ_uv_maps : MapsTo φ (Icc u v) (Icc (φ u) (φ v)) := fun t ht ↦
      ⟨by dsimp [φ]; nlinarith [ht.1], by dsimp [φ]; nlinarith [ht.2]⟩
    refine ⟨hsm.comp hφ_sm hφ_uv_maps, fun t ht ↦ ?_⟩
    have hφ_hd : HasDerivAt φ k t := by
      have h := (hasDerivAt_const t a).add (((hasDerivAt_id t).sub_const c).const_mul k)
      exact h.congr_deriv (by ring)
    have hφ_md : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (Icc u v) t
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) k) := by
      rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt]
      exact hφ_hd.hasFDerivAt.hasFDerivWithinAt
    have hγ_md := (hsm.mdifferentiableOn (by simp) (φ t) (hφ_uv_maps ht)).hasMFDerivWithinAt
    have hcomp := hγ_md.comp t hφ_md hφ_uv_maps
    have hderiv_eq : mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ φ) (Icc u v) t (1 : ℝ) =
        k • mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (φ u) (φ v)) (φ t) (1 : ℝ) := by
      rw [hcomp.mfderivWithin (uniqueDiffOn_Icc huv t ht).uniqueMDiffWithinAt]
      change mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (φ u) (φ v)) (φ t)
        (((ContinuousLinearMap.id ℝ ℝ).smulRight k) (1 : ℝ)) = _
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
      conv_lhs => rw [show k = k • (1 : ℝ) by simp]
      exact map_smul (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc (φ u) (φ v)) (φ t)) k (1 : ℝ)
    change S.IsFutureTimelike (γ (φ t)) (mfderivWithin 𝓘(ℝ, ℝ) I (γ ∘ φ) (Icc u v) t (1 : ℝ))
    rw [hderiv_eq]
    exact S.isFutureTimelike_smul hk (htl (φ t) (hφ_uv_maps ht))

/-- **Forward infinite timelike chain cannot stay in `I⁻(C)` without converging.**
If `z₀ ≪ z₁ ≪ z₂ ≪ ...` all lie in `I⁻(C)` for a Cauchy hypersurface `C`, then `z` must converge
(otherwise gluing the segments yields a future- and past-inextendible timelike curve disjoint from
`C`). -/
theorem not_exists_futureTimelike_chain_in_past [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C)
    {z : ℕ → M} (hstep : ∀ k : ℕ, S.ChronologicallyPrecedes (z k) (z (k + 1)))
    (hpast : ∀ k : ℕ, z k ∈ S.chronologicalPast C)
    (hnolim : ¬ ∃ w : M, Tendsto z atTop (𝓝 w)) : False := by
  have hseg (k : ℕ) : ∃ η : ℝ → M, η (k : ℝ) = z k ∧ η ((k : ℝ) + 1) = z (k + 1) ∧
      S.IsFutureTimelikeCurveOn η (k : ℝ) ((k : ℝ) + 1) := by
    obtain ⟨γ, a, b, ha, hb, hγ⟩ := hstep k
    have hlt : (k : ℝ) < (k : ℝ) + 1 := lt_add_one _
    refine ⟨fun t ↦ γ (a + (b - a) / (((k : ℝ) + 1) - (k : ℝ)) * (t - (k : ℝ))), ?_, ?_,
      hγ.comp_affine hlt⟩
    · simp [ha]
    · dsimp only
      have h1 : a + (b - a) / (((k : ℝ) + 1) - (k : ℝ)) * (((k : ℝ) + 1) - (k : ℝ)) = b := by
        field_simp [(sub_pos.mpr hlt).ne']; ring
      rw [h1, hb]
  choose η hη0 hη1 hηcurve using hseg
  choose hηlt hηcont B_seg hBfin hηpiece using hηcurve
  let η_neg : ℝ → M := maximalMIntegralCurve (S.completeTimelikeField f) (z 0)
  have hneg_curve : S.IsFutureTimelikeCurve η_neg :=
    S.isFutureTimelikeCurve_completeTimelikeField hf hexh (z 0)
  have hneg_inext : IsInextendibleCurve η_neg :=
    S.isInextendibleCurve_completeTimelikeField hf hexh (z 0)
  have hneg0 : η_neg 0 = z 0 :=
    maximalMIntegralCurve_zero (S.completeTimelikeField f) (z 0)
  let β : ℝ → M := fun t ↦ if t < 0 then η_neg t else η ⌊t⌋₊ t
  have hβ_nat : ∀ k : ℕ, β (k : ℝ) = z k := fun k ↦ by
    have hnn : ¬ ((k : ℝ) < 0) := not_lt.mpr (Nat.cast_nonneg k)
    simp only [β, hnn, ↓reduceIte, Nat.floor_natCast]
    exact hη0 k
  have hβ_eq_neg : ∀ t ≤ (0 : ℝ), β t = η_neg t := fun t ht ↦ by
    rcases lt_or_eq_of_le ht with hlt | rfl
    · simp [β, hlt]
    · have h0 : β 0 = z 0 := by simpa using hβ_nat 0
      rw [h0, hneg0]
  have hβ_eq_seg : ∀ (k : ℕ), ∀ t ∈ Icc (k : ℝ) ((k : ℝ) + 1), β t = η k t := fun k t ht ↦ by
    have hnn : ¬ (t < 0) := not_lt.mpr ((Nat.cast_nonneg k).trans ht.1)
    simp only [β, hnn, ↓reduceIte]
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff ((Nat.cast_nonneg k).trans ht.1)).mpr ⟨ht.1, hlt⟩
      rw [hfl]
    · have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      have hfl : ⌊(k : ℝ) + 1⌋₊ = k + 1 := by rw [hcast, Nat.floor_natCast]
      rw [hfl, hcast, hη0 (k + 1), ← hcast, hη1 k]
  have hβ_cont : Continuous β := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht0 : t < 0
    · exact hneg_curve.1.continuousAt.congr
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht0) fun r hr ↦ (hβ_eq_neg r hr.le).symm)
    · push Not at ht0
      set k : ℕ := ⌊t⌋₊
      have hkt1 : (k : ℝ) ≤ t := Nat.floor_le ht0
      have hkt2 : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
      rcases lt_or_eq_of_le hkt1 with hgt | hkeq
      · exact ((hηcont k t ⟨hgt.le, hkt2.le⟩).continuousAt (Icc_mem_nhds hgt hkt2)).congr
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hgt, hkt2⟩) fun r hr ↦
            (hβ_eq_seg k r ⟨hr.1.le, hr.2.le⟩).symm)
      · have hright : ContinuousWithinAt β (Ici t) t := by
          have h1 := (hηcont k t ⟨hkeq.le, hkt2.le⟩).mono (Icc_subset_Icc_left hkeq.le)
          have h2 : ContinuousWithinAt β (Icc t ((k : ℝ) + 1)) t :=
            h1.congr (fun r hr ↦ hβ_eq_seg k r ⟨hkeq.le.trans hr.1, hr.2⟩)
              (hβ_eq_seg k t ⟨hkeq.le, hkt2.le⟩)
          exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hkt2)
        have hleft : ContinuousWithinAt β (Iic t) t := by
          cases hk_cases : k with
          | zero =>
            have ht_eq : t = 0 := by rw [hk_cases] at hkeq; simpa using hkeq.symm
            subst ht_eq
            exact hneg_curve.1.continuousWithinAt.congr (fun r hr ↦ hβ_eq_neg r hr)
              (hβ_eq_neg 0 le_rfl)
          | succ k' =>
            have ht_eq : t = (k' : ℝ) + 1 := by
              rw [hk_cases] at hkeq; push_cast at hkeq; exact hkeq.symm
            have h2 : ContinuousWithinAt β (Icc (k' : ℝ) t) t := by
              have h1 := hηcont k' t ⟨by linarith, by linarith⟩
              rw [← ht_eq] at h1
              exact h1.congr (fun r hr ↦ hβ_eq_seg k' r ⟨hr.1, by linarith [hr.2]⟩)
                (hβ_eq_seg k' t ⟨by linarith, by linarith⟩)
            exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
        exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  let B : Set ℝ := (Int.cast '' (univ : Set ℤ)) ∪ ⋃ k : ℕ, (B_seg k ∩ Ioo (k : ℝ) ((k : ℝ) + 1))
  have hβ_tl : S.IsFutureTimelikeCurve β := by
    refine ⟨hβ_cont, B, ?_, ?_⟩
    · intro a b
      rw [Set.union_inter_distrib_right]
      refine Set.Finite.union ?_ ?_
      · have hsub : (Int.cast '' (univ : Set ℤ)) ∩ Icc a b ⊆ Int.cast '' (Icc ⌊a⌋ ⌈b⌉) := by
          rintro _ ⟨⟨n, -, rfl⟩, h1, h2⟩
          exact ⟨n, ⟨Int.cast_le.mp ((Int.floor_le a).trans h1),
            Int.cast_le.mp (h2.trans (Int.le_ceil b))⟩, rfl⟩
        exact ((Set.finite_Icc ⌊a⌋ ⌈b⌉).image Int.cast).subset hsub
      · set N : ℕ := Nat.ceil (max b 0) + 1
        have hsub : (⋃ k : ℕ, (B_seg k ∩ Ioo (k : ℝ) ((k : ℝ) + 1))) ∩ Icc a b ⊆
            ⋃ k ∈ Finset.range N, (B_seg k ∩ Icc (k : ℝ) ((k : ℝ) + 1)) := by
          intro r ⟨hrU, hrI⟩
          obtain ⟨k, hk⟩ := mem_iUnion.mp hrU
          refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr ?_, hk.1, hk.2.1.le, hk.2.2.le⟩
          have h1 : (k : ℝ) < b := hk.2.1.trans_le hrI.2
          have h2 : (k : ℝ) < (Nat.ceil (max b 0) : ℝ) + 1 := by
            have := Nat.le_ceil (max b 0)
            linarith [le_max_left b 0]
          exact_mod_cast h2
        exact (Finset.finite_toSet (Finset.range N)).biUnion (fun k _ ↦ hBfin k) |>.subset hsub
    · intro c d hcd hdisj
      have hno_int : ∀ n : ℤ, ¬ (c < (n : ℝ) ∧ (n : ℝ) < d) := fun n ⟨h1, h2⟩ ↦
        Set.disjoint_iff.mp hdisj ⟨⟨h1, h2⟩, Or.inl ⟨n, mem_univ _, rfl⟩⟩
      by_cases hd0 : d ≤ 0
      · have heq : EqOn β η_neg (Icc c d) := fun r hr ↦ hβ_eq_neg r (hr.2.trans hd0)
        have hneg_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ η_neg (Icc c d) :=
          (contMDiff_of_isMIntegralCurve (S.contMDiff_completeTimelikeField hf)
            (S.isMIntegralCurve_completeTimelikeField hf hexh (z 0))).contMDiffOn
        have hneg_tl : ∀ t ∈ Icc c d,
            S.IsFutureTimelike (η_neg t) (mfderivWithin 𝓘(ℝ, ℝ) I η_neg (Icc c d) t (1 : ℝ)) := by
          intro t ht
          have h1 := ((S.isMIntegralCurve_completeTimelikeField hf hexh (z 0) t).hasMFDerivWithinAt
            (s := Icc c d)).mfderivWithin (uniqueDiffOn_Icc hcd t ht).uniqueMDiffWithinAt
          rw [h1]
          change S.IsFutureTimelike (η_neg t) ((1 : ℝ) • S.completeTimelikeField f (η_neg t))
          rw [one_smul]
          exact S.isFutureTimelike_completeTimelikeField f (η_neg t)
        refine ⟨hneg_sm.congr heq, fun t ht ↦ ?_⟩
        rw [heq ht]
        have hmf : mfderivWithin 𝓘(ℝ, ℝ) I β (Icc c d) t =
            mfderivWithin 𝓘(ℝ, ℝ) I η_neg (Icc c d) t :=
          mfderivWithin_congr heq (heq ht)
        rw [hmf]
        exact hneg_tl t ht
      · push Not at hd0
        have hc0 : 0 ≤ c := by
          by_contra hlt; push Not at hlt
          exact hno_int 0 ⟨by simpa using hlt, by simpa using hd0⟩
        set k : ℕ := ⌊c⌋₊
        have hkc : (k : ℝ) ≤ c := Nat.floor_le hc0
        have hdk : d ≤ (k : ℝ) + 1 := by
          by_contra hgt; push Not at hgt
          have h1 : c < ((k + 1 : ℤ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one c
          have h2 : ((k + 1 : ℤ) : ℝ) < d := by push_cast; exact hgt
          exact hno_int (k + 1 : ℤ) ⟨h1, h2⟩
        have heq : EqOn β (η k) (Icc c d) :=
          fun r hr ↦ hβ_eq_seg k r ⟨hkc.trans hr.1, hr.2.trans hdk⟩
        have hdisj_k : Disjoint (Ioo c d) (B_seg k) := by
          rw [Set.disjoint_iff]
          intro r ⟨hr1, hr2⟩
          exact Set.disjoint_iff.mp hdisj ⟨hr1, Or.inr (mem_iUnion.mpr
            ⟨k, hr2, hkc.trans_lt hr1.1, hr1.2.trans_le hdk⟩)⟩
        obtain ⟨hsm, htl⟩ := hηpiece k c d hkc hcd hdk hdisj_k
        refine ⟨hsm.congr heq, fun t ht ↦ ?_⟩
        rw [heq ht]
        have hmf : mfderivWithin 𝓘(ℝ, ℝ) I β (Icc c d) t =
            mfderivWithin 𝓘(ℝ, ℝ) I (η k) (Icc c d) t :=
          mfderivWithin_congr heq (heq ht)
        rw [hmf]
        exact htl t ht
  have hβ_inext : IsInextendibleCurve β := by
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      apply hnolim
      refine ⟨y, ?_⟩
      have h1 : Tendsto (fun k : ℕ ↦ β (k : ℝ)) atTop (𝓝 y) :=
        hy.comp tendsto_natCast_atTop_atTop
      simpa only [hβ_nat] using h1
    · rintro ⟨y, hy⟩
      apply hneg_inext.2
      refine ⟨y, hy.congr' ?_⟩
      filter_upwards [Filter.eventually_lt_atBot (0 : ℝ)] with t ht
      exact hβ_eq_neg t ht.le
  have hβ_disj : ∀ t : ℝ, β t ∉ C := by
    intro t htC
    have ht_past : β t ∈ S.chronologicalPast C := by
      by_cases ht0 : t < 0
      · have hprec : S.ChronologicallyPrecedes (β t) (z 0) :=
          ⟨β, t, 0, rfl, by simpa [hβ_eq_neg 0 le_rfl] using hneg0, hβ_tl.on_Icc ht0⟩
        obtain ⟨c, hcC, hzc⟩ := hpast 0
        exact ⟨c, hcC, hprec.trans hzc⟩
      · push Not at ht0
        set k : ℕ := ⌊t⌋₊
        have hprec : S.ChronologicallyPrecedes (β t) (z (k + 1)) :=
          ⟨β, t, (k : ℝ) + 1, rfl, by
            rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, hβ_nat (k + 1)],
            hβ_tl.on_Icc (Nat.lt_floor_add_one t)⟩
        obtain ⟨c, hcC, hzc⟩ := hpast (k + 1)
        exact ⟨c, hcC, hprec.trans hzc⟩
    rw [S.chronologicalPast_cauchy_eq hf hexh hC] at ht_past
    have hlt : S.cauchyTime hf hexh hC (β t) < 0 := ht_past
    have heq0 : S.cauchyTime hf hexh hC (β t) = 0 :=
      (S.cauchyTime_eq_zero_iff hf hexh hC _).mpr htC
    linarith
  obtain ⟨t, htC, -⟩ := hC β hβ_tl hβ_inext
  exact hβ_disj t htC

/-- **Backward infinite timelike chain cannot stay in `I⁺(C)` without converging.**
Dual of `not_exists_futureTimelike_chain_in_past`: if `... ≪ w₂ ≪ w₁ ≪ w₀` all lie in `I⁺(C)`
for a Cauchy hypersurface `C`, then `w` must converge. -/
theorem not_exists_pastTimelike_chain_in_future [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hexh : ∀ c : ℝ, IsCompact (f ⁻¹' Iic c))
    {C : Set M} (hC : S.IsCauchyHypersurface C)
    {w : ℕ → M} (hstep : ∀ k : ℕ, S.ChronologicallyPrecedes (w (k + 1)) (w k))
    (hfut : ∀ k : ℕ, w k ∈ S.chronologicalFuture C)
    (hnolim : ¬ ∃ z : M, Tendsto w atTop (𝓝 z)) : False := by
  have hseg (k : ℕ) : ∃ η : ℝ → M, η (-((k : ℝ) + 1)) = w (k + 1) ∧ η (-(k : ℝ)) = w k ∧
      S.IsFutureTimelikeCurveOn η (-((k : ℝ) + 1)) (-(k : ℝ)) := by
    obtain ⟨γ, a, b, ha, hb, hγ⟩ := hstep k
    have hlt : -((k : ℝ) + 1) < -(k : ℝ) := by linarith
    refine ⟨fun t ↦ γ (a + (b - a) / (-(k : ℝ) - (-((k : ℝ) + 1))) * (t - (-((k : ℝ) + 1)))),
      ?_, ?_, hγ.comp_affine hlt⟩
    · simp [ha]
    · dsimp only
      have h1 : a + (b - a) / (-(k : ℝ) - (-((k : ℝ) + 1))) *
          (-(k : ℝ) - (-((k : ℝ) + 1))) = b := by
        field_simp [(sub_pos.mpr hlt).ne']; ring
      rw [h1, hb]
  choose η hη0 hη1 hηcurve using hseg
  choose hηlt hηcont B_seg hBfin hηpiece using hηcurve
  let η_pos : ℝ → M := maximalMIntegralCurve (S.completeTimelikeField f) (w 0)
  have hpos_curve : S.IsFutureTimelikeCurve η_pos :=
    S.isFutureTimelikeCurve_completeTimelikeField hf hexh (w 0)
  have hpos_inext : IsInextendibleCurve η_pos :=
    S.isInextendibleCurve_completeTimelikeField hf hexh (w 0)
  have hpos0 : η_pos 0 = w 0 :=
    maximalMIntegralCurve_zero (S.completeTimelikeField f) (w 0)
  let β : ℝ → M := fun t ↦ if 0 ≤ t then η_pos t else η ⌊-t⌋₊ t
  have hβ_neg_nat : ∀ k : ℕ, β (-(k : ℝ)) = w k := fun k ↦ by
    rcases k with _ | k'
    · simp [β, hpos0]
    · have hlt : ¬ (0 ≤ -((k' + 1 : ℕ) : ℝ)) := by push_cast; linarith
      simp only [β, hlt, ↓reduceIte, neg_neg, Nat.floor_natCast]
      exact hη1 (k' + 1)
  have hβ_eq_pos : ∀ t ≥ (0 : ℝ), β t = η_pos t := fun t ht ↦ by simp [β, ht]
  have hβ_eq_seg : ∀ (k : ℕ), ∀ t ∈ Icc (-((k : ℝ) + 1)) (-(k : ℝ)), β t = η k t := fun k t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hneg : ¬ (0 ≤ t) := not_le.mpr (hlt.trans_le (neg_nonpos.mpr (Nat.cast_nonneg k)))
      simp only [β, hneg, ↓reduceIte]
      rcases lt_or_eq_of_le ht.1 with hgt | rfl
      · have hfl : ⌊-t⌋₊ = k := (Nat.floor_eq_iff (by linarith)).mpr ⟨by linarith, by linarith⟩
        rw [hfl]
      · have hcast : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        have hfl : ⌊-(-((k : ℝ) + 1))⌋₊ = k + 1 := by rw [neg_neg, hcast, Nat.floor_natCast]
        rw [hfl, hcast, hη1 (k + 1), ← hcast, hη0 k]
    · rcases k with _ | k'
      · have h0 : β (-(0 : ℕ)) = w 0 := hβ_neg_nat 0
        have h1 : η 0 (-(0 : ℕ)) = w 0 := hη1 0
        simpa using h0.trans h1.symm
      · have hneg : ¬ (0 ≤ -((k' + 1 : ℕ) : ℝ)) := by push_cast; linarith
        simp only [β, hneg, ↓reduceIte, neg_neg, Nat.floor_natCast]
  have hβ_cont : Continuous β := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht0 : 0 < t
    · exact hpos_curve.1.continuousAt.congr
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht0) fun r hr ↦ (hβ_eq_pos r hr.le).symm)
    · push Not at ht0
      set k : ℕ := ⌊-t⌋₊
      have hk1 : (k : ℝ) ≤ -t := Nat.floor_le (neg_nonneg.mpr ht0)
      have hk2 : -t < (k : ℝ) + 1 := Nat.lt_floor_add_one (-t)
      rcases lt_or_eq_of_le hk1 with hgt | hkeq
      · have htIoo : t ∈ Ioo (-((k : ℝ) + 1)) (-(k : ℝ)) := ⟨by linarith, by linarith⟩
        exact ((hηcont k t ⟨htIoo.1.le, htIoo.2.le⟩).continuousAt
          (Icc_mem_nhds htIoo.1 htIoo.2)).congr
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds htIoo) fun r hr ↦
            (hβ_eq_seg k r ⟨hr.1.le, hr.2.le⟩).symm)
      · have ht_eq : t = -(k : ℝ) := by linarith
        have hleft : ContinuousWithinAt β (Iic t) t := by
          have h2 : ContinuousWithinAt β (Icc (-((k : ℝ) + 1)) t) t := by
            have h1 := hηcont k t ⟨by linarith, by linarith⟩
            rw [← ht_eq] at h1
            exact h1.congr (fun r hr ↦ hβ_eq_seg k r ⟨hr.1, by linarith [hr.2]⟩)
              (hβ_eq_seg k t ⟨by linarith, by linarith⟩)
          exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith))
        have hright : ContinuousWithinAt β (Ici t) t := by
          cases hk_cases : k with
          | zero =>
            have ht0' : t = 0 := by rw [hk_cases] at ht_eq; simpa using ht_eq
            subst ht0'
            exact hpos_curve.1.continuousWithinAt.congr (fun r hr ↦ hβ_eq_pos r hr)
              (hβ_eq_pos 0 le_rfl)
          | succ k' =>
            have ht_eq' : t = -((k' : ℝ) + 1) := by
              rw [hk_cases] at ht_eq; push_cast at ht_eq; linarith
            have h2 : ContinuousWithinAt β (Icc t (-(k' : ℝ))) t := by
              have h1 := hηcont k' t ⟨by linarith, by linarith⟩
              rw [← ht_eq'] at h1
              exact h1.congr (fun r hr ↦ hβ_eq_seg k' r ⟨by linarith [hr.1], hr.2⟩)
                (hβ_eq_seg k' t ⟨by linarith, by linarith⟩)
            exact h2.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith))
        exact continuousAt_iff_continuous_left_right.mpr ⟨hleft, hright⟩
  let B : Set ℝ :=
    (Int.cast '' (univ : Set ℤ)) ∪ ⋃ k : ℕ, (B_seg k ∩ Ioo (-((k : ℝ) + 1)) (-(k : ℝ)))
  have hβ_tl : S.IsFutureTimelikeCurve β := by
    refine ⟨hβ_cont, B, ?_, ?_⟩
    · intro a b
      rw [Set.union_inter_distrib_right]
      refine Set.Finite.union ?_ ?_
      · have hsub : (Int.cast '' (univ : Set ℤ)) ∩ Icc a b ⊆ Int.cast '' (Icc ⌊a⌋ ⌈b⌉) := by
          rintro _ ⟨⟨n, -, rfl⟩, h1, h2⟩
          exact ⟨n, ⟨Int.cast_le.mp ((Int.floor_le a).trans h1),
            Int.cast_le.mp (h2.trans (Int.le_ceil b))⟩, rfl⟩
        exact ((Set.finite_Icc ⌊a⌋ ⌈b⌉).image Int.cast).subset hsub
      · set N : ℕ := Nat.ceil (max (-a) 0) + 1
        have hsub : (⋃ k : ℕ, (B_seg k ∩ Ioo (-((k : ℝ) + 1)) (-(k : ℝ)))) ∩ Icc a b ⊆
            ⋃ k ∈ Finset.range N, (B_seg k ∩ Icc (-((k : ℝ) + 1)) (-(k : ℝ))) := by
          intro r ⟨hrU, hrI⟩
          obtain ⟨k, hk⟩ := mem_iUnion.mp hrU
          refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr ?_, hk.1, hk.2.1.le, hk.2.2.le⟩
          have h1 : (k : ℝ) < -a := by linarith [hrI.1, hk.2.2]
          have h2 : (k : ℝ) < (Nat.ceil (max (-a) 0) : ℝ) + 1 := by
            have := Nat.le_ceil (max (-a) 0)
            linarith [le_max_left (-a) 0]
          exact_mod_cast h2
        exact (Finset.finite_toSet (Finset.range N)).biUnion (fun k _ ↦ hBfin k) |>.subset hsub
    · intro c d hcd hdisj
      have hno_int : ∀ n : ℤ, ¬ (c < (n : ℝ) ∧ (n : ℝ) < d) := fun n ⟨h1, h2⟩ ↦
        Set.disjoint_iff.mp hdisj ⟨⟨h1, h2⟩, Or.inl ⟨n, mem_univ _, rfl⟩⟩
      by_cases hc0 : 0 ≤ c
      · have heq : EqOn β η_pos (Icc c d) := fun r hr ↦ hβ_eq_pos r (hc0.trans hr.1)
        have hpos_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ η_pos (Icc c d) :=
          (contMDiff_of_isMIntegralCurve (S.contMDiff_completeTimelikeField hf)
            (S.isMIntegralCurve_completeTimelikeField hf hexh (w 0))).contMDiffOn
        have hpos_tl : ∀ t ∈ Icc c d,
            S.IsFutureTimelike (η_pos t) (mfderivWithin 𝓘(ℝ, ℝ) I η_pos (Icc c d) t (1 : ℝ)) := by
          intro t ht
          have h1 := ((S.isMIntegralCurve_completeTimelikeField hf hexh (w 0) t).hasMFDerivWithinAt
            (s := Icc c d)).mfderivWithin (uniqueDiffOn_Icc hcd t ht).uniqueMDiffWithinAt
          rw [h1]
          change S.IsFutureTimelike (η_pos t) ((1 : ℝ) • S.completeTimelikeField f (η_pos t))
          rw [one_smul]
          exact S.isFutureTimelike_completeTimelikeField f (η_pos t)
        refine ⟨hpos_sm.congr heq, fun t ht ↦ ?_⟩
        rw [heq ht]
        have hmf : mfderivWithin 𝓘(ℝ, ℝ) I β (Icc c d) t =
            mfderivWithin 𝓘(ℝ, ℝ) I η_pos (Icc c d) t :=
          mfderivWithin_congr heq (heq ht)
        rw [hmf]
        exact hpos_tl t ht
      · push Not at hc0
        have hd0 : d ≤ 0 := by
          by_contra hgt; push Not at hgt
          exact hno_int 0 ⟨by simpa using hc0, by simpa using hgt⟩
        set k : ℕ := ⌊-d⌋₊
        have hkd : d ≤ -(k : ℝ) := by have := Nat.floor_le (neg_nonneg.mpr hd0); linarith
        have hck : -((k : ℝ) + 1) ≤ c := by
          by_contra hlt; push Not at hlt
          have h1 : c < ((-(k : ℤ) - 1 : ℤ) : ℝ) := by push_cast; linarith
          have h2 : ((-(k : ℤ) - 1 : ℤ) : ℝ) < d := by
            have := Nat.lt_floor_add_one (-d); push_cast; linarith
          exact hno_int (-(k : ℤ) - 1) ⟨h1, h2⟩
        have heq : EqOn β (η k) (Icc c d) :=
          fun r hr ↦ hβ_eq_seg k r ⟨hck.trans hr.1, hr.2.trans hkd⟩
        have hdisj_k : Disjoint (Ioo c d) (B_seg k) := by
          rw [Set.disjoint_iff]
          intro r ⟨hr1, hr2⟩
          exact Set.disjoint_iff.mp hdisj ⟨hr1, Or.inr (mem_iUnion.mpr
            ⟨k, hr2, hck.trans_lt hr1.1, hr1.2.trans_le hkd⟩)⟩
        obtain ⟨hsm, htl⟩ := hηpiece k c d hck hcd hkd hdisj_k
        refine ⟨hsm.congr heq, fun t ht ↦ ?_⟩
        rw [heq ht]
        have hmf : mfderivWithin 𝓘(ℝ, ℝ) I β (Icc c d) t =
            mfderivWithin 𝓘(ℝ, ℝ) I (η k) (Icc c d) t :=
          mfderivWithin_congr heq (heq ht)
        rw [hmf]
        exact htl t ht
  have hβ_inext : IsInextendibleCurve β := by
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      apply hpos_inext.1
      refine ⟨y, hy.congr' ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      exact hβ_eq_pos t ht
    · rintro ⟨y, hy⟩
      apply hnolim
      refine ⟨y, ?_⟩
      have h1 : Tendsto (fun k : ℕ ↦ β (-(k : ℝ))) atTop (𝓝 y) :=
        hy.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      simpa only [hβ_neg_nat] using h1
  have hβ_disj : ∀ t : ℝ, β t ∉ C := by
    intro t htC
    have ht_fut : β t ∈ S.chronologicalFuture C := by
      by_cases ht0 : 0 < t
      · have hprec : S.ChronologicallyPrecedes (w 0) (β t) :=
          ⟨β, 0, t, by simpa [hβ_eq_pos 0 le_rfl] using hpos0, rfl, hβ_tl.on_Icc ht0⟩
        obtain ⟨c, hcC, hcw⟩ := hfut 0
        exact ⟨c, hcC, hcw.trans hprec⟩
      · push Not at ht0
        set k : ℕ := ⌊-t⌋₊
        have hprec : S.ChronologicallyPrecedes (w (k + 1)) (β t) :=
          ⟨β, -((k + 1 : ℕ) : ℝ), t, hβ_neg_nat (k + 1), rfl, hβ_tl.on_Icc (by
            have := Nat.lt_floor_add_one (-t); push_cast; linarith)⟩
        obtain ⟨c, hcC, hcw⟩ := hfut (k + 1)
        exact ⟨c, hcC, hcw.trans hprec⟩
    rw [S.chronologicalFuture_cauchy_eq hf hexh hC] at ht_fut
    have hgt : 0 < S.cauchyTime hf hexh hC (β t) := ht_fut
    have heq0 : S.cauchyTime hf hexh hC (β t) = 0 :=
      (S.cauchyTime_eq_zero_iff hf hexh hC _).mpr htC
    linarith
  obtain ⟨t, htC, -⟩ := hC β hβ_tl hβ_inext
  exact hβ_disj t htC

/-! ### 2. Whitehead half-ball and uniform `completeMetric` bound -/

section HalfBall

variable {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q)

/-- Open half-radius coordinate ellipsoid inside `W.coordSet`. -/
def WhiteheadNbhd.halfCoordSet : Set E :=
  {x : E | eucNormSq (x - extChartAt I q q) < (W.ρ / 2) ^ 2}

/-- Closed half-radius coordinate ellipsoid inside `W.coordSet`. -/
def WhiteheadNbhd.closedHalfCoordSet : Set E :=
  {x : E | eucNormSq (x - extChartAt I q q) ≤ (W.ρ / 2) ^ 2}

/-- Open half-radius Whitehead neighborhood in `M`. -/
def WhiteheadNbhd.halfSet : Set M :=
  (extChartAt I q).symm '' W.halfCoordSet

lemma WhiteheadNbhd.isOpen_halfCoordSet : IsOpen W.halfCoordSet :=
  isOpen_lt (continuous_eucNormSq.comp (continuous_id.sub continuous_const)) continuous_const

lemma WhiteheadNbhd.halfCoordSet_subset_closed : W.halfCoordSet ⊆ W.closedHalfCoordSet :=
  fun _ hx ↦ by change eucNormSq _ ≤ _; exact le_of_lt hx

lemma WhiteheadNbhd.closedHalfCoordSet_subset_coordSet : W.closedHalfCoordSet ⊆ W.coordSet := by
  intro x hx
  change eucNormSq (x - extChartAt I q q) < W.ρ ^ 2
  have h1 : (W.ρ / 2) ^ 2 < W.ρ ^ 2 := by nlinarith [W.hρ]
  exact lt_of_le_of_lt hx h1

lemma WhiteheadNbhd.halfCoordSet_subset_coordSet : W.halfCoordSet ⊆ W.coordSet :=
  W.halfCoordSet_subset_closed.trans W.closedHalfCoordSet_subset_coordSet

lemma WhiteheadNbhd.center_mem_halfCoordSet : extChartAt I q q ∈ W.halfCoordSet := by
  change eucNormSq (extChartAt I q q - extChartAt I q q) < (W.ρ / 2) ^ 2
  rw [sub_self, (eucNormSq_eq_zero_iff (0 : E)).mpr rfl]
  exact sq_pos_of_pos (half_pos W.hρ)

lemma WhiteheadNbhd.isCompact_closedHalfCoordSet : IsCompact W.closedHalfCoordSet := by
  obtain ⟨c₁, c₂, hc₁, _, hbds⟩ := exists_eucNormSq_bounds (E := E)
  have hclosed : IsClosed W.closedHalfCoordSet :=
    isClosed_le (continuous_eucNormSq.comp (continuous_id.sub continuous_const)) continuous_const
  have hsub : W.closedHalfCoordSet ⊆
    closedBall (extChartAt I q q) (Real.sqrt ((W.ρ / 2) ^ 2 / c₁)) := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm]
    have h1 : c₁ * ‖x - extChartAt I q q‖ ^ 2 ≤ (W.ρ / 2) ^ 2 := (hbds _).1.trans hx
    have h2 : ‖x - extChartAt I q q‖ ^ 2 ≤ (W.ρ / 2) ^ 2 / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt h2
  exact (isCompact_closedBall _ _).of_isClosed_subset hclosed hsub

lemma WhiteheadNbhd.mem_halfSet_iff [I.Boundaryless] {p : M} :
    p ∈ W.halfSet ↔ p ∈ (chartAt H q).source ∧ extChartAt I q p ∈ W.halfCoordSet := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hxt : x ∈ (extChartAt I q).target :=
      W.coordSet_subset_target (W.halfCoordSet_subset_coordSet hx)
    refine ⟨?_, by rwa [(extChartAt I q).right_inv hxt]⟩
    simpa [extChartAt_source] using (extChartAt I q).map_target hxt
  · rintro ⟨hp, hx⟩
    have hps : p ∈ (extChartAt I q).source := by simpa [extChartAt_source] using hp
    exact ⟨extChartAt I q p, hx, (extChartAt I q).left_inv hps⟩

lemma WhiteheadNbhd.isOpen_halfSet [I.Boundaryless] : IsOpen W.halfSet := by
  have hEq : W.halfSet = (extChartAt I q).source ∩ extChartAt I q ⁻¹' W.halfCoordSet := by
    ext p; rw [W.mem_halfSet_iff, extChartAt_source, mem_inter_iff, mem_preimage]
  rw [hEq]
  exact (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q)
    W.isOpen_halfCoordSet

lemma WhiteheadNbhd.center_mem_halfSet [I.Boundaryless] : q ∈ W.halfSet :=
  W.mem_halfSet_iff.mpr ⟨mem_chart_source H q, W.center_mem_halfCoordSet⟩

lemma WhiteheadNbhd.halfSet_subset_set : W.halfSet ⊆ W.set :=
  image_mono W.halfCoordSet_subset_coordSet

omit [FiniteDimensional ℝ E] in
private lemma contMDiffAt_trivFrame_gh {x₀ y : M} (b : E)
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    CMDiffAt ∞ (T% (fun z : M ↦ (trivializationAt E (TangentSpace I) x₀).symmL ℝ z b)) y := by
  rw [(trivializationAt E (TangentSpace I) x₀).contMDiffAt_section_iff hy]
  refine (contMDiffAt_const (c := b)).congr_of_eventuallyEq ?_
  filter_upwards [(trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds hy] with z hz
  simp [Trivialization.symmL_apply _ hz, Trivialization.apply_mk_symm _ hz]

/-- Limit of `S.metricInCoord q (xn n) (un n) (wn n)` along convergent coordinate sequences
`xn → x ∈ (extChartAt I q).target`, `un → u`, `wn → w`, proved directly by basis expansion
(avoiding triple-product `NormedAddCommGroup` topology unification). -/
private lemma tendsto_metricInCoord_of_tendsto [I.Boundaryless] {S : Spacetime I M} {q : M}
    {xn un wn : ℕ → E} {x u w : E} (hx : x ∈ (extChartAt I q).target)
    (hxn : Tendsto xn atTop (𝓝 x)) (hun : Tendsto un atTop (𝓝 u)) (hwn : Tendsto wn atTop (𝓝 w)) :
    Tendsto (fun n ↦ S.metricInCoord q (xn n) (un n) (wn n)) atTop
      (𝓝 (S.metricInCoord q x u w)) := by
  let bas := Module.finBasis ℝ E
  have hexp (z a b : E) : S.metricInCoord q z a b =
      ∑ i, ∑ j, (bas.repr a i * bas.repr b j) * S.metricInCoord q z (bas i) (bas j) := by
    conv_lhs => rw [← bas.sum_repr a, ← bas.sum_repr b]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hEq : (fun n ↦ S.metricInCoord q (xn n) (un n) (wn n)) =
      fun n ↦ ∑ i, ∑ j, (bas.repr (un n) i * bas.repr (wn n) j) *
        S.metricInCoord q (xn n) (bas i) (bas j) := funext fun n ↦ hexp _ _ _
  rw [hEq, hexp x u w]
  refine tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ ?_
  have h1 : Tendsto (fun n ↦ bas.repr (un n) i) atTop (𝓝 (bas.repr u i)) :=
    ((LinearMap.toContinuousLinearMap (bas.coord i)).continuous.tendsto u).comp hun
  have h2 : Tendsto (fun n ↦ bas.repr (wn n) j) atTop (𝓝 (bas.repr w j)) :=
    ((LinearMap.toContinuousLinearMap (bas.coord j)).continuous.tendsto w).comp hwn
  have h3 : Tendsto (fun n ↦ S.metricInCoord q (xn n) (bas i) (bas j)) atTop
      (𝓝 (S.metricInCoord q x (bas i) (bas j))) :=
    ((((((S.contDiffOn_metricInCoord q).clm_apply (contDiffOn_const (c := bas i))).clm_apply
      (contDiffOn_const (c := bas j))).continuousOn).continuousAt
      ((isOpen_extChartAt_target q).mem_nhds hx)).tendsto).comp hxn
  exact (h1.mul h2).mul h3

/-- Continuity of the coordinate time-orientation vector `z ↦ triv (T (φ⁻¹ z))` at any point of
`(extChartAt I q).target`, proved directly via `Trivialization.continuousOn` (no `whnf` blowup). -/
private lemma continuousAt_coordTimeOrientation (S : Spacetime I M) [I.Boundaryless] (q : M)
    {x : E} (hx : x ∈ (extChartAt I q).target) :
    ContinuousAt (fun z : E ↦
      (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ
        ((extChartAt I q).symm z) (S.timeOrientation ((extChartAt I q).symm z))) x := by
  let φ := extChartAt I q
  let e := trivializationAt E (TangentSpace I) q
  have hbase : φ.symm x ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using φ.map_target hx
  have hsec_cont : Continuous (fun p : M ↦ (⟨p, S.timeOrientation p⟩ : TangentBundle I M)) :=
    S.timeOrientation_contMDiff.continuous
  have he_at : ContinuousAt (fun p : M ↦ (e ⟨p, S.timeOrientation p⟩).2) (φ.symm x) :=
    continuous_snd.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (by rwa [e.source_eq]))).comp
        hsec_cont.continuousAt)
  have hcomp : ContinuousAt (fun z : E ↦ (e ⟨φ.symm z, S.timeOrientation (φ.symm z)⟩).2) x :=
    he_at.comp ((continuousOn_extChartAt_symm q).continuousAt
      ((isOpen_extChartAt_target q).mem_nhds hx))
  refine hcomp.congr (Filter.eventually_of_mem ((isOpen_extChartAt_target q).mem_nhds hx) fun z hz ↦
    ?_)
  have hzb : φ.symm z ∈ e.baseSet := by
    simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using φ.map_target hz
  exact (e.continuousLinearMapAt_apply_of_mem ℝ hzb _).symm

/-- On the compact half-ball `W.closedHalfCoordSet`, the complete Riemannian inner product is
uniformly dominated by a multiple of the coordinate Euclidean norm squared, yielding a positive
lower bound `c_W > 0` relating `W.ℓ` to `completeMetric` speed. -/
theorem WhiteheadNbhd.exists_completeMetric_time_ratio [I.Boundaryless]
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ∃ cW : ℝ, 0 < cW ∧
      ∀ x ∈ W.closedHalfCoordSet, ∀ v : E,
        S.completeInner f ((extChartAt I q).symm x)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v) ≤
        (W.cTime / cW) ^ 2 * ‖v‖ ^ 2 := by
  let φ := extChartAt I q
  let e := trivializationAt E (TangentSpace I) q
  let bas := Module.finBasis ℝ E
  obtain ⟨c₁, c₂, hc₁, _, hbds⟩ := exists_eucNormSq_bounds (E := E)
  have hcont_entry (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun x ↦ S.completeInner f (φ.symm x)
        (e.symmL ℝ (φ.symm x) (bas i)) (e.symmL ℝ (φ.symm x) (bas j)))
        W.closedHalfCoordSet := by
    intro x₀ hx₀
    have hxt : x₀ ∈ φ.target := W.coordSet_subset_target (W.closedHalfCoordSet_subset_coordSet hx₀)
    have hbase : φ.symm x₀ ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using φ.map_target hxt
    have hhi : ContMDiffAt I 𝓘(ℝ) ∞ (fun p ↦ S.completeInner f p
        (e.symmL ℝ p (bas i)) (e.symmL ℝ p (bas j))) (φ.symm x₀) :=
      contMDiffAt_bilinear_apply ((S.completeMetric f hf).contMDiff (φ.symm x₀))
        (contMDiffAt_trivFrame_gh (I := I) (bas i) hbase)
        (contMDiffAt_trivFrame_gh (I := I) (bas j) hbase)
    have hφs : ContinuousAt φ.symm x₀ :=
      (continuousOn_extChartAt_symm q).continuousAt ((isOpen_extChartAt_target q).mem_nhds hxt)
    exact (hhi.continuousAt.comp hφs).continuousWithinAt
  have hentry_bd (i j : Fin (Module.finrank ℝ E)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ W.closedHalfCoordSet,
        |S.completeInner f (φ.symm x) (e.symmL ℝ (φ.symm x) (bas i))
          (e.symmL ℝ (φ.symm x) (bas j))| ≤ M := by
    obtain ⟨M, hM⟩ := W.isCompact_closedHalfCoordSet.exists_bound_of_continuousOn (hcont_entry i j)
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦
      (Real.norm_eq_abs _ ▸ hM x hx).trans (le_max_left _ _)⟩
  set M_sum : ℝ := ∑ i, ∑ j, (hentry_bd i j).choose
  have hM_nonneg : 0 ≤ M_sum :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hentry_bd i j).choose_spec.1
  set K : ℝ := Real.sqrt (M_sum * c₂ + 1)
  have hK_pos : 0 < K := Real.sqrt_pos.mpr (by nlinarith [hc₁, (hbds 0).1])
  refine ⟨W.cTime / K, div_pos W.hcTime hK_pos, fun x hx v ↦ ?_⟩
  have hratio : W.cTime / (W.cTime / K) = K := by field_simp [W.hcTime.ne', hK_pos.ne']
  rw [hratio]
  have hKsq : K ^ 2 = M_sum * c₂ + 1 := Real.sq_sqrt (by nlinarith [hc₁, (hbds 0).1])
  rw [hKsq]
  -- Expand `v = ∑ i, bas.repr v i • bas i`.
  have hexp : S.completeInner f (φ.symm x) (e.symmL ℝ (φ.symm x) v) (e.symmL ℝ (φ.symm x) v) =
      ∑ i, ∑ j, (bas.repr v i * bas.repr v j) *
        S.completeInner f (φ.symm x) (e.symmL ℝ (φ.symm x) (bas i))
          (e.symmL ℝ (φ.symm x) (bas j)) := by
    conv_lhs => rw [← bas.sum_repr v]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hcoord_le (i : Fin (Module.finrank ℝ E)) : |bas.repr v i| ≤ Real.sqrt (eucNormSq v) := by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    rw [sq]
    exact Finset.single_le_sum (f := fun j ↦ bas.repr v j * bas.repr v j)
      (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
  have habs : S.completeInner f (φ.symm x) (e.symmL ℝ (φ.symm x) v) (e.symmL ℝ (φ.symm x) v) ≤
      M_sum * eucNormSq v := by
    rw [hexp]
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    have hstep : ∀ i, |∑ j, (bas.repr v i * bas.repr v j) *
        S.completeInner f (φ.symm x) (e.symmL ℝ (φ.symm x) (bas i))
          (e.symmL ℝ (φ.symm x) (bas j))| ≤
        ∑ j, (hentry_bd i j).choose * eucNormSq v := fun i ↦ by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have h1 : |bas.repr v i| * |bas.repr v j| ≤ eucNormSq v := by
        calc |bas.repr v i| * |bas.repr v j|
            ≤ Real.sqrt (eucNormSq v) * Real.sqrt (eucNormSq v) :=
              mul_le_mul (hcoord_le i) (hcoord_le j) (abs_nonneg _) (Real.sqrt_nonneg _)
          _ = eucNormSq v := Real.mul_self_sqrt (eucNormSq_nonneg v)
      have h2 := (hentry_bd i j).choose_spec.2 x hx
      calc |bas.repr v i| * |bas.repr v j| *
            |S.completeInner f (φ.symm x) (e.symmL ℝ (φ.symm x) (bas i))
              (e.symmL ℝ (φ.symm x) (bas j))|
          ≤ eucNormSq v * (hentry_bd i j).choose :=
            mul_le_mul h1 h2 (abs_nonneg _) (eucNormSq_nonneg v)
        _ = (hentry_bd i j).choose * eucNormSq v := mul_comm _ _
    calc ∑ i, |∑ j, (bas.repr v i * bas.repr v j) *
          S.completeInner f (φ.symm x) (e.symmL ℝ (φ.symm x) (bas i))
            (e.symmL ℝ (φ.symm x) (bas j))|
        ≤ ∑ i, ∑ j, (hentry_bd i j).choose * eucNormSq v := Finset.sum_le_sum fun i _ ↦ hstep i
      _ = M_sum * eucNormSq v := by simp only [M_sum, Finset.sum_mul]
  calc S.completeInner f (φ.symm x) (e.symmL ℝ (φ.symm x) v) (e.symmL ℝ (φ.symm x) v)
      ≤ M_sum * eucNormSq v := habs
    _ ≤ M_sum * (c₂ * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left (hbds v).2 hM_nonneg
    _ ≤ (M_sum * c₂ + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]

end HalfBall

/-! ### 3. `completeMetric`-arclength reparametrization of piecewise smooth timelike curves -/

/-- A 1-Lipschitz curve `σ : ℝ → M` (in `completeMetricSpace S f hf`) from `x₀` to `x₁` over
`[0, L]` (`L > 0`) that is strictly chronologically increasing on `[0, L]`, has future timelike
logarithm inside every `WhiteheadNbhd` along subintervals of `[0, L]`, and satisfies a uniform
lower bound on `W.ℓ` growth inside each `WhiteheadNbhd.halfSet`. -/
structure UnitSpeedTimelike [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    (S : Spacetime I M) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x₀ x₁ : M) where
  σ : ℝ → M
  L : ℝ
  hL : 0 < L
  h0 : σ 0 = x₀
  hL_eq : σ L = x₁
  hlip : letI := S.completeMetricSpace f hf; ∀ u w : ℝ, dist (σ u) (σ w) ≤ |u - w|
  hprec : ∀ u w : ℝ, 0 ≤ u → u < w → w ≤ L → S.ChronologicallyPrecedes (σ u) (σ w)
  hlog : ∀ {q : M} (W : S.WhiteheadNbhd q) {u w : ℝ}, 0 ≤ u → u < w → w ≤ L →
    (∀ r ∈ Icc u w, σ r ∈ W.set) →
    W.IsCoordFutureTimelike (extChartAt I q (σ u))
      (W.log (extChartAt I q (σ u)) (extChartAt I q (σ w)))
  htime : ∀ {q : M} (W : S.WhiteheadNbhd q) {cW : ℝ}, 0 < cW →
    (∀ x ∈ W.closedHalfCoordSet, ∀ v : E,
      S.completeInner f ((extChartAt I q).symm x)
        ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v)
        ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v) ≤
      (W.cTime / cW) ^ 2 * ‖v‖ ^ 2) →
    ∀ {u w : ℝ}, 0 ≤ u → u ≤ w → w ≤ L → (∀ r ∈ Icc u w, σ r ∈ W.halfSet) →
    cW * (w - u) ≤ W.ℓ (extChartAt I q (σ w)) - W.ℓ (extChartAt I q (σ u))

/-- On a single smooth future timelike piece `[c, d]`, the `completeMetric` speed function is
continuous and strictly positive, so `pathELength` is finite, Lipschitz, strictly increasing,
dominates `dist`, and is dominated by `W.ℓ` inside any Whitehead half-ball. -/
private lemma smooth_piece_pathELength_props [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [I.Boundaryless]
    {S : Spacetime I M} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {γ : ℝ → M} {c d : ℝ} (hcd : c < d)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc c d))
    (htl : ∀ t ∈ Icc c d,
      S.IsFutureTimelike (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ))) :
    letI : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(S.completeMetric f hf).toRiemannianMetric⟩
    let : MetricSpace M := S.completeMetricSpace f hf
    pathELength I γ c d ≠ ⊤ ∧
    ContinuousOn (fun t ↦ (pathELength I γ c t).toReal) (Icc c d) ∧
    (∀ t₁ ∈ Icc c d, ∀ t₂ ∈ Icc c d, t₁ < t₂ →
      (pathELength I γ c t₁).toReal < (pathELength I γ c t₂).toReal) ∧
    (∀ t₁ ∈ Icc c d, ∀ t₂ ∈ Icc c d, t₁ ≤ t₂ →
      dist (γ t₁) (γ t₂) ≤ (pathELength I γ t₁ t₂).toReal) ∧
    (∀ {q : M} (W : S.WhiteheadNbhd q) {cW : ℝ}, 0 < cW →
      (∀ x ∈ W.closedHalfCoordSet, ∀ v : E,
        S.completeInner f ((extChartAt I q).symm x)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v) ≤
        (W.cTime / cW) ^ 2 * ‖v‖ ^ 2) →
      ∀ {t₁ t₂ : ℝ}, c ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ d → (∀ r ∈ Icc t₁ t₂, γ r ∈ W.halfSet) →
      cW * (pathELength I γ t₁ t₂).toReal ≤
        W.ℓ (extChartAt I q (γ t₂)) - W.ℓ (extChartAt I q (γ t₁))) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : T3Space M := inferInstance
  let : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(S.completeMetric f hf).toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (fun z : M ↦ TangentSpace I z) :=
    ⟨(S.completeMetric f hf).inner, (S.completeMetric f hf).contMDiff.continuous, fun _ _ _ ↦ rfl⟩
  let : MetricSpace M := S.completeMetricSpace f hf
  -- Speed function `spd t := √(completeInner f (γ t) (γ' t) (γ' t))` on `Icc c d`.
  let spd : ℝ → ℝ := fun t ↦
    Real.sqrt (S.completeInner f (γ t)
      (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ))
      (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ)))
  have hspd_eq_enorm : ∀ t ∈ Icc c d,
      ‖mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ)‖ₑ = ENNReal.ofReal (spd t) := fun t _ ↦ by
    set v : TangentSpace I (γ t) := mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ)
    have hsq : ‖v‖ ^ 2 = S.completeInner f (γ t) v v := by
      rw [← real_inner_self_eq_norm_sq]; rfl
    have hnorm : ‖v‖ = spd t := by
      dsimp only [spd]
      rw [← hsq, Real.sqrt_sq (norm_nonneg v)]
    rw [eNorm_eq_nnNorm, ← hnorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg v)]
    rfl
  have hspd_pos : ∀ t ∈ Icc c d, 0 < spd t := fun t ht ↦
    Real.sqrt_pos.mpr (S.completeInner_pos f (γ t) _ (htl t ht).1.ne_zero)
  have hspd_cont : ContinuousOn spd (Icc c d) := by
    intro t₀ ht₀
    set p₀ := γ t₀
    let φ := extChartAt I p₀
    let e := trivializationAt E (TangentSpace I) p₀
    have hγ_cont : ContinuousOn γ (Icc c d) := hsm.continuousOn
    have hmem_nhds : {t : ℝ | γ t ∈ (chartAt H p₀).source} ∈ 𝓝[Icc c d] t₀ :=
      (hγ_cont t₀ ht₀).eventually ((chartAt H p₀).open_source.mem_nhds (mem_chart_source H p₀))
    have hα_sm : ContDiffOn ℝ ∞ (φ ∘ γ) (Icc c d ∩ γ ⁻¹' (chartAt H p₀).source) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (φ ∘ γ) (Icc c d ∩ γ ⁻¹' (chartAt H p₀).source) :=
        (contMDiffOn_extChartAt (I := I) (x := p₀)).comp (hsm.mono inter_subset_left)
          (fun t ht ↦ by simpa [φ, extChartAt_source] using ht.2)
      rwa [contMDiffOn_iff_contDiffOn] at h1
    rw [Metric.mem_nhdsWithin_iff] at hmem_nhds
    obtain ⟨δ, hδ, hδsub⟩ := hmem_nhds
    set a' := max c (t₀ - δ / 2)
    set b' := min d (t₀ + δ / 2)
    have ha'b' : a' < b' := by
      rcases lt_or_eq_of_le ht₀.1 with h1 | h1
      · have hlt : a' < t₀ := max_lt h1 (by linarith)
        exact hlt.trans_le (le_min ht₀.2 (by linarith))
      · have heq : a' = c := by dsimp [a']; rw [← h1]; exact max_eq_left (by linarith)
        rw [heq]; exact lt_min hcd (by linarith)
    have hsub_ball : Icc a' b' ⊆ Icc c d ∩ γ ⁻¹' (chartAt H p₀).source := fun t ht ↦ by
      have htc : t ∈ Icc c d := ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
      have htb : t ∈ ball t₀ δ := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right c _).trans ht.1],
          by linarith [ht.2.trans (min_le_right d _)]⟩
      exact ⟨htc, hδsub ⟨htb, htc⟩⟩
    have hα_sm' : ContDiffOn ℝ ∞ (φ ∘ γ) (Icc a' b') := hα_sm.mono hsub_ball
    have hvel_cont : ContinuousOn (fun t ↦ derivWithin (φ ∘ γ) (Icc a' b') t) (Icc a' b') := by
      have h1 := (hα_sm'.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : ℕ∞ω))).continuousOn_fderivWithin
        (uniqueDiffOn_Icc ha'b') le_rfl
      have h2 : ContinuousOn (fun t ↦ fderivWithin ℝ (φ ∘ γ) (Icc a' b') t (1 : ℝ)) (Icc a' b') :=
        h1.clm_apply continuousOn_const
      refine h2.congr fun t ht ↦ ?_
      exact (fderivWithin_derivWithin (f := φ ∘ γ) (s := Icc a' b') (x := t)).symm
    have hinner_cont : ContinuousOn (fun t ↦ S.completeInner f (γ t)
        (e.symmL ℝ (γ t) (derivWithin (φ ∘ γ) (Icc a' b') t))
        (e.symmL ℝ (γ t) (derivWithin (φ ∘ γ) (Icc a' b') t))) (Icc a' b') := by
      let bas := Module.finBasis ℝ E
      have hEq : ∀ t ∈ Icc a' b', S.completeInner f (γ t)
          (e.symmL ℝ (γ t) (derivWithin (φ ∘ γ) (Icc a' b') t))
          (e.symmL ℝ (γ t) (derivWithin (φ ∘ γ) (Icc a' b') t)) =
          ∑ i, ∑ j, (bas.repr (derivWithin (φ ∘ γ) (Icc a' b') t) i *
            bas.repr (derivWithin (φ ∘ γ) (Icc a' b') t) j) *
            S.completeInner f (γ t) (e.symmL ℝ (γ t) (bas i)) (e.symmL ℝ (γ t) (bas j)) := by
        intro t _
        conv_lhs => rw [← bas.sum_repr (derivWithin (φ ∘ γ) (Icc a' b') t)]
        simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      refine ContinuousOn.congr ?_ hEq
      refine continuousOn_finsetSum Finset.univ fun i _ ↦
        continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
      have hci : ContinuousOn (fun t ↦
        bas.repr (derivWithin (φ ∘ γ) (Icc a' b') t) i) (Icc a' b') :=
        (LinearMap.toContinuousLinearMap (bas.coord i)).continuous.comp_continuousOn hvel_cont
      have hcj : ContinuousOn (fun t ↦
        bas.repr (derivWithin (φ ∘ γ) (Icc a' b') t) j) (Icc a' b') :=
        (LinearMap.toContinuousLinearMap (bas.coord j)).continuous.comp_continuousOn hvel_cont
      have hbij : ContinuousOn (fun t ↦ S.completeInner f (γ t)
          (e.symmL ℝ (γ t) (bas i)) (e.symmL ℝ (γ t) (bas j))) (Icc a' b') := fun t ht ↦ by
        have hbase : γ t ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet] using (hsub_ball ht).2
        have hcm : ContMDiffAt I 𝓘(ℝ) ∞ (fun p ↦ S.completeInner f p
            (e.symmL ℝ p (bas i)) (e.symmL ℝ p (bas j))) (γ t) :=
          contMDiffAt_bilinear_apply ((S.completeMetric f hf).contMDiff (γ t))
            (contMDiffAt_trivFrame_gh (I := I) (bas i) hbase)
            (contMDiffAt_trivFrame_gh (I := I) (bas j) hbase)
        exact hcm.continuousAt.comp_continuousWithinAt ((hγ_cont t (hsub_ball ht).1).mono
          (fun r hr ↦ (hsub_ball hr).1))
      exact (hci.mul hcj).mul hbij
    have hspd_eq : EqOn spd (fun t ↦ Real.sqrt (S.completeInner f (γ t)
        (e.symmL ℝ (γ t) (derivWithin (φ ∘ γ) (Icc a' b') t))
        (e.symmL ℝ (γ t) (derivWithin (φ ∘ γ) (Icc a' b') t)))) (Icc a' b') := by
      intro t ht
      have htc : t ∈ Icc c d := (hsub_ball ht).1
      have hsrc : γ t ∈ (chartAt H p₀).source := (hsub_ball ht).2
      have hbase : γ t ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc
      have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ (γ t) (e.continuousLinearMapAt ℝ (γ t)) := by
        refine (hasMFDerivAt_extChartAt (I := I) hsrc).congr_mfderiv ?_
        ext w
        rw [mfderiv_chartAt_eq_tangentCoordChange hsrc,
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsrc]
      have hγ_md := (hsm.mdifferentiableOn (by simp) t htc).hasMFDerivWithinAt.mono
        (fun r hr ↦ (hsub_ball hr).1)
      have hcomp := hφ_md.comp_hasMFDerivWithinAt t hγ_md
      have hfd : HasFDerivWithinAt (φ ∘ γ)
          ((e.continuousLinearMapAt ℝ (γ t)).comp (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t))
          (Icc a' b') t := hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hcomp
      have hdv : derivWithin (φ ∘ γ) (Icc a' b') t =
          e.continuousLinearMapAt ℝ (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ)) :=
        hfd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha'b' t ht)
      have hsym : e.symmL ℝ (γ t) (derivWithin (φ ∘ γ) (Icc a' b') t) =
          mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ) := by
        rw [hdv, Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase]
        exact e.symm_apply_apply_mk hbase _
      dsimp only [spd]
      rw [hsym]
    have ht₀_in : t₀ ∈ Icc a' b' := ⟨max_le ht₀.1 (by linarith), le_min ht₀.2 (by linarith)⟩
    have hcont_sub : ContinuousWithinAt spd (Icc a' b') t₀ :=
      (Real.continuous_sqrt.comp_continuousOn hinner_cont t₀ ht₀_in).congr hspd_eq (hspd_eq ht₀_in)
    have hmem_sub : Icc a' b' ∈ 𝓝[Icc c d] t₀ := by
      rw [Metric.mem_nhdsWithin_iff]
      refine ⟨δ / 2, half_pos hδ, fun t ⟨htb, htc⟩ ↦ ?_⟩
      rw [mem_ball, Real.dist_eq, abs_lt] at htb
      exact ⟨max_le htc.1 (by linarith), le_min htc.2 (by linarith)⟩
    exact hcont_sub.mono_of_mem_nhdsWithin hmem_sub
  -- Compactness of `Icc c d` gives uniform bounds `0 < m₀ ≤ spd t ≤ M₀`.
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hspd_cont
  have hM₀_nn : 0 ≤ M₀ := (Real.sqrt_nonneg _).trans ((le_abs_self _).trans
    (by simpa [Real.norm_eq_abs] using hM₀ c ⟨le_rfl, hcd.le⟩))
  obtain ⟨t_min, ht_min, hmin_le⟩ := isCompact_Icc.exists_isMinOn ⟨c, le_rfl, hcd.le⟩ hspd_cont
  set m₀ : ℝ := spd t_min
  have hm₀_pos : 0 < m₀ := hspd_pos t_min ht_min
  -- Helper: for any `c ≤ t₁ ≤ t₂ ≤ d`, `pathELength I γ t₁ t₂ = ∫⁻ t in Icc t₁ t₂, ENNReal.ofReal
  -- (spd t)`.
  have hlen_eq : ∀ {t₁ t₂ : ℝ}, c ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ d →
      pathELength I γ t₁ t₂ = ∫⁻ t in Icc t₁ t₂, ENNReal.ofReal (spd t) := by
    intro t₁ t₂ h1 h12 h2
    rw [pathELength_eq_lintegral_mfderiv_Ioo, ← restrict_Ioo_eq_restrict_Icc]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have htc : t ∈ Ioo c d := ⟨h1.trans_lt ht.1, ht.2.trans_le h2⟩
    have hmf : mfderiv 𝓘(ℝ, ℝ) I γ t = mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t :=
      (mfderivWithin_of_mem_nhds (Icc_mem_nhds htc.1 htc.2)).symm
    rw [hmf]
    exact hspd_eq_enorm t ⟨htc.1.le, htc.2.le⟩
  have hlen_le : ∀ {t₁ t₂ : ℝ}, c ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ d →
      pathELength I γ t₁ t₂ ≤ ENNReal.ofReal (M₀ * (t₂ - t₁)) := by
    intro t₁ t₂ h1 h12 h2
    rw [hlen_eq h1 h12 h2]
    calc ∫⁻ t in Icc t₁ t₂, ENNReal.ofReal (spd t)
        ≤ ∫⁻ _ in Icc t₁ t₂, ENNReal.ofReal M₀ := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM₀ t ⟨h1.trans ht.1,
            ht.2.trans h2⟩)
      _ = ENNReal.ofReal M₀ * volume (Icc t₁ t₂) := setLIntegral_const _ _
      _ = ENNReal.ofReal M₀ * ENNReal.ofReal (t₂ - t₁) := by rw [Real.volume_Icc]
      _ = ENNReal.ofReal (M₀ * (t₂ - t₁)) := (ENNReal.ofReal_mul hM₀_nn).symm
  have hlen_ge : ∀ {t₁ t₂ : ℝ}, c ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ d →
      ENNReal.ofReal (m₀ * (t₂ - t₁)) ≤ pathELength I γ t₁ t₂ := by
    intro t₁ t₂ h1 h12 h2
    rw [hlen_eq h1 h12 h2]
    calc ENNReal.ofReal (m₀ * (t₂ - t₁))
        = ENNReal.ofReal m₀ * ENNReal.ofReal (t₂ - t₁) := ENNReal.ofReal_mul hm₀_pos.le
      _ = ENNReal.ofReal m₀ * volume (Icc t₁ t₂) := by rw [Real.volume_Icc]
      _ = ∫⁻ _ in Icc t₁ t₂, ENNReal.ofReal m₀ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ t in Icc t₁ t₂, ENNReal.ofReal (spd t) := by
          refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ENNReal.ofReal_le_ofReal ?_
          exact hmin_le ⟨h1.trans ht.1, ht.2.trans h2⟩
  have hfin_cd : pathELength I γ c d ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hlen_le le_rfl hcd.le le_rfl)
  refine ⟨hfin_cd, ?_, ?_, ?_, ?_⟩
  · -- Continuity of `t ↦ (pathELength I γ c t).toReal` via `M₀`-Lipschitz bound!
    rw [Metric.continuousOn_iff]
    intro t₁ ht₁ ε hε
    refine ⟨ε / (M₀ + 1), div_pos hε (by linarith), fun t₂ ht₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hdiff_le : |(pathELength I γ c t₂).toReal - (pathELength I γ c t₁).toReal| ≤
        M₀ * |t₂ - t₁| := by
      rcases le_total t₁ t₂ with hle | hle
      · have hadd := pathELength_add (I := I) (γ := γ) ht₁.1 hle
        have hfin1 : pathELength I γ c t₁ ≠ ⊤ :=
          ne_top_of_le_ne_top hfin_cd (pathELength_mono le_rfl ht₁.2)
        have hfin12 : pathELength I γ t₁ t₂ ≠ ⊤ :=
          ne_top_of_le_ne_top hfin_cd (pathELength_mono ht₁.1 ht₂.2)
        rw [← hadd, ENNReal.toReal_add hfin1 hfin12, add_sub_cancel_left,
          abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (ENNReal.toReal_le_toReal hfin12 ENNReal.ofReal_ne_top).mpr (hlen_le ht₁.1 hle ht₂.2)
          |>.trans_eq (ENNReal.toReal_ofReal (mul_nonneg hM₀_nn (sub_nonneg.mpr hle)))
      · have hadd := pathELength_add (I := I) (γ := γ) ht₂.1 hle
        have hfin2 : pathELength I γ c t₂ ≠ ⊤ :=
          ne_top_of_le_ne_top hfin_cd (pathELength_mono le_rfl ht₂.2)
        have hfin21 : pathELength I γ t₂ t₁ ≠ ⊤ :=
          ne_top_of_le_ne_top hfin_cd (pathELength_mono ht₂.1 ht₁.2)
        rw [← hadd, ENNReal.toReal_add hfin2 hfin21, sub_add_cancel_left, abs_neg,
          abs_of_nonneg ENNReal.toReal_nonneg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (ENNReal.toReal_le_toReal hfin21 ENNReal.ofReal_ne_top).mpr (hlen_le ht₂.1 hle ht₁.2)
          |>.trans_eq (ENNReal.toReal_ofReal (mul_nonneg hM₀_nn (sub_nonneg.mpr hle)))
    calc |(pathELength I γ c t₂).toReal - (pathELength I γ c t₁).toReal|
        ≤ M₀ * |t₂ - t₁| := hdiff_le
      _ ≤ M₀ * (ε / (M₀ + 1)) := mul_le_mul_of_nonneg_left hdist.le hM₀_nn
      _ < (M₀ + 1) * (ε / (M₀ + 1)) := by nlinarith [div_pos hε (show 0 < M₀ + 1 by linarith)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  · -- Strict monotonicity!
    intro t₁ ht₁ t₂ ht₂ hlt
    have hadd := pathELength_add (I := I) (γ := γ) ht₁.1 hlt.le
    have hfin1 : pathELength I γ c t₁ ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_cd (pathELength_mono le_rfl ht₁.2)
    have hfin12 : pathELength I γ t₁ t₂ ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_cd (pathELength_mono ht₁.1 ht₂.2)
    rw [← hadd, ENNReal.toReal_add hfin1 hfin12]
    have hpos : 0 < (pathELength I γ t₁ t₂).toReal := by
      have hge := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin12).mpr
        (hlen_ge ht₁.1 hlt.le ht₂.2)
      rw [ENNReal.toReal_ofReal (mul_nonneg hm₀_pos.le (sub_nonneg.mpr hlt.le))] at hge
      exact lt_of_lt_of_le (mul_pos hm₀_pos (sub_pos.mpr hlt)) hge
    linarith
  · -- `dist (γ t₁) (γ t₂) ≤ (pathELength I γ t₁ t₂).toReal`!
    intro t₁ ht₁ t₂ ht₂ hle
    have h1 : riemannianEDist I (γ t₁) (γ t₂) ≤ pathELength I γ t₁ t₂ :=
      riemannianEDist_le_pathELength ((hsm.mono (Icc_subset_Icc ht₁.1 ht₂.2)).of_le (by simp))
        rfl rfl hle
    have hfin12 : pathELength I γ t₁ t₂ ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_cd (pathELength_mono ht₁.1 ht₂.2)
    change (riemannianEDist I (γ t₁) (γ t₂)).toReal ≤ (pathELength I γ t₁ t₂).toReal
    exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin12 h1) hfin12).mpr h1
  · -- Local linear time lower bound inside `W.halfSet`!
    intro q W cW hcW hbound t₁ t₂ ht1c ht12 ht2d hin
    rcases eq_or_lt_of_le ht12 with rfl | hlt
    · simp
    let φ := extChartAt I q
    let e := trivializationAt E (TangentSpace I) q
    set α : ℝ → E := φ ∘ γ
    have hα_sm : ContDiffOn ℝ ∞ α (Icc t₁ t₂) := by
      have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ α (Icc t₁ t₂) :=
        (contMDiffOn_extChartAt (I := I) (x := q)).comp (hsm.mono (Icc_subset_Icc ht1c ht2d))
          (fun r hr ↦ by simpa [φ, extChartAt_source] using (W.mem_halfSet_iff.mp (hin r hr)).1)
      rwa [contMDiffOn_iff_contDiffOn] at h1
    have hℓ_sm : ContDiffOn ℝ ∞ (W.ℓ ∘ α) (Icc t₁ t₂) := W.ℓ.contDiff.comp_contDiffOn hα_sm
    have hpt_le : ∀ r ∈ Ioo t₁ t₂, cW * spd r ≤ deriv (W.ℓ ∘ α) r := by
      intro r hr
      have hrc : r ∈ Icc c d := ⟨ht1c.trans hr.1.le, hr.2.le.trans ht2d⟩
      have hmem := W.mem_halfSet_iff.mp (hin r ⟨hr.1.le, hr.2.le⟩)
      have hbase : γ r ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using hmem.1
      have hφ_md : HasMFDerivAt I 𝓘(ℝ, E) φ (γ r) (e.continuousLinearMapAt ℝ (γ r)) := by
        refine (hasMFDerivAt_extChartAt (I := I) hmem.1).congr_mfderiv ?_
        ext w
        rw [mfderiv_chartAt_eq_tangentCoordChange hmem.1,
          TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hmem.1]
      have hγ_md := (hsm.mdifferentiableOn (by simp) r hrc).hasMFDerivWithinAt.mono
        (Icc_subset_Icc ht1c ht2d)
      have hfd : HasFDerivWithinAt α
          ((e.continuousLinearMapAt ℝ (γ r)).comp (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) r))
          (Icc t₁ t₂) r :=
            hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp (hφ_md.comp_hasMFDerivWithinAt r hγ_md)
      have hα_hd : HasDerivAt α (e.continuousLinearMapAt ℝ (γ r)
          (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) r (1 : ℝ))) r :=
        hfd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hr.1 hr.2)
      set v : E := e.continuousLinearMapAt ℝ (γ r) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) r (1 : ℝ))
      have hℓ_hd : HasDerivAt (W.ℓ ∘ α) (W.ℓ v) r := W.ℓ.hasFDerivAt.comp_hasDerivAt r hα_hd
      have hsym : e.symmL ℝ (γ r) v = mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) r (1 : ℝ) := by
        dsimp only [v]
        rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase]
        exact e.symm_apply_apply_mk hbase _
      have hφ_inv : (extChartAt I q).symm (extChartAt I q (γ r)) = γ r :=
        (extChartAt I q).left_inv (by simpa [extChartAt_source] using hmem.1)
      have hbd := hbound (α r) (W.halfCoordSet_subset_closed hmem.2) v
      dsimp only [α, φ, Function.comp_def] at hbd
      rw [hφ_inv] at hbd
      have hsym' : (trivializationAt E (TangentSpace I) q).symmL ℝ (γ r) v =
          mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) r (1 : ℝ) := hsym
      have hbd' : S.completeInner f (γ r) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) r (1 : ℝ))
          (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) r (1 : ℝ)) ≤ (W.cTime / cW) ^ 2 * ‖v‖ ^ 2 := by
        rw [← hsym']; exact hbd
      have hspd_le : spd r ≤ (W.cTime / cW) * ‖v‖ := by
        have h1 := Real.sqrt_le_sqrt hbd'
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos W.hcTime hcW).le,
          Real.sqrt_sq (norm_nonneg v)] at h1
        exact h1
      have htl_r := (W.isCoordFutureTimelike_iff (W.halfCoordSet_subset_coordSet hmem.2) v).mpr (by
        rw [hφ_inv, hsym]; exact htl r hrc)
      have htime_r : W.cTime * ‖v‖ ≤ W.ℓ v :=
        W.time_lower (α r) (W.halfCoordSet_subset_coordSet hmem.2) v htl_r.1.le htl_r.2.le
      rw [hℓ_hd.deriv]
      have hmul : cW * spd r ≤ W.cTime * ‖v‖ := by
        calc cW * spd r ≤ cW * ((W.cTime / cW) * ‖v‖) := mul_le_mul_of_nonneg_left hspd_le hcW.le
          _ = W.cTime * ‖v‖ := by field_simp [hcW.ne']
      exact hmul.trans htime_r
    have hderiv_cont : ContinuousOn (derivWithin (W.ℓ ∘ α) (Icc t₁ t₂)) (Icc t₁ t₂) := by
      have h1 := (hℓ_sm.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : ℕ∞ω))).continuousOn_fderivWithin
        (uniqueDiffOn_Icc hlt) le_rfl
      exact (h1.clm_apply continuousOn_const).congr fun r _ ↦
        (fderivWithin_derivWithin (f := W.ℓ ∘ α) (s := Icc t₁ t₂) (x := r)).symm
    have hderiv_eq_Ioo : ∀ r ∈ Ioo t₁ t₂, deriv (W.ℓ ∘ α) r = derivWithin (W.ℓ ∘ α) (Icc t₁ t₂) r :=
      fun r hr ↦ (derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)).symm
    have hftc : ∫ r in t₁..t₂, derivWithin (W.ℓ ∘ α) (Icc t₁ t₂) r =
        W.ℓ (α t₂) - W.ℓ (α t₁) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlt.le hℓ_sm.continuousOn
        (fun r hr ↦ ?_) (hderiv_cont.intervalIntegrable_of_Icc hlt.le)
      exact (hℓ_sm.differentiableOn (by simp) r ⟨hr.1.le, hr.2.le⟩).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
    have hnonneg : ∀ r ∈ Ioc t₁ t₂, 0 ≤ derivWithin (W.ℓ ∘ α) (Icc t₁ t₂) r := by
      intro r hr
      rcases lt_or_eq_of_le hr.2 with hlt2 | hr2
      · rw [← hderiv_eq_Ioo r ⟨hr.1, hlt2⟩]
        exact (mul_nonneg hcW.le (Real.sqrt_nonneg _)).trans (hpt_le r ⟨hr.1, hlt2⟩)
      · rw [hr2]
        have hne : (𝓝[Ioo t₁ t₂] t₂).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]
          exact ⟨hlt.le, le_rfl⟩
        exact ge_of_tendsto ((hderiv_cont t₂ ⟨hlt.le, le_rfl⟩).mono Ioo_subset_Icc_self)
          (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
            rw [← hderiv_eq_Ioo s hs]
            exact (mul_nonneg hcW.le (Real.sqrt_nonneg _)).trans (hpt_le s hs))
    have hle_lint : ENNReal.ofReal cW * pathELength I γ t₁ t₂ ≤
        ENNReal.ofReal (W.ℓ (α t₂) - W.ℓ (α t₁)) := by
      have hconst : ENNReal.ofReal cW * pathELength I γ t₁ t₂ =
          ∫⁻ r in Icc t₁ t₂, ENNReal.ofReal (cW * spd r) := by
        rw [hlen_eq ht1c hlt.le ht2d, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
        exact (ENNReal.ofReal_mul hcW.le).symm
      rw [hconst, ← restrict_Ioo_eq_restrict_Icc]
      have h1 : ∫⁻ r in Ioo t₁ t₂, ENNReal.ofReal (cW * spd r) ≤
          ∫⁻ r in Ioo t₁ t₂, ENNReal.ofReal (derivWithin (W.ℓ ∘ α) (Icc t₁ t₂) r) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
        rw [← hderiv_eq_Ioo r hr]; exact hpt_le r hr
      have h2 : ∫⁻ r in Ioo t₁ t₂, ENNReal.ofReal (derivWithin (W.ℓ ∘ α) (Icc t₁ t₂) r) =
          ENNReal.ofReal (∫ r in Ioc t₁ t₂, derivWithin (W.ℓ ∘ α) (Icc t₁ t₂) r) := by
        rw [restrict_Ioo_eq_restrict_Ioc]
        exact (ofReal_integral_eq_lintegral_ofReal
          (hderiv_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc hnonneg)).symm
      have h3 : ∫ r in Ioc t₁ t₂, derivWithin (W.ℓ ∘ α) (Icc t₁ t₂) r = W.ℓ (α t₂) - W.ℓ (α t₁) :=
        by
        rw [← intervalIntegral.integral_of_le hlt.le, hftc]
      exact h1.trans_eq (h2.trans (by rw [h3]))
    have hfin12 : pathELength I γ t₁ t₂ ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_cd (pathELength_mono ht1c ht2d)
    have hnn_rhs : 0 ≤ W.ℓ (α t₂) - W.ℓ (α t₁) := by
      rw [← hftc]
      exact intervalIntegral.integral_nonneg hlt.le fun r hr ↦ by
        rcases eq_or_lt_of_le hr.1 with hr1 | hgt
        · rw [← hr1]
          have hne : (𝓝[Ioo t₁ t₂] t₁).NeBot := by
            rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hlt.ne]; exact ⟨le_rfl, hlt.le⟩
          exact ge_of_tendsto ((hderiv_cont t₁ ⟨le_rfl, hlt.le⟩).mono Ioo_subset_Icc_self)
            (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
              rw [← hderiv_eq_Ioo s hs]
              exact (mul_nonneg hcW.le (Real.sqrt_nonneg _)).trans (hpt_le s hs))
        · exact hnonneg r ⟨hgt, hr.2⟩
    have hto := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin12)
      ENNReal.ofReal_ne_top).mpr hle_lint
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcW.le, ENNReal.toReal_ofReal hnn_rhs] at hto

/-- Strong-induction extension of `smooth_piece_pathELength_props` to any piecewise smooth future
timelike curve on `[a, b]` with finitely many breakpoints `B ∩ Ioo a b`. -/
private lemma piecewise_pathELength_props [T2Space M] [SecondCountableTopology M]
    [ConnectedSpace M] [I.Boundaryless]
    {S : Spacetime I M} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {γ : ℝ → M} {a b : ℝ} {B : Set ℝ}
    (hab : a < b) (hBfin : (B ∩ Ioo a b).Finite)
    (hpiece : ∀ c d, a ≤ c → c < d → d ≤ b → Disjoint (Ioo c d) B →
      ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc c d) ∧
      ∀ t ∈ Icc c d, S.IsFutureTimelike (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ))) :
    letI : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
      ⟨(S.completeMetric f hf).toRiemannianMetric⟩
    let : MetricSpace M := S.completeMetricSpace f hf
    pathELength I γ a b ≠ ⊤ ∧
    ContinuousOn (fun t ↦ (pathELength I γ a t).toReal) (Icc a b) ∧
    (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ < t₂ →
      (pathELength I γ a t₁).toReal < (pathELength I γ a t₂).toReal) ∧
    (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ →
      dist (γ t₁) (γ t₂) ≤ (pathELength I γ t₁ t₂).toReal) ∧
    (∀ {q : M} (W : S.WhiteheadNbhd q) {cW : ℝ}, 0 < cW →
      (∀ x ∈ W.closedHalfCoordSet, ∀ v : E,
        S.completeInner f ((extChartAt I q).symm x)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v) ≤
        (W.cTime / cW) ^ 2 * ‖v‖ ^ 2) →
      ∀ {t₁ t₂ : ℝ}, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → (∀ r ∈ Icc t₁ t₂, γ r ∈ W.halfSet) →
      cW * (pathELength I γ t₁ t₂).toReal ≤
        W.ℓ (extChartAt I q (γ t₂)) - W.ℓ (extChartAt I q (γ t₁))) := by
  let : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(S.completeMetric f hf).toRiemannianMetric⟩
  let : MetricSpace M := S.completeMetricSpace f hf
  -- Induct on `n = (B ∩ Ioo a b).toFinset.card`.
  suffices h : ∀ n : ℕ, ∀ a b : ℝ, a < b → ∀ (hBfin : (B ∩ Ioo a b).Finite),
      hBfin.toFinset.card ≤ n →
      (∀ c d, a ≤ c → c < d → d ≤ b → Disjoint (Ioo c d) B →
        ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc c d) ∧
        ∀ t ∈ Icc c d, S.IsFutureTimelike (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ (Icc c d) t (1 : ℝ))) →
      pathELength I γ a b ≠ ⊤ ∧
      ContinuousOn (fun t ↦ (pathELength I γ a t).toReal) (Icc a b) ∧
      (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ < t₂ →
        (pathELength I γ a t₁).toReal < (pathELength I γ a t₂).toReal) ∧
      (∀ t₁ ∈ Icc a b, ∀ t₂ ∈ Icc a b, t₁ ≤ t₂ →
        dist (γ t₁) (γ t₂) ≤ (pathELength I γ t₁ t₂).toReal) ∧
      (∀ {q : M} (W : S.WhiteheadNbhd q) {cW : ℝ}, 0 < cW →
        (∀ x ∈ W.closedHalfCoordSet, ∀ v : E,
          S.completeInner f ((extChartAt I q).symm x)
            ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v)
            ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v) ≤
          (W.cTime / cW) ^ 2 * ‖v‖ ^ 2) →
        ∀ {t₁ t₂ : ℝ}, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → (∀ r ∈ Icc t₁ t₂, γ r ∈ W.halfSet) →
        cW * (pathELength I γ t₁ t₂).toReal ≤
          W.ℓ (extChartAt I q (γ t₂)) - W.ℓ (extChartAt I q (γ t₁))) from
    h hBfin.toFinset.card a b hab hBfin le_rfl hpiece
  intro n
  induction n with
  | zero =>
    intro a b hab hBfin hcard hpiece
    have hemp : B ∩ Ioo a b = ∅ := by
      have h0 : hBfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      ext r; simp only [mem_empty_iff_false, iff_false]
      intro hr
      have : r ∈ hBfin.toFinset := hBfin.mem_toFinset.mpr hr
      simp [h0] at this
    have hdisj : Disjoint (Ioo a b) B := Set.disjoint_iff.mpr fun r ⟨hr1, hr2⟩ ↦ by
      have : r ∈ B ∩ Ioo a b := ⟨hr2, hr1⟩
      rw [hemp] at this; exact this
    obtain ⟨hsm, htl⟩ := hpiece a b le_rfl hab le_rfl hdisj
    exact smooth_piece_pathELength_props hf hab hsm htl
  | succ n ih =>
    intro a b hab hBfin hcard hpiece
    by_cases hemp : (B ∩ Ioo a b).Nonempty
    · obtain ⟨m, hmB, ham, hmb⟩ := hemp
      have hfin1 : (B ∩ Ioo a m).Finite := hBfin.subset fun r ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3.trans hmb⟩
      have hfin2 : (B ∩ Ioo m b).Finite := hBfin.subset fun r ⟨h1, h2, h3⟩ ↦ ⟨h1, ham.trans h2, h3⟩
      have hcard1 : hfin1.toFinset.card ≤ n := by
        have hss : hfin1.toFinset ⊂ hBfin.toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨m, hBfin.mem_toFinset.mpr ⟨hmB, ham, hmb⟩, fun h ↦
              lt_irrefl m (hfin1.mem_toFinset.mp h).2.2⟩
          · intro r hr
            have ⟨h1, h2, h3⟩ := hfin1.mem_toFinset.mp hr
            exact hBfin.mem_toFinset.mpr ⟨h1, h2, h3.trans hmb⟩
        exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hss).trans_le hcard)
      have hcard2 : hfin2.toFinset.card ≤ n := by
        have hss : hfin2.toFinset ⊂ hBfin.toFinset := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨m, hBfin.mem_toFinset.mpr ⟨hmB, ham, hmb⟩, fun h ↦
              lt_irrefl m (hfin2.mem_toFinset.mp h).2.1⟩
          · intro r hr
            have ⟨h1, h2, h3⟩ := hfin2.mem_toFinset.mp hr
            exact hBfin.mem_toFinset.mpr ⟨h1, ham.trans h2, h3⟩
        exact Nat.lt_succ_iff.mp ((Finset.card_lt_card hss).trans_le hcard)
      obtain ⟨hfinL, hcontL, hmonoL, hdistL, htimeL⟩ := ih a m ham hfin1 hcard1
        (fun c d hc hcd hd hdB ↦ hpiece c d hc hcd (hd.trans hmb.le) hdB)
      obtain ⟨hfinR, hcontR, hmonoR, hdistR, htimeR⟩ := ih m b hmb hfin2 hcard2
        (fun c d hc hcd hd hdB ↦ hpiece c d (ham.le.trans hc) hcd hd hdB)
      have hfin_ab : pathELength I γ a b ≠ ⊤ := by
        rw [← pathELength_add ham.le hmb.le]
        exact ENNReal.add_ne_top.mpr ⟨hfinL, hfinR⟩
      have hsplit (t : ℝ) (htm : m ≤ t) (htb : t ≤ b) :
          (pathELength I γ a t).toReal =
            (pathELength I γ a m).toReal + (pathELength I γ m t).toReal := by
        rw [← pathELength_add ham.le htm, ENNReal.toReal_add hfinL
          (ne_top_of_le_ne_top hfinR (pathELength_mono le_rfl htb))]
      refine ⟨hfin_ab, ?_, ?_, ?_, ?_⟩
      · -- Continuity on `Icc a b = Icc a m ∪ Icc m b`!
        have hR' : ContinuousOn (fun t ↦ (pathELength I γ a t).toReal) (Icc m b) :=
          (continuousOn_const.add hcontR).congr fun t ht ↦ hsplit t ht.1 ht.2
        have hun : Icc a b = Icc a m ∪ Icc m b := (Icc_union_Icc_eq_Icc ham.le hmb.le).symm
        rw [hun]
        exact hcontL.union_of_isClosed hR' isClosed_Icc isClosed_Icc
      · -- Strict monotonicity on `Icc a b`!
        intro t₁ ht₁ t₂ ht₂ hlt
        rcases le_or_gt t₂ m with h2m | hm2
        · exact hmonoL t₁ ⟨ht₁.1, hlt.le.trans h2m⟩ t₂ ⟨ht₂.1, h2m⟩ hlt
        · rcases le_or_gt m t₁ with hm1 | h1m
          · rw [hsplit t₁ hm1 ht₁.2, hsplit t₂ (hm1.trans hlt.le) ht₂.2]
            linarith [hmonoR t₁ ⟨hm1, ht₁.2⟩ t₂ ⟨hm1.trans hlt.le, ht₂.2⟩ hlt]
          · have h1 := hmonoL t₁ ⟨ht₁.1, h1m.le⟩ m ⟨ham.le, le_rfl⟩ h1m
            have h2 := hmonoR m ⟨le_rfl, hmb.le⟩ t₂ ⟨hm2.le, ht₂.2⟩ hm2
            rw [hsplit t₂ hm2.le ht₂.2]
            simp only [pathELength_self, ENNReal.toReal_zero] at h2
            linarith
      · -- `dist ≤ pathELength`!
        intro t₁ ht₁ t₂ ht₂ hle
        rcases le_or_gt t₂ m with h2m | hm2
        · exact hdistL t₁ ⟨ht₁.1, hle.trans h2m⟩ t₂ ⟨ht₂.1, h2m⟩ hle
        · rcases le_or_gt m t₁ with hm1 | h1m
          · exact hdistR t₁ ⟨hm1, ht₁.2⟩ t₂ ⟨hm1.trans hle, ht₂.2⟩ hle
          · have h1 := hdistL t₁ ⟨ht₁.1, h1m.le⟩ m ⟨ham.le, le_rfl⟩ h1m.le
            have h2 := hdistR m ⟨le_rfl, hmb.le⟩ t₂ ⟨hm2.le, ht₂.2⟩ hm2.le
            have hadd := pathELength_add (I := I) (γ := γ) h1m.le hm2.le
            have hf1 : pathELength I γ t₁ m ≠ ⊤ :=
              ne_top_of_le_ne_top hfinL (pathELength_mono ht₁.1 le_rfl)
            have hf2 : pathELength I γ m t₂ ≠ ⊤ :=
              ne_top_of_le_ne_top hfinR (pathELength_mono le_rfl ht₂.2)
            rw [← hadd, ENNReal.toReal_add hf1 hf2]
            exact (dist_triangle (γ t₁) (γ m) (γ t₂)).trans (add_le_add h1 h2)
      · -- Local linear time lower bound!
        intro q W cW hcW hbd t₁ t₂ ht1 ht12 ht2 hin
        rcases le_or_gt t₂ m with h2m | hm2
        · exact htimeL W hcW hbd ht1 ht12 h2m hin
        · rcases le_or_gt m t₁ with hm1 | h1m
          · exact htimeR W hcW hbd hm1 ht12 ht2 hin
          · have h1 :=
              htimeL W hcW hbd ht1 h1m.le le_rfl (fun r hr ↦ hin r ⟨hr.1, hr.2.trans hm2.le⟩)
            have h2 :=
              htimeR W hcW hbd le_rfl hm2.le ht2 (fun r hr ↦ hin r ⟨h1m.le.trans hr.1, hr.2⟩)
            have hadd := pathELength_add (I := I) (γ := γ) h1m.le hm2.le
            have hf1 : pathELength I γ t₁ m ≠ ⊤ :=
              ne_top_of_le_ne_top hfinL (pathELength_mono ht1 le_rfl)
            have hf2 : pathELength I γ m t₂ ≠ ⊤ :=
              ne_top_of_le_ne_top hfinR (pathELength_mono le_rfl ht2)
            rw [← hadd, ENNReal.toReal_add hf1 hf2, mul_add]
            linarith
    · have hdisj : Disjoint (Ioo a b) B :=
        Set.disjoint_iff.mpr fun r ⟨hr1, hr2⟩ ↦ hemp ⟨r, hr2, hr1⟩
      obtain ⟨hsm, htl⟩ := hpiece a b le_rfl hab le_rfl hdisj
      exact smooth_piece_pathELength_props hf hab hsm htl

/-- Existence of a `UnitSpeedTimelike` curve from `x₀` to `x₁` whenever `x₀ ≪ x₁`, constructed by
reparametrizing a witnessing piecewise smooth future timelike curve by `completeMetric`
arclength. -/
theorem exists_unitSpeed_reparam [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [I.Boundaryless] {S : Spacetime I M} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {x₀ x₁ : M} (hprec : S.ChronologicallyPrecedes x₀ x₁) :
    Nonempty (S.UnitSpeedTimelike f hf x₀ x₁) := by
  let : RiemannianBundle (fun z : M ↦ TangentSpace I z) :=
    ⟨(S.completeMetric f hf).toRiemannianMetric⟩
  let : MetricSpace M := S.completeMetricSpace f hf
  obtain ⟨γ, a, b, ha, hb, hab, hcont, B, hBfin, hpiece⟩ := hprec
  have hBfin' : (B ∩ Ioo a b).Finite := hBfin.subset fun r ⟨h1, h2⟩ ↦ ⟨h1, Ioo_subset_Icc_self h2⟩
  obtain ⟨hfin, hs_cont, hs_mono, hdist, htime⟩ :=
    piecewise_pathELength_props hf hab hBfin' hpiece
  let s : ℝ → ℝ := fun t ↦ (pathELength I γ a t).toReal
  set L : ℝ := s b
  have hs_a : s a = 0 := by simp [s]
  have hL_pos : 0 < L := by
    have h : s a < s b := hs_mono a ⟨le_rfl, hab.le⟩ b ⟨hab.le, le_rfl⟩ hab
    rwa [hs_a] at h
  -- By IVT, every `u ∈ Icc 0 L` has a unique preimage `τ u ∈ Icc a b` with `s (τ u) = u`.
  have hsurj : Icc 0 L ⊆ s '' Icc a b := by
    rw [← hs_a]
    exact intermediate_value_Icc hab.le hs_cont
  have hτ_ex (u : ℝ) : ∃ t ∈ Icc a b, s t = max 0 (min L u) := by
    have hmem : max 0 (min L u) ∈ Icc 0 L :=
      ⟨le_max_left _ _, max_le hL_pos.le (min_le_left _ _)⟩
    exact hsurj hmem
  choose τ hτ_mem hτ_eq using hτ_ex
  have hτ_strict : ∀ {u w : ℝ}, 0 ≤ u → u < w → w ≤ L → τ u < τ w := by
    intro u w hu huw hw
    by_contra hge; push Not at hge
    have hu_eq : s (τ u) = u := by
      rw [hτ_eq u, min_eq_right (huw.le.trans hw), max_eq_right hu]
    have hw_eq : s (τ w) = w := by
      rw [hτ_eq w, min_eq_right hw, max_eq_right (hu.trans huw.le)]
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hw_eq; linarith
    · have := hs_mono (τ w) (hτ_mem w) (τ u) (hτ_mem u) hlt; linarith
  have hτ_mono : ∀ {u w : ℝ}, 0 ≤ u → u ≤ w → w ≤ L → τ u ≤ τ w := fun hu huw hw ↦ by
    rcases eq_or_lt_of_le huw with rfl | hlt
    · exact le_rfl
    · exact (hτ_strict hu hlt hw).le
  have hτ0 : τ 0 = a := by
    have h0 : s (τ 0) = 0 := by rw [hτ_eq 0, min_eq_right hL_pos.le, max_self]
    by_contra hne
    have hlt : a < τ 0 := lt_of_le_of_ne (hτ_mem 0).1 (Ne.symm hne)
    have := hs_mono a ⟨le_rfl, hab.le⟩ (τ 0) (hτ_mem 0) hlt
    linarith [hs_a]
  have hτL : τ L = b := by
    have hL' : s (τ L) = L := by rw [hτ_eq L, min_self, max_eq_right hL_pos.le]
    by_contra hne
    have hlt : τ L < b := lt_of_le_of_ne (hτ_mem L).2 hne
    have := hs_mono (τ L) (hτ_mem L) b ⟨hab.le, le_rfl⟩ hlt
    linarith
  have hs_diff : ∀ {t₁ t₂ : ℝ}, a ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b →
      (pathELength I γ t₁ t₂).toReal = s t₂ - s t₁ := by
    intro t₁ t₂ h1 h12 h2
    have hadd := pathELength_add (I := I) (γ := γ) h1 h12
    have hf1 : pathELength I γ a t₁ ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (pathELength_mono le_rfl (h12.trans h2))
    have hf12 : pathELength I γ t₁ t₂ ≠ ⊤ := ne_top_of_le_ne_top hfin (pathELength_mono h1 h2)
    have hEq : s t₂ = s t₁ + (pathELength I γ t₁ t₂).toReal := by
      dsimp [s]; rw [← hadd, ENNReal.toReal_add hf1 hf12]
    linarith
  have hcurve : S.IsFutureTimelikeCurveOn γ a b := ⟨hab, hcont, B, hBfin, hpiece⟩
  refine ⟨⟨fun u ↦ γ (τ u), L, hL_pos, by rw [hτ0, ha], by rw [hτL, hb], ?_, ?_, ?_, ?_⟩⟩
  · -- 1-Lipschitz on ALL of `ℝ`!
    intro u w
    set u' : ℝ := max 0 (min L u)
    set w' : ℝ := max 0 (min L w)
    have hclip_lip : |u' - w'| ≤ |u - w| := by
      have h1 : |min L u - min L w| ≤ |u - w| := by
        rw [abs_le]; constructor <;> [skip; skip] <;>
          cases le_total L u <;> cases le_total L w <;>
          simp only [min_eq_left, min_eq_right, *] <;> linarith [le_abs_self (u - w),
            neg_le_abs (u - w)]
      have h2 : |max 0 (min L u) - max 0 (min L w)| ≤ |min L u - min L w| := by
        rw [abs_le]; constructor <;> [skip; skip] <;>
          cases le_total 0 (min L u) <;> cases le_total 0 (min L w) <;>
          simp only [max_eq_left, max_eq_right, *] <;>
          linarith [le_abs_self (min L u - min L w), neg_le_abs (min L u - min L w)]
      exact h2.trans h1
    have hsu : s (τ u) = u' := hτ_eq u
    have hsw : s (τ w) = w' := hτ_eq w
    rcases le_total (τ u) (τ w) with hle | hle
    · calc dist (γ (τ u)) (γ (τ w))
          ≤ (pathELength I γ (τ u) (τ w)).toReal := hdist (τ u) (hτ_mem u) (τ w) (hτ_mem w) hle
        _ = s (τ w) - s (τ u) := hs_diff (hτ_mem u).1 hle (hτ_mem w).2
        _ ≤ |w' - u'| := by rw [hsu, hsw]; exact le_abs_self _
        _ = |u' - w'| := abs_sub_comm _ _
        _ ≤ |u - w| := hclip_lip
    · calc dist (γ (τ u)) (γ (τ w))
          = dist (γ (τ w)) (γ (τ u)) := dist_comm _ _
        _ ≤ (pathELength I γ (τ w) (τ u)).toReal := hdist (τ w) (hτ_mem w) (τ u) (hτ_mem u) hle
        _ = s (τ u) - s (τ w) := hs_diff (hτ_mem w).1 hle (hτ_mem u).2
        _ ≤ |u' - w'| := by rw [hsu, hsw]; exact le_abs_self _
        _ ≤ |u - w| := hclip_lip
  · -- `S.ChronologicallyPrecedes (σ u) (σ w)`!
    intro u w hu huw hw
    exact ⟨γ, τ u, τ w, rfl, rfl, hcurve.mono (hτ_mem u).1 (hτ_strict hu huw hw) (hτ_mem w).2⟩
  · -- `W.IsCoordFutureTimelike` inside `W.set`!
    intro q W u w hu huw hw hin
    have hlt := hτ_strict hu huw hw
    have hsub := hcurve.mono (hτ_mem u).1 hlt (hτ_mem w).2
    refine W.log_futureTimelike_of_timelikeCurveOn hlt hsub fun t ht ↦ ?_
    -- Since `t ∈ Icc (τ u) (τ w)`, `r := s t ∈ Icc u w` satisfies `τ r = t`.
    set r : ℝ := s t
    have hu_eq : s (τ u) = u := by rw [hτ_eq u, min_eq_right (huw.le.trans hw), max_eq_right hu]
    have hw_eq : s (τ w) = w := by rw [hτ_eq w, min_eq_right hw, max_eq_right (hu.trans huw.le)]
    have htu : u ≤ r := by
      rcases eq_or_lt_of_le ht.1 with h0 | h1
      · dsimp only [r]; rw [← h0, hu_eq]
      · have hlt_s : s (τ u) < s t :=
          hs_mono (τ u) (hτ_mem u) t ⟨(hτ_mem u).1.trans ht.1, ht.2.trans (hτ_mem w).2⟩ h1
        rw [hu_eq] at hlt_s; exact hlt_s.le
    have htw : r ≤ w := by
      rcases eq_or_lt_of_le ht.2 with h0 | h1
      · dsimp only [r]; rw [h0, hw_eq]
      · have hlt_s : s t < s (τ w) :=
          hs_mono t ⟨(hτ_mem u).1.trans ht.1, ht.2.trans (hτ_mem w).2⟩ (τ w) (hτ_mem w) h1
        rw [hw_eq] at hlt_s; exact hlt_s.le
    have hτr : τ r = t := by
      have hsr : s (τ r) = s t := by
        rw [hτ_eq r, min_eq_right (htw.trans hw), max_eq_right (hu.trans htu)]
      by_contra hne
      rcases lt_or_gt_of_ne hne with h1 | h1
      · have h2 : s (τ r) < s t := hs_mono (τ r) (hτ_mem r) t
          ⟨(hτ_mem u).1.trans ht.1, ht.2.trans (hτ_mem w).2⟩ h1
        linarith
      · have h2 : s t < s (τ r) := hs_mono t
          ⟨(hτ_mem u).1.trans ht.1, ht.2.trans (hτ_mem w).2⟩ (τ r) (hτ_mem r) h1
        linarith
    have hmem := hin r ⟨htu, htw⟩
    rwa [hτr] at hmem
  · intro q W cW hcW hbd u w hu huw hw hin
    have hle := hτ_mono hu huw hw
    have hu_eq : s (τ u) = u := by rw [hτ_eq u, min_eq_right (huw.trans hw), max_eq_right hu]
    have hw_eq : s (τ w) = w := by rw [hτ_eq w, min_eq_right hw, max_eq_right (hu.trans huw)]
    have h1 := htime W hcW hbd (hτ_mem u).1 hle (hτ_mem w).2 fun t ht ↦ by
      set r : ℝ := s t
      have htu : u ≤ r := by
        rcases eq_or_lt_of_le ht.1 with h0 | h1
        · dsimp only [r]; rw [← h0, hu_eq]
        · have hlt_s : s (τ u) < s t :=
            hs_mono (τ u) (hτ_mem u) t ⟨(hτ_mem u).1.trans ht.1, ht.2.trans (hτ_mem w).2⟩ h1
          rw [hu_eq] at hlt_s; exact hlt_s.le
      have htw : r ≤ w := by
        rcases eq_or_lt_of_le ht.2 with h0 | h1
        · dsimp only [r]; rw [h0, hw_eq]
        · have hlt_s : s t < s (τ w) :=
            hs_mono t ⟨(hτ_mem u).1.trans ht.1, ht.2.trans (hτ_mem w).2⟩ (τ w) (hτ_mem w) h1
          rw [hw_eq] at hlt_s; exact hlt_s.le
      have hτr : τ r = t := by
        have hsr : s (τ r) = s t := by
          rw [hτ_eq r, min_eq_right (htw.trans hw), max_eq_right (hu.trans htu)]
        by_contra hne
        rcases lt_or_gt_of_ne hne with h1 | h1
        · have h2 : s (τ r) < s t := hs_mono (τ r) (hτ_mem r) t
            ⟨(hτ_mem u).1.trans ht.1, ht.2.trans (hτ_mem w).2⟩ h1
          linarith
        · have h2 : s t < s (τ r) := hs_mono t
            ⟨(hτ_mem u).1.trans ht.1, ht.2.trans (hτ_mem w).2⟩ (τ r) (hτ_mem r) h1
          linarith
      have hmem := hin r ⟨htu, htw⟩
      rwa [hτr] at hmem
    rwa [hs_diff (hτ_mem u).1 hle (hτ_mem w).2, hu_eq, hw_eq] at h1

/-! ### 4. Arzelà–Ascoli limit curve theorem in a proper metric space -/

/-- **Arzelà–Ascoli limit curve theorem for 1-Lipschitz curves.**
In any proper metric space `X`, a sequence `σ : ℕ → ℝ → X` of 1-Lipschitz curves with convergent
basepoint `σ n 0 → p₀` admits a strictly increasing subsequence `φ : ℕ → ℕ` converging uniformly
on every compact interval `[a, b]` to a 1-Lipschitz limit curve `γ : ℝ → X` with `γ 0 = p₀`. -/
theorem exists_limit_curve_of_lipschitz {X : Type*} [MetricSpace X] [ProperSpace X]
    {σ : ℕ → ℝ → X} {p₀ : X}
    (hlip : ∀ n : ℕ, ∀ s t : ℝ, dist (σ n s) (σ n t) ≤ |s - t|)
    (h0 : Tendsto (fun n ↦ σ n 0) atTop (𝓝 p₀)) :
    ∃ (φ : ℕ → ℕ) (γ : ℝ → X), StrictMono φ ∧ γ 0 = p₀ ∧
      (∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t|) ∧
      (∀ a b : ℝ, TendstoUniformlyOn (fun n ↦ σ (φ n)) γ atTop (Icc a b)) := by
  -- Bound `dist (σ n 0) p₀ ≤ R₀` for all `n`.
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp h0) 1 zero_lt_one
  set R₀ : ℝ := (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      (fun n ↦ dist (σ n 0) p₀) + 1
  have hbase_bd : ∀ n : ℕ, dist (σ n 0) p₀ ≤ R₀ := fun n ↦ by
    by_cases hn : n ≤ N₀
    · have h1 : dist (σ n 0) p₀ ≤ (Finset.range (N₀ + 1)).sup'
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ (fun m ↦ dist (σ m 0) p₀) :=
        Finset.le_sup' (fun m ↦ dist (σ m 0) p₀) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      linarith
    · have h1 := (hN₀ n (le_of_not_ge hn)).le
      have hnn : 0 ≤ (Finset.range (N₀ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
          (fun m ↦ dist (σ m 0) p₀) :=
        le_trans dist_nonneg (Finset.le_sup' (fun m ↦ dist (σ m 0) p₀)
          (Finset.mem_range.mpr (Nat.succ_pos _)))
      linarith
  -- Enumerate `ℚ` via a surjection `q : ℕ → ℚ`.
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
  -- Inductively refine strictly increasing subsequences `ψ : ℕ → ℕ → ℕ` so `σ (ψ (k+1) n) (q k)`
  -- converges.
  have hstep : ∀ (ψ : ℕ → ℕ) (k : ℕ), StrictMono ψ →
      ∃ (τ : ℕ → ℕ) (y : X), StrictMono τ ∧
        Tendsto (fun n ↦ σ (ψ (τ n)) (q k : ℝ)) atTop (𝓝 y) := by
    intro ψ k _
    have hcomp : IsCompact (closedBall p₀ (|(q k : ℝ)| + R₀)) := isCompact_closedBall _ _
    have hmem : ∀ n : ℕ, σ (ψ n) (q k : ℝ) ∈ closedBall p₀ (|(q k : ℝ)| + R₀) := fun n ↦ by
      rw [mem_closedBall]
      calc dist (σ (ψ n) (q k : ℝ)) p₀
          ≤ dist (σ (ψ n) (q k : ℝ)) (σ (ψ n) 0) + dist (σ (ψ n) 0) p₀ := dist_triangle _ _ _
        _ ≤ |(q k : ℝ) - 0| + R₀ := add_le_add (hlip _ _ _) (hbase_bd _)
        _ = |(q k : ℝ)| + R₀ := by rw [sub_zero]
    obtain ⟨y, -, τ, hτ_mono, hτ_lim⟩ := hcomp.tendsto_subseq hmem
    exact ⟨τ, y, hτ_mono, hτ_lim⟩
  -- Build the nested family `seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ}` by recursion on `k`.
  let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := Nat.rec ⟨id, strictMono_id⟩ fun k prev ↦
    ⟨prev.1 ∘ (hstep prev.1 k prev.2).choose,
      prev.2.comp (hstep prev.1 k prev.2).choose_spec.choose_spec.1⟩
  have hseq_sub : ∀ k : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq (k + 1)).1 = (seq k).1 ∘ τ := fun k ↦
    ⟨(hstep (seq k).1 k (seq k).2).choose,
      (hstep (seq k).1 k (seq k).2).choose_spec.choose_spec.1, rfl⟩
  have hseq_sub_le : ∀ k m : ℕ, k ≤ m → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (seq m).1 = (seq k).1 ∘ τ := by
    intro k m hkm
    induction m with
    | zero =>
      have hk0 : k = 0 := Nat.le_zero.mp hkm
      subst hk0; exact ⟨id, strictMono_id, rfl⟩
    | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · exact ⟨id, strictMono_id, rfl⟩
      · obtain ⟨τ₁, hτ₁, h1⟩ := ih (Nat.lt_succ_iff.mp hlt)
        obtain ⟨τ₂, hτ₂, h2⟩ := hseq_sub m
        exact ⟨τ₁ ∘ τ₂, hτ₁.comp hτ₂, by rw [h2, h1]; rfl⟩
  have hseq_conv : ∀ k : ℕ, ∃ y : X, Tendsto (fun n ↦
    σ ((seq (k + 1)).1 n) (q k : ℝ)) atTop (𝓝 y) :=
    fun k ↦ ⟨(hstep (seq k).1 k (seq k).2).choose_spec.choose,
      (hstep (seq k).1 k (seq k).2).choose_spec.choose_spec.2⟩
  -- Diagonal subsequence `φ n := (seq n).1 n`.
  let φ : ℕ → ℕ := fun n ↦ (seq n).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    obtain ⟨τ, hτ, hEq⟩ := hseq_sub n
    have hτ_ge : n + 1 ≤ τ (n + 1) := hτ.id_le (n + 1)
    have hlt : n < τ (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self n) hτ_ge
    change (seq n).1 n < (seq (n + 1)).1 (n + 1)
    rw [hEq]
    exact (seq n).2 hlt
  -- For EVERY rational `r : ℚ`, `fun n ↦ σ (φ n) r` converges.
  have hrat_conv : ∀ r : ℚ, ∃ y : X, Tendsto (fun n ↦ σ (φ n) (r : ℝ)) atTop (𝓝 y) := by
    intro r
    obtain ⟨k, rfl⟩ := hq_surj r
    obtain ⟨y, hy⟩ := hseq_conv k
    refine ⟨y, ?_⟩
    -- For every `m ≥ k + 1`, `φ m = (seq (k + 1)).1 (τ_m m)` with `τ_m m ≥ m`.
    have htail : ∀ m ≥ k + 1, ∃ j ≥ m, φ m = (seq (k + 1)).1 j := by
      intro m hm
      obtain ⟨τ, hτ, hEq⟩ := hseq_sub_le (k + 1) m hm
      exact ⟨τ m, hτ.id_le m, congrFun hEq m⟩
    rw [Metric.tendsto_atTop] at hy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hy ε hε
    refine ⟨max N (k + 1), fun m hm ↦ ?_⟩
    obtain ⟨j, hjm, hEq⟩ := htail m ((le_max_right _ _).trans hm)
    rw [hEq]
    exact hN j ((le_max_left _ _).trans (hm.trans hjm))
  -- By `1`-Lipschitz + density of `ℚ`, `fun n ↦ σ (φ n) t` is Cauchy for EVERY `t : ℝ`.
  have hcauchy : ∀ t : ℝ, CauchySeq (fun n ↦ σ (φ n) t) := by
    intro t
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t - ε / 4 < t + ε / 4 by linarith)
    have hrt : |t - (r : ℝ)| < ε / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
    obtain ⟨y, hy⟩ := hrat_conv r
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    calc dist (σ (φ m) t) (σ (φ n) t)
        ≤ dist (σ (φ m) t) (σ (φ m) r) + dist (σ (φ m) r) (σ (φ n) r) +
          dist (σ (φ n) r) (σ (φ n) t) := dist_triangle4 _ _ _ _
      _ ≤ |t - (r : ℝ)| + dist (σ (φ m) r) (σ (φ n) r) + |(r : ℝ) - t| := by
          gcongr <;> exact hlip _ _ _
      _ < ε / 4 + ε / 2 + ε / 4 := by
          have := hN m hm n hn
          rw [abs_sub_comm (r : ℝ) t]
          linarith
      _ = ε := by ring
  -- Since `ProperSpace X` implies `CompleteSpace X`, every `t : ℝ` has a limit `γ t`.
  have hlim_ex : ∀ t : ℝ, ∃ y : X, Tendsto (fun n ↦ σ (φ n) t) atTop (𝓝 y) :=
    fun t ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  choose γ hγ_lim using hlim_ex
  have hγ0 : γ 0 = p₀ :=
    tendsto_nhds_unique (hγ_lim 0) (h0.comp hφ_mono.tendsto_atTop)
  have hγ_lip : ∀ s t : ℝ, dist (γ s) (γ t) ≤ |s - t| := fun s t ↦
    le_of_tendsto ((hγ_lim s).dist (hγ_lim t)) (Filter.Eventually.of_forall fun n ↦ hlip (φ n) s t)
  -- Uniform convergence on every compact `Icc a b` (finite `ε/3`-net + `1`-Lipschitz).
  have hunif : ∀ a b : ℝ, TendstoUniformlyOn (fun n ↦ σ (φ n)) γ atTop (Icc a b) := by
    intro a b
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    by_cases hab : b < a
    · exact Filter.Eventually.of_forall fun n t ht ↦ absurd (ht.1.trans ht.2) (not_le.mpr hab)
    · push Not at hab
      -- Cover `Icc a b` by finitely many balls of radius `ε / 3`.
      obtain ⟨F, _, hF_cov⟩ := (isCompact_Icc (a := a) (b := b)).elim_nhds_subcover
        (fun t ↦ ball t (ε / 3)) (fun t _ ↦ Metric.ball_mem_nhds t (by linarith))
      have hN (t : ℝ) : ∃ N : ℕ, ∀ n ≥ N, dist (γ t) (σ (φ n) t) < ε / 3 := by
        have h := Metric.tendsto_atTop.mp (hγ_lim t) (ε / 3) (by linarith)
        obtain ⟨N, hN⟩ := h
        exact ⟨N, fun n hn ↦ by rw [dist_comm]; exact hN n hn⟩
      set N_max : ℕ := F.sup fun t ↦ (hN t).choose
      filter_upwards [Filter.eventually_ge_atTop N_max] with n hn t ht
      obtain ⟨c, hcF, htc⟩ := mem_iUnion₂.mp (hF_cov ht)
      have htc' : |t - c| < ε / 3 := by simpa [mem_ball, Real.dist_eq] using htc
      have hn_c : (hN c).choose ≤ n := (Finset.le_sup (f := fun s ↦ (hN s).choose) hcF).trans hn
      calc dist (γ t) (σ (φ n) t)
          ≤ dist (γ t) (γ c) + dist (γ c) (σ (φ n) c) + dist (σ (φ n) c) (σ (φ n) t) :=
            dist_triangle4 _ _ _ _
        _ ≤ |t - c| + dist (γ c) (σ (φ n) c) + |c - t| := by
            gcongr
            · exact hγ_lip t c
            · exact hlip (φ n) c t
        _ < ε / 3 + ε / 3 + ε / 3 := by
            have := (hN c).choose_spec n hn_c
            rw [abs_sub_comm c t]
            linarith
        _ = ε := by ring
  exact ⟨φ, γ, hφ_mono, hγ0, hγ_lip, hunif⟩

/-! ### 5. Local Whitehead cover & push-up helpers for limit curves and null geodesics -/

/-- Any continuous curve `γ` on `[a, b]` (`a < b`) can be subdivided into `N ≥ 1` equal pieces of
length `(b - a) / N ≤ step_max` such that each piece `γ '' Icc t_i t_{i+1}` lies inside the
half-ball
`W_i.halfSet` of some Whitehead neighborhood `W_i`. -/
private lemma exists_whitehead_subdivision [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {γ : ℝ → M} {a b step_max : ℝ}
    (hab : a < b) (hstep : 0 < step_max) (hcont : ContinuousOn γ (Icc a b)) :
    ∃ N : ℕ, 0 < N ∧ (b - a) / (N : ℝ) ≤ step_max ∧
      ∀ i : Fin N, ∃ (q : M) (W : S.WhiteheadNbhd q),
        ∀ t ∈ Icc (a + (i : ℝ) * ((b - a) / N)) (a + ((i : ℝ) + 1) * ((b - a) / N)),
          γ t ∈ W.halfSet := by
  have hcov : ∀ t ∈ Icc a b, ∃ (q : M) (W : S.WhiteheadNbhd q), γ t ∈ W.halfSet := fun t _ ↦ by
    obtain ⟨W⟩ := WhiteheadNbhd.exists_whiteheadNbhd S (γ t)
    exact ⟨γ t, W, W.center_mem_halfSet⟩
  have hopen_pre : ∀ t ∈ Icc a b, ∃ δ > 0, ∃ (q : M) (W : S.WhiteheadNbhd q),
      ∀ r ∈ Icc a b, |r - t| < δ → γ r ∈ W.halfSet := by
    intro t ht
    obtain ⟨q, W, hq⟩ := hcov t ht
    have hmem : {r : ℝ | γ r ∈ W.halfSet} ∈ 𝓝[Icc a b] t :=
      (hcont t ht).eventually (W.isOpen_halfSet.mem_nhds hq)
    rw [Metric.mem_nhdsWithin_iff] at hmem
    obtain ⟨δ, hδ, hδsub⟩ := hmem
    exact ⟨δ, hδ, q, W, fun r hr hdist ↦ hδsub ⟨by simpa [mem_ball, Real.dist_eq] using hdist, hr⟩⟩
  -- Compactness of `Icc a b`: extract a finite subcover of `ball t (δ_t / 2)`.
  choose δ hδ_pos q_of W_of hδ_sub using fun t : Icc a b ↦ hopen_pre t.1 t.2
  have hsubcov : Icc a b ⊆ ⋃ t : Icc a b, ball t.1 (δ t / 2) := fun r hr ↦
    mem_iUnion.mpr ⟨⟨r, hr⟩, mem_ball_self (half_pos (hδ_pos ⟨r, hr⟩))⟩
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc a b ↦ ball t.1 (δ t / 2))
    (fun _ ↦ isOpen_ball) hsubcov
  have hFne : F.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have := hF ha; simp [hemp] at this
  set δ_min : ℝ := F.inf' hFne (fun t ↦ δ t / 2)
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hFne).mpr fun t _ ↦ half_pos (hδ_pos t)
  set Δ : ℝ := min δ_min step_max
  have hΔ_pos : 0 < Δ := lt_min hδ_min_pos hstep
  set N : ℕ := Nat.ceil ((b - a) / Δ) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hlen_lt : (b - a) / (N : ℝ) < Δ := by
    rw [div_lt_iff₀ hN_real]
    have h1 : (b - a) / Δ ≤ (Nat.ceil ((b - a) / Δ) : ℝ) := Nat.le_ceil _
    have h2 : b - a ≤ Δ * (Nat.ceil ((b - a) / Δ) : ℝ) := by
      have := (div_le_iff₀ hΔ_pos).mp h1; linarith
    have h3 : (N : ℝ) = (Nat.ceil ((b - a) / Δ) : ℝ) + 1 := by push_cast [N]; ring
    rw [h3]; nlinarith
  refine ⟨N, hN_pos, hlen_lt.le.trans (min_le_right _ _), fun i ↦ ?_⟩
  set tL : ℝ := a + (i : ℝ) * ((b - a) / N)
  set tR : ℝ := a + ((i : ℝ) + 1) * ((b - a) / N)
  have htL_mem : tL ∈ Icc a b := by
    refine ⟨?_, ?_⟩
    · dsimp [tL]
      nlinarith [Nat.cast_nonneg (α := ℝ) i.1, div_pos (sub_pos.mpr hab) hN_real]
    · have hi : (i : ℝ) ≤ (N : ℝ) := by exact_mod_cast i.2.le
      have h1 : (i : ℝ) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
        mul_le_mul_of_nonneg_right hi (div_pos (sub_pos.mpr hab) hN_real).le
      rw [mul_div_cancel₀ _ hN_real.ne'] at h1
      dsimp [tL]; linarith
  have htR_le : tR ≤ b := by
    have hi : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt i.2
    have h1 : ((i : ℝ) + 1) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
      mul_le_mul_of_nonneg_right hi (div_pos (sub_pos.mpr hab) hN_real).le
    rw [mul_div_cancel₀ _ hN_real.ne'] at h1
    dsimp [tR]; linarith
  obtain ⟨c, hcF, hcball⟩ := mem_iUnion₂.mp (hF htL_mem)
  refine ⟨q_of c, W_of c, fun t ht ↦ ?_⟩
  have ht_Icc : t ∈ Icc a b := ⟨htL_mem.1.trans ht.1, ht.2.trans htR_le⟩
  have h1 : |tL - c.1| < δ c / 2 := by simpa [mem_ball, Real.dist_eq] using hcball
  have h2 : |t - tL| < δ c / 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle1 : t - tL ≤ (b - a) / N := by dsimp [tL, tR] at ht ⊢; linarith [ht.2]
    have hle2 : δ_min ≤ δ c / 2 := Finset.inf'_le (fun s ↦ δ s / 2) hcF
    linarith [hlen_lt.trans_le (min_le_left δ_min step_max)]
  have hdist : |t - c.1| < δ c := by
    have htri : |t - c.1| ≤ |t - tL| + |tL - c.1| := by
      have : t - c.1 = (t - tL) + (tL - c.1) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  exact hδ_sub c t ht_Icc hdist

/-- If `x ≪ y` and `y ∈ W.set`, then there exists an intermediate point `z ∈ W.set` with
`x ≪ z` and `W.IsCoordFutureTimelike (φ z) (W.log (φ z) (φ y))` (i.e. `z ≪_W y`). -/
private lemma exists_intermediate_in_whitehead_left [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q) {x y : M}
    (hxy : S.ChronologicallyPrecedes x y) (hy : y ∈ W.set) :
    ∃ z ∈ W.set, S.ChronologicallyPrecedes x z ∧
      W.IsCoordFutureTimelike (extChartAt I q z)
        (W.log (extChartAt I q z) (extChartAt I q y)) := by
  obtain ⟨γ, a, b, ha, hb, hγ⟩ := hxy
  have hab : a < b := hγ.1
  have hcont : ContinuousOn γ (Icc a b) := hγ.2.1
  have hmem : {t : ℝ | γ t ∈ W.set} ∈ 𝓝[Icc a b] b :=
    (hcont b ⟨hab.le, le_rfl⟩).eventually (W.isOpen_set.mem_nhds (by rwa [hb]))
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨δ, hδ, hδsub⟩ := hmem
  set c : ℝ := max ((a + b) / 2) (b - δ / 2)
  have hac : a < c := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hcb : c < b := max_lt (by linarith) (by linarith)
  have hsub_W : ∀ t ∈ Icc c b, γ t ∈ W.set := fun t ht ↦
    hδsub ⟨by
      rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.2)]
      linarith [(le_max_right ((a + b) / 2) _).trans ht.1],
      ⟨hac.le.trans ht.1, ht.2⟩⟩
  refine ⟨γ c, hsub_W c ⟨le_rfl, hcb.le⟩,
    ⟨γ, a, c, ha, rfl, hγ.mono le_rfl hac hcb.le⟩, ?_⟩
  have htl := W.log_futureTimelike_of_timelikeCurveOn hcb (hγ.mono hac.le hcb le_rfl) hsub_W
  rwa [hb] at htl

/-- Dual of `exists_intermediate_in_whitehead_left`: if `x ≪ y` and `x ∈ W.set`, then there exists
`z ∈ W.set` with `x ≪_W z` and `z ≪ y`. -/
private lemma exists_intermediate_in_whitehead_right [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q) {x y : M}
    (hxy : S.ChronologicallyPrecedes x y) (hx : x ∈ W.set) :
    ∃ z ∈ W.set, W.IsCoordFutureTimelike (extChartAt I q x)
        (W.log (extChartAt I q x) (extChartAt I q z)) ∧
      S.ChronologicallyPrecedes z y := by
  obtain ⟨γ, a, b, ha, hb, hγ⟩ := hxy
  have hab : a < b := hγ.1
  have hcont : ContinuousOn γ (Icc a b) := hγ.2.1
  have hmem : {t : ℝ | γ t ∈ W.set} ∈ 𝓝[Icc a b] a :=
    (hcont a ⟨le_rfl, hab.le⟩).eventually (W.isOpen_set.mem_nhds (by rwa [ha]))
  rw [Metric.mem_nhdsWithin_iff] at hmem
  obtain ⟨δ, hδ, hδsub⟩ := hmem
  set c : ℝ := min ((a + b) / 2) (a + δ / 2)
  have hac : a < c := lt_min (by linarith) (by linarith)
  have hcb : c < b := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsub_W : ∀ t ∈ Icc a c, γ t ∈ W.set := fun t ht ↦
    hδsub ⟨by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2.trans (min_le_right ((a + b) / 2) _)],
      ⟨ht.1, ht.2.trans hcb.le⟩⟩
  refine ⟨γ c, hsub_W c ⟨hac.le, le_rfl⟩, ?_,
    ⟨γ, c, b, rfl, hb, hγ.mono hac.le hcb le_rfl⟩⟩
  have htl := W.log_futureTimelike_of_timelikeCurveOn hac (hγ.mono le_rfl hac hcb.le) hsub_W
  rwa [ha] at htl

/-- **Global push-up across a Whitehead step:** if `x ≪ y`, `y, z ∈ W.set`, and `y ≤_W z`, then
`x ≪ z`. -/
private lemma pushUp_across_whitehead [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q) {x y z : M}
    (hxy : S.ChronologicallyPrecedes x y) (hy : y ∈ W.set) (hz : z ∈ W.set)
    (hyz : W.IsCoordFutureCausalOrZero (extChartAt I q y)
      (W.log (extChartAt I q y) (extChartAt I q z))) :
    S.ChronologicallyPrecedes x z := by
  obtain ⟨w, hwW, hxw, hwy⟩ := exists_intermediate_in_whitehead_left W hxy hy
  have hwz := W.pushUp_timelike_causal (W.mem_set_iff.mp hwW).2 (W.mem_set_iff.mp hy).2
    (W.mem_set_iff.mp hz).2 hwy hyz
  have hwz_prec := W.chronologicallyPrecedes_of_log_futureTimelike
    (W.mem_set_iff.mp hwW).2 (W.mem_set_iff.mp hz).2 hwz
  have hwi : (extChartAt I q).symm (extChartAt I q w) = w :=
    (extChartAt I q).left_inv (by simpa [extChartAt_source] using (W.mem_set_iff.mp hwW).1)
  have hzi : (extChartAt I q).symm (extChartAt I q z) = z :=
    (extChartAt I q).left_inv (by simpa [extChartAt_source] using (W.mem_set_iff.mp hz).1)
  rw [hwi, hzi] at hwz_prec
  exact hxw.trans hwz_prec

/-- **Global push-back across a Whitehead step:** if `x, y ∈ W.set`, `x ≤_W y`, and `y ≪ z`, then
`x ≪ z`. -/
private lemma pushBack_across_whitehead [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q) {x y z : M}
    (hx : x ∈ W.set) (hy : y ∈ W.set)
    (hxy : W.IsCoordFutureCausalOrZero (extChartAt I q x)
      (W.log (extChartAt I q x) (extChartAt I q y)))
    (hyz : S.ChronologicallyPrecedes y z) :
    S.ChronologicallyPrecedes x z := by
  obtain ⟨w, hwW, hyw, hwz⟩ := exists_intermediate_in_whitehead_right W hyz hy
  have hxw_prec := W.chronologicallyPrecedes_of_causal_timelike
    (W.mem_set_iff.mp hx).2 (W.mem_set_iff.mp hy).2 (W.mem_set_iff.mp hwW).2 hxy hyw
  have hxi : (extChartAt I q).symm (extChartAt I q x) = x :=
    (extChartAt I q).left_inv (by simpa [extChartAt_source] using (W.mem_set_iff.mp hx).1)
  have hwi : (extChartAt I q).symm (extChartAt I q w) = w :=
    (extChartAt I q).left_inv (by simpa [extChartAt_source] using (W.mem_set_iff.mp hwW).1)
  rw [hxi, hwi] at hxw_prec
  exact hxw_prec.trans hwz

/-- On a short segment of a future null geodesic staying inside `W.set`, the Whitehead `log`
between its endpoints is future causal or zero. -/
private lemma isCoordFutureCausalOrZero_of_futureNullGeodesic_small [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q)
    {u : ℝ → TangentBundle I M} {a b : ℝ} (hab : a ≤ b)
    (hgeo : S.IsGeodesicVelocityCurveOn u (Icc a b))
    (hnull : S.IsFutureNull (u a).proj (u a).snd)
    (hin : ∀ t ∈ Icc a b, (u t).proj ∈ W.set)
    (hsmall : (b - a) • (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ
        (u a).proj (u a).snd ∈ ball (0 : E) W.δVel) :
    W.IsCoordFutureCausalOrZero (extChartAt I q (u a).proj)
      (W.log (extChartAt I q (u a).proj) (extChartAt I q (u b).proj)) := by
  let φ := extChartAt I q
  let e := trivializationAt E (TangentSpace I) q
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hxa : φ (u a).proj ∈ W.coordSet := (W.mem_set_iff.mp (hin a ⟨le_rfl, le_rfl⟩)).2
    have hlog0 : W.log (φ (u a).proj) (φ (u a).proj) = 0 := by
      have h0 : (W.Φ 1 (φ (u a).proj, 0)).1 = φ (u a).proj := by
        have hsc := (W.Φ_scale (φ (u a).proj) (W.eucBall_subset hxa) 0 (mem_ball_self W.hδVel)
          0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
        simpa [W.Φ_zero (φ (u a).proj, 0) ⟨W.eucBall_subset hxa, mem_ball_self W.hδVel⟩] using hsc
      have h := W.log_exp (φ (u a).proj) 0 hxa (mem_ball_self W.hδVel) (by rwa [h0])
      rwa [h0] at h
    rw [hlog0]; simp [WhiteheadNbhd.IsCoordFutureCausalOrZero]
  · set x := φ (u a).proj
    set y := φ (u b).proj
    have hx : x ∈ W.coordSet := (W.mem_set_iff.mp (hin a ⟨le_rfl, hlt.le⟩)).2
    have hy : y ∈ W.coordSet := (W.mem_set_iff.mp (hin b ⟨hlt.le, le_rfl⟩)).2
    set v : E := (b - a) • e.continuousLinearMapAt ℝ (u a).proj (u a).snd
    -- Compare `r ↦ u (a + (b - a) * r)` and `r ↦ ⟨φ.symm (W.Φ r (x, v)).1, e.symmL ... (W.Φ r (x,
    -- v)).2⟩` on `[0, 1]`.
    have hlen : 0 < b - a := sub_pos.mpr hlt
    have hgeo_sc : S.IsGeodesicVelocityCurveOn
        (fun r ↦
          (⟨(u (a + (b - a) * r)).proj, (b - a) • (u (a + (b - a) * r)).snd⟩ : TangentBundle I M))
        (Icc 0 1) := by
      have h1 := S.isGeodesicVelocityCurveOn_comp_affine hgeo (b - a) a
      have hsub : Icc (0 : ℝ) 1 ⊆ (fun r ↦ (b - a) * r + a) ⁻¹' Icc a b := fun r hr ↦ by
        change (b - a) * r + a ∈ Icc a b
        exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
      have h2 := h1.mono hsub
      have hEq : (fun r ↦ (⟨(u ((b - a) * r + a)).proj, (b - a) • (u ((b - a) * r + a)).snd⟩ :
          TangentBundle I M)) =
          fun r ↦ (⟨(u (a + (b - a) * r)).proj, (b - a) • (u (a + (b - a) * r)).snd⟩ :
            TangentBundle I M) := by
        funext r; rw [add_comm]
      rwa [hEq] at h2
    have hz : (x, v) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel := ⟨W.eucBall_subset hx, hsmall⟩
    have hgeo_Φ : S.IsGeodesicVelocityCurveOn
        (fun r ↦ (⟨φ.symm (W.Φ r (x, v)).1, e.symmL ℝ (φ.symm (W.Φ r (x, v)).1) (W.Φ r (x, v)).2⟩ :
          TangentBundle I M)) (Icc 0 1) := by
      have hsrc : ∀ r ∈ Icc (0 : ℝ) 1, φ.symm (W.Φ r (x, v)).1 ∈ (chartAt H q).source :=
        fun r hr ↦ by
        have hxt := (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz).1
        simpa [φ, extChartAt_source] using φ.map_target hxt
      rw [S.isGeodesicVelocityCurveOn_iff_coord (uniqueDiffOn_Icc zero_lt_one) hsrc]
      have hα_eq : ∀ r ∈ Icc (0 : ℝ) 1, φ (φ.symm (W.Φ r (x, v)).1) = (W.Φ r (x, v)).1 := fun r hr ↦
        φ.right_inv (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz).1
      have hv_eq : ∀ r ∈ Icc (0 : ℝ) 1,
          e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (x, v)).1)
            (e.symmL ℝ (φ.symm (W.Φ r (x, v)).1) (W.Φ r (x, v)).2) = (W.Φ r (x, v)).2 :=
              fun r hr ↦ by
        have hbase : φ.symm (W.Φ r (x, v)).1 ∈ e.baseSet := by
          simpa [e, TangentBundle.trivializationAt_baseSet] using hsrc r hr
        rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase,
          e.apply_mk_symm hbase]
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · exact (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt r
          (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz).2).hasDerivWithinAt.congr
          (fun s hs ↦ hα_eq s hs) (hα_eq r hr)).congr_deriv (hv_eq r hr).symm
      · refine (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt r
          (W.Φ_ode r ⟨by linarith [hr.1], by linarith [hr.2]⟩ _ hz).2).hasDerivWithinAt.congr
          (fun s hs ↦ hv_eq s hs) (hv_eq r hr)).congr_deriv ?_
        change -S.christoffel q (W.Φ r (x, v)).1 (W.Φ r (x, v)).2 (W.Φ r (x, v)).2 =
          -S.christoffel q (φ (φ.symm (W.Φ r (x, v)).1))
            (e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (x, v)).1)
              (e.symmL ℝ (φ.symm (W.Φ r (x, v)).1) (W.Φ r (x, v)).2))
            (e.continuousLinearMapAt ℝ (φ.symm (W.Φ r (x, v)).1)
              (e.symmL ℝ (φ.symm (W.Φ r (x, v)).1) (W.Φ r (x, v)).2))
        rw [hα_eq r hr, hv_eq r hr]
    have hmatch0 : (⟨φ.symm (W.Φ 0 (x, v)).1,
      e.symmL ℝ (φ.symm (W.Φ 0 (x, v)).1) (W.Φ 0 (x, v)).2⟩ :
        TangentBundle I M) =
        ⟨(u (a + (b - a) * 0)).proj, (b - a) • (u (a + (b - a) * 0)).snd⟩ := by
      have ha_src : (u a).proj ∈ (chartAt H q).source :=
        (W.mem_set_iff.mp (hin a ⟨le_rfl, hlt.le⟩)).1
      have ha_base : (u a).proj ∈ e.baseSet := by
        simpa [e, TangentBundle.trivializationAt_baseSet] using ha_src
      have hx_inv : φ.symm x = (u a).proj :=
        φ.left_inv (by simpa [φ, extChartAt_source] using ha_src)
      rw [W.Φ_zero _ hz, mul_zero, add_zero]
      refine TotalSpace.ext hx_inv ?_
      have hsym : e.symmL ℝ (u a).proj v = (b - a) • (u a).snd := by
        dsimp only [v]
        rw [map_smul, Trivialization.symmL_apply e ha_base,
          e.continuousLinearMapAt_apply_of_mem ℝ ha_base,
          e.symm_apply_apply_mk ha_base]
      have haux : ∀ {p₁ p₂ : M} (h : p₁ = p₂) (w₁ : TangentSpace I p₁) (w₂ : TangentSpace I p₂),
          (h ▸ w₁) = w₂ → HEq w₁ w₂ := by
        rintro p₁ _ rfl w₁ _ rfl; exact HEq.rfl
      refine haux hx_inv _ _ ?_
      have haux2 : ∀ {p₁ p₂ : M} (h : p₁ = p₂),
          h ▸ e.symmL ℝ p₁ v = e.symmL ℝ p₂ v := by rintro p₁ _ rfl; rfl
      rw [haux2 hx_inv, hsym]
    have hEq1 := congrArg TotalSpace.proj
      (S.isGeodesicVelocityCurveOn_unique isPreconnected_Icc (uniqueDiffOn_Icc zero_lt_one)
        hgeo_Φ hgeo_sc ⟨le_rfl, zero_le_one⟩ hmatch0 ⟨zero_le_one, le_rfl⟩)
    dsimp only at hEq1
    have harg1 : a + (b - a) * 1 = b := by ring
    rw [harg1] at hEq1
    have hΦ1_eq : (W.Φ 1 (x, v)).1 = y := by
      have h1 := congrArg φ hEq1
      have hxt := (W.Φ_ode 1 ⟨by norm_num, by norm_num⟩ _ hz).1
      rwa [φ.right_inv hxt] at h1
    have hlog_eq : W.log x y = v := by
      have h := W.log_exp x v hx hsmall (by rwa [hΦ1_eq])
      rwa [hΦ1_eq] at h
    rw [hlog_eq]
    have ha_src : (u a).proj ∈ (chartAt H q).source := (W.mem_set_iff.mp (hin a ⟨le_rfl, hlt.le⟩)).1
    have ha_base : (u a).proj ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using ha_src
    have hx_inv : φ.symm x = (u a).proj :=
      φ.left_inv (by simpa [φ, extChartAt_source] using ha_src)
    have hsym_v : e.symmL ℝ (φ.symm x) v = (b - a) • (u a).snd := by
      rw [hx_inv]; dsimp only [v]
      rw [map_smul, Trivialization.symmL_apply e ha_base,
        e.continuousLinearMapAt_apply_of_mem ℝ ha_base, e.symm_apply_apply_mk ha_base]
    have hsym_T : e.symmL ℝ (φ.symm x)
      (e.continuousLinearMapAt ℝ (φ.symm x) (S.timeOrientation (φ.symm x))) =
        S.timeOrientation (u a).proj := by
      rw [hx_inv, Trivialization.symmL_apply e ha_base,
        e.continuousLinearMapAt_apply_of_mem ℝ ha_base,
        e.symm_apply_apply_mk ha_base]
    have hnull_v : S.IsFutureNull (u a).proj ((b - a) • (u a).snd) :=
      S.isFutureNull_smul hlen hnull
    dsimp only [WhiteheadNbhd.IsCoordFutureCausalOrZero]
    rw [S.metricInCoord_apply, S.metricInCoord_apply, hsym_v, hsym_T, hx_inv]
    exact ⟨hnull_v.1.2.le, hnull_v.2.le⟩

/-- **Global push-up along a future null geodesic:** if `p ≪ (u a).proj` and `u` is a future null
geodesic on `[a, b]` (`a ≤ b`), then `p ≪ (u b).proj`. -/
theorem pushUp_along_futureNullGeodesic [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {u : ℝ → TangentBundle I M} {a b : ℝ} (hab : a ≤ b)
    (hgeo : S.IsGeodesicVelocityCurveOn u (Icc a b))
    (hnull : S.IsFutureNull (u a).proj (u a).snd)
    {p : M} (hp : S.ChronologicallyPrecedes p (u a).proj) :
    S.ChronologicallyPrecedes p (u b).proj := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hp
  have hu_cont : ContinuousOn u (Icc a b) := hgeo.continuousOn (uniqueDiffOn_Icc hlt)
  have hp_cont : ContinuousOn (fun t ↦ (u t).proj) (Icc a b) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp_continuousOn hu_cont
  -- Cover `Icc a b` by open neighborhoods where `(u t).proj ∈ W.set` AND the coordinate velocity
  -- norm is bounded.
  have hloc : ∀ t ∈ Icc a b, ∃ δ > 0, ∃ (q : M) (W : S.WhiteheadNbhd q),
      (∀ r ∈ Icc a b, |r - t| < δ → (u r).proj ∈ W.set) ∧
      (∀ r ∈ Icc a b, |r - t| < δ → ∀ h : ℝ, 0 ≤ h → h < δ →
        h • (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ (u r).proj (u r).snd ∈
          ball (0 : E) W.δVel) := by
    intro t ht
    set q := (u t).proj
    obtain ⟨W⟩ := WhiteheadNbhd.exists_whiteheadNbhd S q
    let e := trivializationAt E (TangentSpace I) q
    have hmemW : {r : ℝ | (u r).proj ∈ W.set} ∈ 𝓝[Icc a b] t :=
      (hp_cont t ht).eventually (W.isOpen_set.mem_nhds W.center_mem_set)
    rw [Metric.mem_nhdsWithin_iff] at hmemW
    obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := hmemW
    -- Continuity of `r ↦ ‖(e (u r)).2‖` at `t` gives a bound `M` on `ball t δ₂ ∩ Icc a b`.
    have hsrc_t : u t ∈ e.source := by
      rw [e.source_eq]; change (u t).proj ∈ e.baseSet
      exact FiberBundle.mem_baseSet_trivializationAt' q
    have hv_cont : ContinuousWithinAt (fun r ↦ ‖(e (u r)).2‖) (Icc a b) t :=
      (continuous_norm.comp continuous_snd).continuousAt.comp_continuousWithinAt
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc_t)).comp_continuousWithinAt
          (hu_cont t ht))
    have hbd_ev : {r : ℝ | ‖(e (u r)).2‖ < ‖(e (u t)).2‖ + 1} ∈ 𝓝[Icc a b] t :=
      hv_cont.eventually (gt_mem_nhds (lt_add_one _))
    rw [Metric.mem_nhdsWithin_iff] at hbd_ev
    obtain ⟨δ₂, hδ₂, hδ₂sub⟩ := hbd_ev
    set M : ℝ := ‖(e (u t)).2‖ + 1
    have hM_pos : 0 < M := by linarith [norm_nonneg (e (u t)).2]
    set δ : ℝ := min (min δ₁ δ₂) (W.δVel / (2 * M))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (div_pos W.hδVel (by positivity))
    refine ⟨δ, hδ_pos, q, W, fun r hr hdist ↦ hδ₁sub ⟨by
        rw [mem_ball, Real.dist_eq];
        exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hr⟩,
      fun r hr hdist h hh0 hhδ ↦ ?_⟩
    have hrW : (u r).proj ∈ W.set := hδ₁sub ⟨by
      rw [mem_ball, Real.dist_eq];
      exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hr⟩
    have hrbase : (u r).proj ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using (W.mem_set_iff.mp hrW).1
    have hnr : ‖(e (u r)).2‖ < M := hδ₂sub ⟨by
      rw [mem_ball, Real.dist_eq];
      exact hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)), hr⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hh0,
      e.continuousLinearMapAt_apply_of_mem ℝ hrbase]
    have hδ_le : δ ≤ W.δVel / (2 * M) := min_le_right _ _
    calc h * ‖(e (u r)).2‖ ≤ (W.δVel / (2 * M)) * M :=
          mul_le_mul (hhδ.le.trans hδ_le) hnr.le (norm_nonneg _)
            (div_pos W.hδVel (by positivity)).le
      _ = W.δVel / 2 := by field_simp [hM_pos.ne']
      _ < W.δVel := half_lt_self W.hδVel
  choose δ hδ_pos q_of W_of hW_mem hW_sm using fun t : Icc a b ↦ hloc t.1 t.2
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc a b ↦ ball t.1 (δ t / 2))
    (fun _ ↦ isOpen_ball) (fun r hr ↦
      mem_iUnion.mpr ⟨⟨r, hr⟩, mem_ball_self (half_pos (hδ_pos ⟨r, hr⟩))⟩)
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hF ⟨le_rfl, hlt.le⟩; simp [hemp] at this
  set δ_min : ℝ := F.inf' hFne (fun t ↦ δ t / 2)
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hFne).mpr fun t _ ↦ half_pos (hδ_pos t)
  set N : ℕ := Nat.ceil ((b - a) / δ_min) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hstep_lt : (b - a) / (N : ℝ) < δ_min := by
    rw [div_lt_iff₀ hN_real]
    have h1 := (div_le_iff₀ hδ_min_pos).mp (Nat.le_ceil ((b - a) / δ_min))
    have h2 : (N : ℝ) = (Nat.ceil ((b - a) / δ_min) : ℝ) + 1 := by push_cast [N]; ring
    rw [h2]; nlinarith
  let pt : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / N)
  have hpt_Icc : ∀ k ≤ N, pt k ∈ Icc a b := fun k hk ↦ by
    refine ⟨?_, ?_⟩
    · dsimp [pt]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, div_pos (sub_pos.mpr hlt) hN_real]
    · have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      have h1 : (k : ℝ) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
        mul_le_mul_of_nonneg_right hk' (div_pos (sub_pos.mpr hlt) hN_real).le
      rw [mul_div_cancel₀ _ hN_real.ne'] at h1
      dsimp [pt]; linarith
  have hind : ∀ k ≤ N, S.ChronologicallyPrecedes p (u (pt k)).proj := by
    intro k
    induction k with
    | zero => intro _; simpa [pt] using hp
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hptk : pt k ∈ Icc a b := hpt_Icc k (Nat.le_of_succ_le hk)
      have hptk1 : pt (k + 1) ∈ Icc a b := hpt_Icc (k + 1) hk
      have hstep_eq : pt (k + 1) - pt k = (b - a) / N := by dsimp [pt]; push_cast; ring
      have hle_k : pt k ≤ pt (k + 1) := by linarith [div_pos (sub_pos.mpr hlt) hN_real]
      obtain ⟨c, hcF, hcball⟩ := mem_iUnion₂.mp (hF hptk)
      have hδc : δ_min ≤ δ c / 2 := Finset.inf'_le (fun s ↦ δ s / 2) hcF
      have hdist_c : ∀ r ∈ Icc (pt k) (pt (k + 1)), |r - c.1| < δ c := fun r hr ↦ by
        have h1 : |pt k - c.1| < δ c / 2 := by simpa [mem_ball, Real.dist_eq] using hcball
        have h2 : |r - pt k| ≤ (b - a) / N := by
          rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith [hr.2]
        have htri : |r - c.1| ≤ |r - pt k| + |pt k - c.1| := by
          have : r - c.1 = (r - pt k) + (pt k - c.1) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      have hinW : ∀ r ∈ Icc (pt k) (pt (k + 1)), (u r).proj ∈ (W_of c).set := fun r hr ↦
        hW_mem c r ⟨hptk.1.trans hr.1, hr.2.trans hptk1.2⟩ (hdist_c r hr)
      have hnull_k : S.IsFutureNull (u (pt k)).proj (u (pt k)).snd :=
        S.isFutureNull_of_isGeodesicVelocityCurveOn hlt hgeo hnull hptk
      have hsm_k := hW_sm c (pt k) hptk (hdist_c (pt k) ⟨le_rfl, hle_k⟩) (pt (k + 1) - pt k)
        (sub_nonneg.mpr hle_k) (by linarith [hstep_lt, hδc, hδ_pos c])
      have hcaus := isCoordFutureCausalOrZero_of_futureNullGeodesic_small (W_of c) hle_k
        (hgeo.mono (Icc_subset_Icc hptk.1 hptk1.2)) hnull_k hinW hsm_k
      exact pushUp_across_whitehead (W_of c) hprev (hinW (pt k) ⟨le_rfl, hle_k⟩)
        (hinW (pt (k + 1)) ⟨hle_k, le_rfl⟩) hcaus
  have hptN : pt N = b := by dsimp [pt]; rw [mul_div_cancel₀ _ hN_real.ne']; ring
  simpa [hptN] using hind N le_rfl

/-- **Global push-back along a future null geodesic:** if `(u b).proj ≪ r` and `u` is a future null
geodesic on `[a, b]` (`a ≤ b`), then `(u a).proj ≪ r`. -/
theorem pushBack_along_futureNullGeodesic [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {u : ℝ → TangentBundle I M} {a b : ℝ} (hab : a ≤ b)
    (hgeo : S.IsGeodesicVelocityCurveOn u (Icc a b))
    (hnull : S.IsFutureNull (u a).proj (u a).snd)
    {r : M} (hr : S.ChronologicallyPrecedes (u b).proj r) :
    S.ChronologicallyPrecedes (u a).proj r := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hr
  have hu_cont : ContinuousOn u (Icc a b) := hgeo.continuousOn (uniqueDiffOn_Icc hlt)
  have hp_cont : ContinuousOn (fun t ↦ (u t).proj) (Icc a b) :=
    (FiberBundle.continuous_proj E (TangentSpace I)).comp_continuousOn hu_cont
  have hloc : ∀ t ∈ Icc a b, ∃ δ > 0, ∃ (q : M) (W : S.WhiteheadNbhd q),
      (∀ s ∈ Icc a b, |s - t| < δ → (u s).proj ∈ W.set) ∧
      (∀ s ∈ Icc a b, |s - t| < δ → ∀ h : ℝ, 0 ≤ h → h < δ →
        h • (trivializationAt E (TangentSpace I) q).continuousLinearMapAt ℝ (u s).proj (u s).snd ∈
          ball (0 : E) W.δVel) := by
    intro t ht
    set q := (u t).proj
    obtain ⟨W⟩ := WhiteheadNbhd.exists_whiteheadNbhd S q
    let e := trivializationAt E (TangentSpace I) q
    have hmemW : {s : ℝ | (u s).proj ∈ W.set} ∈ 𝓝[Icc a b] t :=
      (hp_cont t ht).eventually (W.isOpen_set.mem_nhds W.center_mem_set)
    rw [Metric.mem_nhdsWithin_iff] at hmemW
    obtain ⟨δ₁, hδ₁, hδ₁sub⟩ := hmemW
    have hsrc_t : u t ∈ e.source := by
      rw [e.source_eq]; change (u t).proj ∈ e.baseSet
      exact FiberBundle.mem_baseSet_trivializationAt' q
    have hv_cont : ContinuousWithinAt (fun s ↦ ‖(e (u s)).2‖) (Icc a b) t :=
      (continuous_norm.comp continuous_snd).continuousAt.comp_continuousWithinAt
        ((e.continuousOn.continuousAt (e.open_source.mem_nhds hsrc_t)).comp_continuousWithinAt
          (hu_cont t ht))
    have hbd_ev : {s : ℝ | ‖(e (u s)).2‖ < ‖(e (u t)).2‖ + 1} ∈ 𝓝[Icc a b] t :=
      hv_cont.eventually (gt_mem_nhds (lt_add_one _))
    rw [Metric.mem_nhdsWithin_iff] at hbd_ev
    obtain ⟨δ₂, hδ₂, hδ₂sub⟩ := hbd_ev
    set M : ℝ := ‖(e (u t)).2‖ + 1
    have hM_pos : 0 < M := by linarith [norm_nonneg (e (u t)).2]
    set δ : ℝ := min (min δ₁ δ₂) (W.δVel / (2 * M))
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (div_pos W.hδVel (by positivity))
    refine ⟨δ, hδ_pos, q, W, fun s hs hdist ↦ hδ₁sub ⟨by
        rw [mem_ball, Real.dist_eq];
        exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hs⟩,
      fun s hs hdist h hh0 hhδ ↦ ?_⟩
    have hsW : (u s).proj ∈ W.set := hδ₁sub ⟨by
      rw [mem_ball, Real.dist_eq];
      exact hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)), hs⟩
    have hsbase : (u s).proj ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet] using (W.mem_set_iff.mp hsW).1
    have hns : ‖(e (u s)).2‖ < M := hδ₂sub ⟨by
      rw [mem_ball, Real.dist_eq];
      exact hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)), hs⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hh0,
      e.continuousLinearMapAt_apply_of_mem ℝ hsbase]
    calc h * ‖(e (u s)).2‖ ≤ (W.δVel / (2 * M)) * M :=
          mul_le_mul (hhδ.le.trans (min_le_right _ _)) hns.le (norm_nonneg _)
            (div_pos W.hδVel (by positivity)).le
      _ = W.δVel / 2 := by field_simp [hM_pos.ne']
      _ < W.δVel := half_lt_self W.hδVel
  choose δ hδ_pos q_of W_of hW_mem hW_sm using fun t : Icc a b ↦ hloc t.1 t.2
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc a b ↦ ball t.1 (δ t / 2))
    (fun _ ↦ isOpen_ball) (fun s hs ↦
      mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (half_pos (hδ_pos ⟨s, hs⟩))⟩)
  have hFne : F.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hF ⟨le_rfl, hlt.le⟩; simp [hemp] at this
  set δ_min : ℝ := F.inf' hFne (fun t ↦ δ t / 2)
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hFne).mpr fun t _ ↦ half_pos (hδ_pos t)
  set N : ℕ := Nat.ceil ((b - a) / δ_min) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hstep_lt : (b - a) / (N : ℝ) < δ_min := by
    rw [div_lt_iff₀ hN_real]
    have h1 := (div_le_iff₀ hδ_min_pos).mp (Nat.le_ceil ((b - a) / δ_min))
    have h2 : (N : ℝ) = (Nat.ceil ((b - a) / δ_min) : ℝ) + 1 := by push_cast [N]; ring
    rw [h2]; nlinarith
  let pt : ℕ → ℝ := fun k ↦ b - (k : ℝ) * ((b - a) / N)
  have hpt_Icc : ∀ k ≤ N, pt k ∈ Icc a b := fun k hk ↦ by
    have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    have h1 : (k : ℝ) * ((b - a) / N) ≤ (N : ℝ) * ((b - a) / N) :=
      mul_le_mul_of_nonneg_right hk' (div_pos (sub_pos.mpr hlt) hN_real).le
    rw [mul_div_cancel₀ _ hN_real.ne'] at h1
    exact ⟨by dsimp [pt]; linarith,
      by dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) k, div_pos (sub_pos.mpr hlt) hN_real]⟩
  have hind : ∀ k ≤ N, S.ChronologicallyPrecedes (u (pt k)).proj r := by
    intro k
    induction k with
    | zero => intro _; simpa [pt] using hr
    | succ k ih =>
      intro hk
      have hprev := ih (Nat.le_of_succ_le hk)
      have hptk : pt k ∈ Icc a b := hpt_Icc k (Nat.le_of_succ_le hk)
      have hptk1 : pt (k + 1) ∈ Icc a b := hpt_Icc (k + 1) hk
      have hstep_eq : pt k - pt (k + 1) = (b - a) / N := by dsimp [pt]; push_cast; ring
      have hle_k : pt (k + 1) ≤ pt k := by linarith [div_pos (sub_pos.mpr hlt) hN_real]
      obtain ⟨c, hcF, hcball⟩ := mem_iUnion₂.mp (hF hptk1)
      have hδc : δ_min ≤ δ c / 2 := Finset.inf'_le (fun s ↦ δ s / 2) hcF
      have hdist_c : ∀ s ∈ Icc (pt (k + 1)) (pt k), |s - c.1| < δ c := fun s hs ↦ by
        have h1 : |pt (k + 1) - c.1| < δ c / 2 := by simpa [mem_ball, Real.dist_eq] using hcball
        have h2 : |s - pt (k + 1)| ≤ (b - a) / N := by
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
        have htri : |s - c.1| ≤ |s - pt (k + 1)| + |pt (k + 1) - c.1| := by
          have : s - c.1 = (s - pt (k + 1)) + (pt (k + 1) - c.1) := by ring
          rw [this]; exact abs_add_le _ _
        linarith
      have hinW : ∀ s ∈ Icc (pt (k + 1)) (pt k), (u s).proj ∈ (W_of c).set := fun s hs ↦
        hW_mem c s ⟨hptk1.1.trans hs.1, hs.2.trans hptk.2⟩ (hdist_c s hs)
      have hnull_k1 : S.IsFutureNull (u (pt (k + 1))).proj (u (pt (k + 1))).snd :=
        S.isFutureNull_of_isGeodesicVelocityCurveOn hlt hgeo hnull hptk1
      have hsm_k1 := hW_sm c (pt (k + 1)) hptk1 (hdist_c (pt (k + 1)) ⟨le_rfl, hle_k⟩)
        (pt k - pt (k + 1)) (sub_nonneg.mpr hle_k) (by linarith [hstep_lt, hδc, hδ_pos c])
      have hcaus := isCoordFutureCausalOrZero_of_futureNullGeodesic_small (W_of c) hle_k
        (hgeo.mono (Icc_subset_Icc hptk1.1 hptk.2)) hnull_k1 hinW hsm_k1
      exact pushBack_across_whitehead (W_of c) (hinW (pt (k + 1)) ⟨le_rfl, hle_k⟩)
        (hinW (pt k) ⟨hle_k, le_rfl⟩) hcaus hprev
  have hptN : pt N = a := by dsimp [pt]; rw [mul_div_cancel₀ _ hN_real.ne']; ring
  simpa [hptN] using hind N le_rfl

/-! ### 6. Infinite Whitehead grids, Cauchy-blocking, and the achronal null generator theorem -/

/-- Any continuous curve `γ : ℝ → M` on `[0, ∞)` admits a strictly increasing grid `t : ℕ → ℝ`
with `t 0 = 0`, `t k → ∞`, `t (k + 1) - t k → 0`, and Whitehead half-balls `W_k` covering every
step `γ '' Icc (t k) (t (k + 1))`. -/
private lemma exists_infinite_whitehead_grid [T2Space M] [I.Boundaryless]
    {S : Spacetime I M} {γ : ℝ → M} (hcont : Continuous γ) :
    ∃ t : ℕ → ℝ, t 0 = 0 ∧ StrictMono t ∧ Tendsto t atTop atTop ∧
      Tendsto (fun k ↦ t (k + 1) - t k) atTop (𝓝 0) ∧
      ∀ k : ℕ, ∃ (q : M) (W : S.WhiteheadNbhd q), ∀ r ∈ Icc (t k) (t (k + 1)), γ r ∈ W.halfSet := by
  have hunit (m : ℕ) := exists_whitehead_subdivision (S := S) (a := (m : ℝ)) (b := (m : ℝ) + 1)
    (step_max := 1 / ((m : ℝ) + 1)) (lt_add_one _) (by positivity) hcont.continuousOn
  choose N hN_pos hN_step hN_W using hunit
  let idx : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ p ↦
    if p.2 + 1 < N p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)
  have hidx_succ : ∀ k : ℕ, idx (k + 1) =
      if (idx k).2 + 1 < N (idx k).1 then ((idx k).1, (idx k).2 + 1) else ((idx k).1 + 1, 0) :=
    fun _ ↦ rfl
  have hidx_lt : ∀ k : ℕ, (idx k).2 < N (idx k).1 := by
    intro k
    induction k with
    | zero => exact hN_pos 0
    | succ k _ =>
      rw [hidx_succ k]
      split_ifs with h
      · exact h
      · exact hN_pos _
  let t : ℕ → ℝ := fun k ↦ (idx k).1 + (idx k).2 * (1 / (N (idx k).1 : ℝ))
  have ht0 : t 0 = 0 := by simp [t, idx]
  have hstep_eq : ∀ k : ℕ, t (k + 1) = t k + 1 / (N (idx k).1 : ℝ) := by
    intro k
    have hNpos : (0 : ℝ) < N (idx k).1 := Nat.cast_pos.mpr (hN_pos _)
    dsimp only [t]
    rw [hidx_succ k]
    split_ifs with h
    · push_cast; ring
    · have heq : (idx k).2 + 1 = N (idx k).1 :=
        le_antisymm (Nat.succ_le_of_lt (hidx_lt k)) (not_lt.mp h)
      have heq' : ((idx k).2 : ℝ) + 1 = (N (idx k).1 : ℝ) := by exact_mod_cast heq
      have h1 : (((idx k).2 : ℝ) + 1) * (1 / (N (idx k).1 : ℝ)) = 1 := by
        rw [heq']; field_simp [hNpos.ne']
      push_cast; linarith
  have ht_mono : StrictMono t := strictMono_nat_of_lt_succ fun k ↦ by
    rw [hstep_eq k]; linarith [one_div_pos.mpr (Nat.cast_pos (α := ℝ).mpr (hN_pos (idx k).1))]
  let cum : ℕ → ℕ := Nat.rec 0 fun m acc ↦ acc + N m
  have hidx_add : ∀ m j : ℕ, j < N m → idx (cum m + j) = (m, j) := by
    intro m
    induction m with
    | zero =>
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        have hprev := ih (Nat.lt_of_succ_lt hj)
        rw [← Nat.add_assoc, hidx_succ, hprev]; simp [hj]
    | succ m ih =>
      have h0 : idx (cum (m + 1)) = (m + 1, 0) := by
        have hnm : 0 < N m := hN_pos m
        have hlast : idx (cum m + (N m - 1)) = (m, N m - 1) :=
          ih (N m - 1) (Nat.sub_lt hnm Nat.one_pos)
        have hstep1 : cum (m + 1) = (cum m + (N m - 1)) + 1 := by
          change cum m + N m = cum m + (N m - 1) + 1; omega
        rw [hstep1, hidx_succ, hlast]
        have hnot : ¬ (N m - 1 + 1 < N m) := by omega
        simp [hnot]
      intro j hj
      induction j with
      | zero => simpa using h0
      | succ j ihj =>
        have hprev := ihj (Nat.lt_of_succ_lt hj)
        rw [← Nat.add_assoc, hidx_succ, hprev]; simp [hj]
  have hidx_fst_mono : Monotone (fun k ↦ (idx k).1) := monotone_nat_of_le_succ fun k ↦ by
    change (idx k).1 ≤ (if (idx k).2 + 1 < N (idx k).1 then ((idx k).1,
      (idx k).2 + 1) else ((idx k).1 + 1, 0)).1
    split_ifs <;> omega
  have hidx_fst_top : Tendsto (fun k ↦ (idx k).1) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨cum M, fun k hk ↦ ?_⟩
    have hcm : (idx (cum M)).1 = M := by
      have := hidx_add M 0 (hN_pos M); simpa using congrArg Prod.fst this
    rw [← hcm]
    exact hidx_fst_mono hk
  have ht_top : Tendsto t atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro R
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.mp hidx_fst_top (Nat.ceil (max R 0))
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 : (Nat.ceil (max R 0) : ℝ) ≤ ((idx k).1 : ℝ) := by exact_mod_cast hK k hk
    have h2 : R ≤ (Nat.ceil (max R 0) : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
    have h3 : 0 ≤ ((idx k).2 : ℝ) * (1 / (N (idx k).1 : ℝ)) := by positivity
    dsimp [t]; linarith
  have hdiff_zero : Tendsto (fun k ↦ t (k + 1) - t k) atTop (𝓝 0) := by
    have hbd : ∀ k : ℕ, 0 ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ 1 / (((idx k).1 : ℝ) + 1) :=
      fun k ↦ by
      rw [hstep_eq k, add_sub_cancel_left]
      refine ⟨by positivity, ?_⟩
      simpa using hN_step (idx k).1
    have htop_real : Tendsto (fun k ↦ (((idx k).1 : ℝ) + 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hidx_fst_top).atTop_add tendsto_const_nhds
    have hrhs : Tendsto (fun k ↦ 1 / (((idx k).1 : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htop_real
    exact squeeze_zero (fun k ↦ (hbd k).1) (fun k ↦ (hbd k).2) hrhs
  refine ⟨t, ht0, ht_mono, ht_top, hdiff_zero, fun k ↦ ?_⟩
  obtain ⟨q, W, hW⟩ := hN_W (idx k).1 ⟨(idx k).2, hidx_lt k⟩
  refine ⟨q, W, fun r hr ↦ hW r ?_⟩
  have hEq1 : ((idx k).1 : ℝ) +
    ((idx k).2 : ℝ) * ((((idx k).1 : ℝ) + 1 - (idx k).1) / N (idx k).1) = t k := by
    dsimp [t]; ring
  have hEq2 : ((idx k).1 : ℝ) +
    (((idx k).2 : ℝ) + 1) * ((((idx k).1 : ℝ) + 1 - (idx k).1) / N (idx k).1) =
      t (k + 1) := by
    rw [hstep_eq k]; dsimp [t]; ring
  rwa [hEq1, hEq2]

/-- Uniform convergence on `[u, w]` of curves `σ n` into an open set `U` implies `σ n r ∈ U`
for all `r ∈ Icc u w` and all sufficiently large `n`. -/
private lemma eventually_mapsTo_of_tendstoUniformlyOn {X : Type*} [MetricSpace X]
    {σ : ℕ → ℝ → X} {γ : ℝ → X} {a b : ℝ} {U : Set X}
    (hU : IsOpen U) (hγ_cont : ContinuousOn γ (Icc a b))
    (hunif : TendstoUniformlyOn σ γ atTop (Icc a b))
    (hin : ∀ r ∈ Icc a b, γ r ∈ U) :
    ∀ᶠ n in atTop, ∀ r ∈ Icc a b, σ n r ∈ U := by
  by_cases hab : b < a
  · exact Filter.Eventually.of_forall fun _ r hr ↦ absurd (hr.1.trans hr.2) (not_le.mpr hab)
  · have hcomp : IsCompact (γ '' Icc a b) := isCompact_Icc.image_of_continuousOn hγ_cont
    have hsub : γ '' Icc a b ⊆ U := by rintro _ ⟨r, hr, rfl⟩; exact hin r hr
    obtain ⟨ε, hε, hεsub⟩ := hcomp.exists_thickening_subset_open hU hsub
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε] with n hn r hr
    apply hεsub
    rw [Metric.mem_thickening_iff]
    exact ⟨γ r, ⟨r, hr, rfl⟩, by rw [dist_comm]; exact hn r hr⟩

/-- Passing a limit of coordinate future timelike `W.log` pairs `(a_n, b_n) → (a, b)` inside
`W.set` yields `W.IsCoordFutureCausalOrZero (φ a) (W.log (φ a) (φ b))`. Defined outside any
`MetricSpace` instance so topological unification is instant. -/
private lemma isCoordFutureCausalOrZero_of_tendsto_futureTimelike [I.Boundaryless]
    {S : Spacetime I M} {q : M} (W : S.WhiteheadNbhd q)
    {an bn : ℕ → M} {a b : M} (ha : a ∈ W.set) (hb : b ∈ W.set)
    (han : Tendsto an atTop (𝓝 a)) (hbn : Tendsto bn atTop (𝓝 b))
    (htl : ∀ᶠ n in atTop, W.IsCoordFutureTimelike (extChartAt I q (an n))
      (W.log (extChartAt I q (an n)) (extChartAt I q (bn n)))) :
    W.IsCoordFutureCausalOrZero (extChartAt I q a)
      (W.log (extChartAt I q a) (extChartAt I q b)) := by
  have ha_src : a ∈ (extChartAt I q).source := by
    simpa [extChartAt_source] using (W.mem_set_iff.mp ha).1
  have hb_src : b ∈ (extChartAt I q).source := by
    simpa [extChartAt_source] using (W.mem_set_iff.mp hb).1
  have hxa : extChartAt I q a ∈ W.coordSet := (W.mem_set_iff.mp ha).2
  have hxb : extChartAt I q b ∈ W.coordSet := (W.mem_set_iff.mp hb).2
  have hφa : Tendsto (fun n ↦ extChartAt I q (an n)) atTop (𝓝 (extChartAt I q a)) :=
    ((continuousOn_extChartAt q).continuousAt
      ((isOpen_extChartAt_source q).mem_nhds ha_src)).tendsto.comp han
  have hφb : Tendsto (fun n ↦ extChartAt I q (bn n)) atTop (𝓝 (extChartAt I q b)) :=
    ((continuousOn_extChartAt q).continuousAt
      ((isOpen_extChartAt_source q).mem_nhds hb_src)).tendsto.comp hbn
  have hlog_lim : Tendsto (fun n ↦ W.log (extChartAt I q (an n)) (extChartAt I q (bn n))) atTop
      (𝓝 (W.log (extChartAt I q a) (extChartAt I q b))) := by
    have hcont : ContinuousAt (fun p : E × E ↦
      W.log p.1 p.2) (extChartAt I q a, extChartAt I q b) :=
      W.log_contDiff.continuousOn.continuousAt
        ((W.isOpen_coordSet.prod W.isOpen_coordSet).mem_nhds ⟨hxa, hxb⟩)
    exact hcont.tendsto.comp (hφa.prodMk_nhds hφb)
  have hG_lim := tendsto_metricInCoord_of_tendsto (S := S) (q := q)
    (W.coordSet_subset_target hxa) hφa hlog_lim hlog_lim
  have hTfn_lim :=
    (continuousAt_coordTimeOrientation S q (W.coordSet_subset_target hxa)).tendsto.comp hφa
  have hT_lim := tendsto_metricInCoord_of_tendsto (S := S) (q := q)
    (W.coordSet_subset_target hxa) hφa hlog_lim hTfn_lim
  exact ⟨le_of_tendsto hG_lim (htl.mono fun _ h ↦ h.1.le),
    le_of_tendsto hT_lim (htl.mono fun _ h ↦ h.2.le)⟩

/-- **Forward limit curve local properties:** if `σ_n` are unit-speed future timelike curves with
`L_n → ∞` converging uniformly on compact sets to `γ`, then inside any Whitehead neighborhood `W`,
`γ u ≤_W γ w` for `0 ≤ u ≤ w`, and `γ` cannot have a limit as `t → ∞`. -/
private lemma limit_curve_forward_props [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [I.Boundaryless] {S : Spacetime I M} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {σ : ℕ → ℝ → M} {L : ℕ → ℝ} {γ : ℝ → M}
    (hL_top : Tendsto L atTop atTop)
    (hγ_cont : Continuous γ)
    (hunif : letI := S.completeMetricSpace f hf; ∀ a b : ℝ, TendstoUniformlyOn σ γ atTop (Icc a b))
    (hlog_n : ∀ (n : ℕ) {q : M} (W : S.WhiteheadNbhd q) {u w : ℝ}, 0 ≤ u → u < w → w ≤ L n →
      (∀ r ∈ Icc u w, σ n r ∈ W.set) →
      W.IsCoordFutureTimelike (extChartAt I q (σ n u))
        (W.log (extChartAt I q (σ n u)) (extChartAt I q (σ n w))))
    (htime_n : ∀ (n : ℕ) {q : M} (W : S.WhiteheadNbhd q) {cW : ℝ}, 0 < cW →
      (∀ x ∈ W.closedHalfCoordSet, ∀ v : E,
        S.completeInner f ((extChartAt I q).symm x)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v) ≤
        (W.cTime / cW) ^ 2 * ‖v‖ ^ 2) →
      ∀ {u w : ℝ}, 0 ≤ u → u ≤ w → w ≤ L n → (∀ r ∈ Icc u w, σ n r ∈ W.halfSet) →
      cW * (w - u) ≤ W.ℓ (extChartAt I q (σ n w)) - W.ℓ (extChartAt I q (σ n u))) :
    (∀ {q : M} (W : S.WhiteheadNbhd q) {u w : ℝ}, 0 ≤ u → u ≤ w →
      (∀ r ∈ Icc u w, γ r ∈ W.set) →
      W.IsCoordFutureCausalOrZero (extChartAt I q (γ u))
        (W.log (extChartAt I q (γ u)) (extChartAt I q (γ w)))) ∧
    (¬ ∃ z : M, Tendsto γ atTop (𝓝 z)) := by
  let : MetricSpace M := S.completeMetricSpace f hf
  refine ⟨?_, ?_⟩
  · intro q W u w hu huw hin
    let φ := extChartAt I q
    let e := trivializationAt E (TangentSpace I) q
    rcases eq_or_lt_of_le huw with rfl | hlt
    · have hxu : φ (γ u) ∈ W.coordSet := (W.mem_set_iff.mp (hin u ⟨le_rfl, le_rfl⟩)).2
      have hlog0 : W.log (φ (γ u)) (φ (γ u)) = 0 := by
        have h0 : (W.Φ 1 (φ (γ u), 0)).1 = φ (γ u) := by
          have hsc := (W.Φ_scale (φ (γ u)) (W.eucBall_subset hxu) 0 (mem_ball_self W.hδVel)
            0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
          simpa [W.Φ_zero (φ (γ u), 0) ⟨W.eucBall_subset hxu, mem_ball_self W.hδVel⟩] using hsc
        have h := W.log_exp (φ (γ u)) 0 hxu (mem_ball_self W.hδVel) (by rwa [h0])
        rwa [h0] at h
      rw [hlog0]; simp [WhiteheadNbhd.IsCoordFutureCausalOrZero]
    · have hev_in := eventually_mapsTo_of_tendstoUniformlyOn W.isOpen_set hγ_cont.continuousOn
        (hunif u w) hin
      have hev_L : ∀ᶠ n in atTop, w ≤ L n := hL_top.eventually (Filter.eventually_ge_atTop w)
      have hev_tl : ∀ᶠ n in atTop, W.IsCoordFutureTimelike (φ (σ n u))
          (W.log (φ (σ n u)) (φ (σ n w))) := by
        filter_upwards [hev_in, hev_L] with n hn hLn
        exact hlog_n n W hu hlt hLn hn
      have hσu : Tendsto (fun n ↦ σ n u) atTop (𝓝 (γ u)) :=
        (hunif u w).tendsto_at ⟨le_rfl, hlt.le⟩
      have hσw : Tendsto (fun n ↦ σ n w) atTop (𝓝 (γ w)) :=
        (hunif u w).tendsto_at ⟨hlt.le, le_rfl⟩
      exact isCoordFutureCausalOrZero_of_tendsto_futureTimelike W
        (hin u ⟨le_rfl, hlt.le⟩) (hin w ⟨hlt.le, le_rfl⟩) hσu hσw hev_tl
  · -- `γ` has no limit as `t → ∞`!
    rintro ⟨z, hz⟩
    obtain ⟨W⟩ := WhiteheadNbhd.exists_whiteheadNbhd S z
    obtain ⟨cW, hcW, hbd⟩ := W.exists_completeMetric_time_ratio f hf
    obtain ⟨T, hT⟩ :=
      Filter.eventually_atTop.mp (hz.eventually (W.isOpen_halfSet.mem_nhds W.center_mem_halfSet))
    set t₁ : ℝ := max T 0
    -- Bound `|W.ℓ x|` on compact `W.closedHalfCoordSet`.
    obtain ⟨Mℓ, hMℓ⟩ :=
      W.isCompact_closedHalfCoordSet.exists_bound_of_continuousOn W.ℓ.continuous.continuousOn
    set M : ℝ := max Mℓ 0
    set t₂ : ℝ := t₁ + (2 * M + 1) / cW
    have ht12 : t₁ ≤ t₂ := by
      have : 0 ≤ (2 * M + 1) / cW := div_nonneg (by linarith [le_max_right Mℓ 0]) hcW.le
      linarith
    have hin : ∀ r ∈ Icc t₁ t₂, γ r ∈ W.halfSet := fun r hr ↦ hT r ((le_max_left T 0).trans hr.1)
    have hev_in := eventually_mapsTo_of_tendstoUniformlyOn W.isOpen_halfSet hγ_cont.continuousOn
      (hunif t₁ t₂) hin
    have hev_L : ∀ᶠ n in atTop, t₂ ≤ L n := hL_top.eventually (Filter.eventually_ge_atTop t₂)
    obtain ⟨n, hn_in, hn_L⟩ := (hev_in.and hev_L).exists
    have hlb := htime_n n W hcW hbd (le_max_right T 0) ht12 hn_L hn_in
    have hb1 : |W.ℓ (extChartAt I z (σ n t₁))| ≤ M :=
      (Real.norm_eq_abs _ ▸
        hMℓ _ (W.halfCoordSet_subset_closed (W.mem_halfSet_iff.mp (hn_in t₁ ⟨le_rfl,
        ht12⟩)).2)).trans
        (le_max_left _ _)
    have hb2 : |W.ℓ (extChartAt I z (σ n t₂))| ≤ M :=
      (Real.norm_eq_abs _ ▸
        hMℓ _ (W.halfCoordSet_subset_closed (W.mem_halfSet_iff.mp (hn_in t₂ ⟨ht12,
        le_rfl⟩)).2)).trans
        (le_max_left _ _)
    have hdiff : cW * (t₂ - t₁) = 2 * M + 1 := by
      dsimp [t₂]; rw [add_sub_cancel_left]; field_simp [hcW.ne']
    rw [hdiff] at hlb
    linarith [(abs_le.mp hb1).1, (abs_le.mp hb2).2]

/-- **Backward limit curve local properties:** for reversed unit-speed curves `δ n s := σ n (L n -
s)`
with `L n → ∞` converging uniformly on compact sets to `δ`, inside any Whitehead neighborhood `W`,
`δ w ≤_W δ u` for `0 ≤ u ≤ w`, and `δ` cannot have a limit as `s → ∞`. -/
private lemma limit_curve_backward_props [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [I.Boundaryless] {S : Spacetime I M} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    {σ : ℕ → ℝ → M} {L : ℕ → ℝ} {δ : ℝ → M}
    (hL_top : Tendsto L atTop atTop)
    (hδ_cont : Continuous δ)
    (hunif : letI := S.completeMetricSpace f hf;
      ∀ a b : ℝ, TendstoUniformlyOn (fun n s ↦ σ n (L n - s)) δ atTop (Icc a b))
    (hlog_n : ∀ (n : ℕ) {q : M} (W : S.WhiteheadNbhd q) {u w : ℝ}, 0 ≤ u → u < w → w ≤ L n →
      (∀ r ∈ Icc u w, σ n r ∈ W.set) →
      W.IsCoordFutureTimelike (extChartAt I q (σ n u))
        (W.log (extChartAt I q (σ n u)) (extChartAt I q (σ n w))))
    (htime_n : ∀ (n : ℕ) {q : M} (W : S.WhiteheadNbhd q) {cW : ℝ}, 0 < cW →
      (∀ x ∈ W.closedHalfCoordSet, ∀ v : E,
        S.completeInner f ((extChartAt I q).symm x)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v)
          ((trivializationAt E (TangentSpace I) q).symmL ℝ ((extChartAt I q).symm x) v) ≤
        (W.cTime / cW) ^ 2 * ‖v‖ ^ 2) →
      ∀ {u w : ℝ}, 0 ≤ u → u ≤ w → w ≤ L n → (∀ r ∈ Icc u w, σ n r ∈ W.halfSet) →
      cW * (w - u) ≤ W.ℓ (extChartAt I q (σ n w)) - W.ℓ (extChartAt I q (σ n u))) :
    (∀ {q : M} (W : S.WhiteheadNbhd q) {u w : ℝ}, 0 ≤ u → u ≤ w →
      (∀ r ∈ Icc u w, δ r ∈ W.set) →
      W.IsCoordFutureCausalOrZero (extChartAt I q (δ w))
        (W.log (extChartAt I q (δ w)) (extChartAt I q (δ u)))) ∧
    (¬ ∃ z : M, Tendsto δ atTop (𝓝 z)) := by
  let : MetricSpace M := S.completeMetricSpace f hf
  refine ⟨?_, ?_⟩
  · intro q W u w hu huw hin
    let φ := extChartAt I q
    let e := trivializationAt E (TangentSpace I) q
    rcases eq_or_lt_of_le huw with rfl | hlt
    · have hxu : φ (δ u) ∈ W.coordSet := (W.mem_set_iff.mp (hin u ⟨le_rfl, le_rfl⟩)).2
      have hlog0 : W.log (φ (δ u)) (φ (δ u)) = 0 := by
        have h0 : (W.Φ 1 (φ (δ u), 0)).1 = φ (δ u) := by
          have hsc := (W.Φ_scale (φ (δ u)) (W.eucBall_subset hxu) 0 (mem_ball_self W.hδVel)
            0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
          simpa [W.Φ_zero (φ (δ u), 0) ⟨W.eucBall_subset hxu, mem_ball_self W.hδVel⟩] using hsc
        have h := W.log_exp (φ (δ u)) 0 hxu (mem_ball_self W.hδVel) (by rwa [h0])
        rwa [h0] at h
      rw [hlog0]; simp [WhiteheadNbhd.IsCoordFutureCausalOrZero]
    · have hev_in := eventually_mapsTo_of_tendstoUniformlyOn W.isOpen_set hδ_cont.continuousOn
        (hunif u w) hin
      have hev_L : ∀ᶠ n in atTop, w ≤ L n := hL_top.eventually (Filter.eventually_ge_atTop w)
      have hev_tl : ∀ᶠ n in atTop, W.IsCoordFutureTimelike (φ (σ n (L n - w)))
          (W.log (φ (σ n (L n - w))) (φ (σ n (L n - u)))) := by
        filter_upwards [hev_in, hev_L] with n hn hLn
        refine hlog_n n W (sub_nonneg.mpr hLn) (by linarith) (by linarith) fun r hr ↦ ?_
        have h1 := hn (L n - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
        simpa [sub_sub_cancel] using h1
      have hδw : Tendsto (fun n ↦ σ n (L n - w)) atTop (𝓝 (δ w)) :=
        (hunif u w).tendsto_at ⟨hlt.le, le_rfl⟩
      have hδu : Tendsto (fun n ↦ σ n (L n - u)) atTop (𝓝 (δ u)) :=
        (hunif u w).tendsto_at ⟨le_rfl, hlt.le⟩
      exact isCoordFutureCausalOrZero_of_tendsto_futureTimelike W
        (hin w ⟨hlt.le, le_rfl⟩) (hin u ⟨le_rfl, hlt.le⟩) hδw hδu hev_tl
  · rintro ⟨z, hz⟩
    obtain ⟨W⟩ := WhiteheadNbhd.exists_whiteheadNbhd S z
    obtain ⟨cW, hcW, hbd⟩ := W.exists_completeMetric_time_ratio f hf
    obtain ⟨T, hT⟩ :=
      Filter.eventually_atTop.mp (hz.eventually (W.isOpen_halfSet.mem_nhds W.center_mem_halfSet))
    set t₁ : ℝ := max T 0
    obtain ⟨Mℓ, hMℓ⟩ :=
      W.isCompact_closedHalfCoordSet.exists_bound_of_continuousOn W.ℓ.continuous.continuousOn
    set M : ℝ := max Mℓ 0
    set t₂ : ℝ := t₁ + (2 * M + 1) / cW
    have ht12 : t₁ ≤ t₂ := by
      have : 0 ≤ (2 * M + 1) / cW := div_nonneg (by linarith [le_max_right Mℓ 0]) hcW.le
      linarith
    have hin : ∀ r ∈ Icc t₁ t₂, δ r ∈ W.halfSet := fun r hr ↦ hT r ((le_max_left T 0).trans hr.1)
    have hev_in := eventually_mapsTo_of_tendstoUniformlyOn W.isOpen_halfSet hδ_cont.continuousOn
      (hunif t₁ t₂) hin
    have hev_L : ∀ᶠ n in atTop, t₂ ≤ L n := hL_top.eventually (Filter.eventually_ge_atTop t₂)
    obtain ⟨n, hn_in, hn_L⟩ := (hev_in.and hev_L).exists
    have hlb := htime_n n W hcW hbd (u := L n - t₂) (w := L n - t₁) (sub_nonneg.mpr hn_L)
      (by linarith [ht12]) (by linarith [le_max_right T 0]) fun r hr ↦ by
      have h1 := hn_in (L n - r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
      simpa [sub_sub_cancel] using h1
    have hb1 : |W.ℓ (extChartAt I z (σ n (L n - t₁)))| ≤ M :=
      (Real.norm_eq_abs _ ▸
        hMℓ _ (W.halfCoordSet_subset_closed (W.mem_halfSet_iff.mp (hn_in t₁ ⟨le_rfl,
        ht12⟩)).2)).trans
        (le_max_left _ _)
    have hb2 : |W.ℓ (extChartAt I z (σ n (L n - t₂)))| ≤ M :=
      (Real.norm_eq_abs _ ▸
        hMℓ _ (W.halfCoordSet_subset_closed (W.mem_halfSet_iff.mp (hn_in t₂ ⟨ht12,
        le_rfl⟩)).2)).trans
        (le_max_left _ _)
    have hdiff : cW * ((L n - t₁) - (L n - t₂)) = 2 * M + 1 := by
      have : (L n - t₁) - (L n - t₂) = (2 * M + 1) / cW := by dsimp [t₂]; ring
      rw [this]; field_simp [hcW.ne']
    rw [hdiff] at hlb
    linarith [(abs_le.mp hb1).2, (abs_le.mp hb2).1]

/-- **Existence of an achronal future null geodesic from `K` to any `x ∈ frontier (I⁺(K)) \ K`.**
In a connected, globally hyperbolic spacetime (admitting a Cauchy hypersurface `C`), every point
`x` on the future horismos `frontier (I⁺(K)) \ K` of a compact set `K` is connected to `K` by a
smooth future null geodesic `u` on `[0, b]` (`b > 0`) that never enters `I⁺(K)`. -/
theorem exists_achronal_null_geodesic_of_mem_frontier
    [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [I.Boundaryless]
    {S : Spacetime I M} {C K : Set M} (hC : S.IsCauchyHypersurface C) (hK : IsCompact K)
    {x : M} (hx : x ∈ frontier (S.chronologicalFuture K)) (hxK : x ∉ K) :
    ∃ (u : ℝ → TangentBundle I M) (b : ℝ), 0 < b ∧
      S.IsGeodesicVelocityCurveOn u (Icc 0 b) ∧
      (u 0).proj ∈ K ∧ (u b).proj = x ∧
      S.IsFutureNull (u 0).proj (u 0).snd ∧
      ∀ t ∈ Icc 0 b, (u t).proj ∉ S.chronologicalFuture K := by
  -- Smooth positive exhaustion `f` gives proper complete metric space `S.completeMetricSpace f hf`.
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := inferInstance
  obtain ⟨f, hf, _, hexh⟩ := exists_contMDiff_pos_isCompact_preimage_Iic (I := I) (M := M)
  let : MetricSpace M := S.completeMetricSpace f hf
  have : ProperSpace M := S.properSpace_completeMetricSpace f hf hexh
  have hx_not_fut : x ∉ S.chronologicalFuture K := by
    have h1 := hx.2
    rwa [(S.isOpen_chronologicalFuture K).interior_eq] at h1
  -- Pick a sequence `x_n ∈ I⁺(K)` with `x_n → x`, witnessed by `p_n ∈ K` and unit-speed curves
  -- `U_n`.
  have hseq : ∀ n : ℕ, ∃ y ∈ S.chronologicalFuture K, dist y x < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hne : (ball x (1 / ((n : ℝ) + 1)) ∩ S.chronologicalFuture K).Nonempty :=
      mem_closure_iff.mp hx.1 _ isOpen_ball (mem_ball_self (by positivity))
    obtain ⟨y, hyb, hyf⟩ := hne
    exact ⟨y, hyf, by simpa [mem_ball] using hyb⟩
  choose xn hxn_fut hxn_dist using hseq
  have hxn_lim : Tendsto xn atTop (𝓝 x) :=
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ (hxn_dist n).trans_le ((one_div_le_one_div (by positivity)
        (by positivity)).mpr (by exact_mod_cast Nat.succ_le_succ hn) |>.trans hN.le)⟩
  choose pn hpn_K hpn_prec using hxn_fut
  let U : ∀ n : ℕ, S.UnitSpeedTimelike f hf (pn n) (xn n) :=
    fun n ↦ Classical.choice (S.exists_unitSpeed_reparam hf (hpn_prec n))
  -- Step 1: Prove the lengths `L_n := (U n).L` are bounded above (Two-Case Cauchy-Blocking).
  have hL_bdd : BddAbove (range fun n ↦ (U n).L) := by
    by_contra hunb
    rw [bddAbove_def] at hunb; push Not at hunb
    -- Extract strictly increasing `ψ : ℕ → ℕ` with `(U (ψ n)).L → ∞`.
    have hgrow : ∀ (m : ℕ) (R : ℝ), ∃ n > m, R < (U n).L := by
      intro m R
      set Bmax : ℝ := max R ((Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        (fun k ↦ (U k).L))
      obtain ⟨_, ⟨n, rfl⟩, hgt⟩ := hunb Bmax
      refine ⟨n, ?_, (le_max_left R _).trans_lt hgt⟩
      by_contra hle; push Not at hle
      have h1 : (U n).L ≤ Bmax := (Finset.le_sup' (fun k ↦ (U k).L)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).trans (le_max_right _ _)
      linarith
    let ψ : ℕ → ℕ := Nat.rec (hgrow 0 1).choose fun k prev ↦ (hgrow prev ((k : ℝ) + 2)).choose
    have hψ_mono : StrictMono ψ :=
      strictMono_nat_of_lt_succ fun k ↦ (hgrow (ψ k) ((k : ℝ) + 2)).choose_spec.1
    have hLψ_top : Tendsto (fun k ↦ (U (ψ k)).L) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro R
      refine ⟨Nat.ceil (max R 0) + 1, fun k hk ↦ ?_⟩
      rcases k with _ | k'
      · omega
      · have h1 := (hgrow (ψ k') ((k' : ℝ) + 2)).choose_spec.2
        have h2 : R ≤ (k' : ℝ) + 2 := by
          have h3 : Nat.ceil (max R 0) ≤ k' := Nat.le_of_succ_le_succ hk
          have h4 : (Nat.ceil (max R 0) : ℝ) ≤ (k' : ℝ) := by exact_mod_cast h3
          linarith [le_max_left R 0, Nat.le_ceil (max R 0)]
        exact h2.trans h1.le
    -- Pass 1: Arzelà–Ascoli backward from `xn (ψ k) → x`.
    let δseq : ℕ → ℝ → M := fun k s ↦ (U (ψ k)).σ ((U (ψ k)).L - s)
    have hδ_lip : ∀ k s t, dist (δseq k s) (δseq k t) ≤ |s - t| := fun k s t ↦ by
      have h := (U (ψ k)).hlip ((U (ψ k)).L - s) ((U (ψ k)).L - t)
      have hEq : |((U (ψ k)).L - s) - ((U (ψ k)).L - t)| = |s - t| := by
        rw [show ((U (ψ k)).L - s) - ((U (ψ k)).L - t) = t - s by ring, abs_sub_comm]
      rwa [hEq] at h
    have hδ0 : Tendsto (fun k ↦ δseq k 0) atTop (𝓝 x) := by
      have hEq : (fun k ↦ δseq k 0) = fun k ↦ xn (ψ k) := by
        funext k; simp [δseq, (U (ψ k)).hL_eq]
      rw [hEq]; exact hxn_lim.comp hψ_mono.tendsto_atTop
    obtain ⟨φ₁, δ, hφ₁_mono, hδ_0, hδ_lip_lim, hδ_unif⟩ :=
      exists_limit_curve_of_lipschitz hδ_lip hδ0
    have hδ_cont : Continuous δ :=
      (LipschitzWith.mk_one fun s t ↦ by simpa [Real.dist_eq] using hδ_lip_lim s t).continuous
    obtain ⟨hδ_caus, hδ_nolim⟩ := limit_curve_backward_props hf
      (hLψ_top.comp hφ₁_mono.tendsto_atTop) hδ_cont hδ_unif
      (fun n _ W _ _ hu huw hLn hin ↦ (U (ψ (φ₁ n))).hlog W hu huw hLn hin)
      (fun n _ W _ hcW hbd _ _ hu huw hLn hin ↦ (U (ψ (φ₁ n))).htime W hcW hbd hu huw hLn hin)
    by_cases hcase1 : ∀ s ≥ (0 : ℝ), δ s ∉ S.chronologicalPast C
    · obtain ⟨t, ht0, ht_mono, ht_top, hdiff_zero, hgrid⟩ :=
        exists_infinite_whitehead_grid (S := S) hδ_cont
      have ht_nn : ∀ k : ℕ, 0 ≤ t k := fun k ↦ ht0 ▸ ht_mono.monotone (Nat.zero_le k)
      have hbase : ∃ w₀ : M, S.ChronologicallyPrecedes (δ (t 0)) w₀ ∧ dist w₀ (δ (t 0)) < 1 := by
        let η : ℝ → M := maximalMIntegralCurve (S.completeTimelikeField f) (δ (t 0))
        have hη_tl := S.isFutureTimelikeCurve_completeTimelikeField hf hexh (δ (t 0))
        have hη0 : η 0 = δ (t 0) :=
          maximalMIntegralCurve_zero (S.completeTimelikeField f) (δ (t 0))
        have hmem : {s : ℝ | η s ∈ ball (η 0) 1} ∈ 𝓝 (0 : ℝ) :=
          hη_tl.1.continuousAt.eventually (Metric.ball_mem_nhds (η 0) zero_lt_one)
        rw [Metric.mem_nhds_iff] at hmem
        obtain ⟨r, hr, hrsub⟩ := hmem
        refine ⟨η (r / 2), ⟨η, 0, r / 2, hη0, rfl, hη_tl.on_Icc (half_pos hr)⟩, ?_⟩
        have hb : η (r / 2) ∈ ball (η 0) 1 := hrsub (by
          rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
        simpa [mem_ball, hη0] using hb
      have hstep_w : ∀ (k : ℕ) (w : M), S.ChronologicallyPrecedes (δ (t k)) w →
          ∃ w' : M, S.ChronologicallyPrecedes (δ (t (k + 1))) w' ∧
            S.ChronologicallyPrecedes w' w ∧ dist w' (δ (t (k + 1))) < 1 / ((k : ℝ) + 2) := by
        intro k w hw
        obtain ⟨q, W, hW⟩ := hgrid k
        have hcaus : W.IsCoordFutureCausalOrZero (extChartAt I q (δ (t (k + 1))))
            (W.log (extChartAt I q (δ (t (k + 1)))) (extChartAt I q (δ (t k)))) :=
          hδ_caus W (ht_nn k) (ht_mono (Nat.lt_succ_self k)).le fun r hr ↦
            W.halfSet_subset_set (hW r hr)
        have hprec_all : S.ChronologicallyPrecedes (δ (t (k + 1))) w :=
          pushBack_across_whitehead W (W.halfSet_subset_set (hW (t (k +
            1)) ⟨(ht_mono (Nat.lt_succ_self k)).le, le_rfl⟩))
            (W.halfSet_subset_set (hW (t k) ⟨le_rfl, (ht_mono (Nat.lt_succ_self k)).le⟩)) hcaus hw
        obtain ⟨γw, a, b, ha, hb, hγw⟩ := hprec_all
        have hmem : {s : ℝ | γw s ∈ ball (δ (t (k + 1))) (1 / ((k : ℝ) + 2))} ∈ 𝓝[Icc a b] a :=
          (hγw.2.1 a ⟨le_rfl,
            hγw.1.le⟩).eventually
            (isOpen_ball.mem_nhds (by rw [ha]; exact mem_ball_self (by positivity)))
        rw [Metric.mem_nhdsWithin_iff] at hmem
        obtain ⟨r, hr, hrsub⟩ := hmem
        set c : ℝ := min ((a + b) / 2) (a + r / 2)
        have hac : a < c := lt_min (by linarith [hγw.1]) (by linarith)
        have hcb : c < b := lt_of_le_of_lt (min_le_left _ _) (by linarith [hγw.1])
        refine ⟨γw c, ⟨γw, a, c, ha, rfl, hγw.mono le_rfl hac hcb.le⟩,
          ⟨γw, c, b, rfl, hb, hγw.mono hac.le hcb le_rfl⟩, ?_⟩
        have hb' := hrsub ⟨by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hac.le)]
          linarith [min_le_right ((a + b) / 2) (a + r / 2)], ⟨hac.le, hcb.le⟩⟩
        simpa [mem_ball] using hb'
      let wPair : (k : ℕ) → {p : M // S.ChronologicallyPrecedes (δ (t k)) p ∧
        dist p (δ (t k)) < 1 / ((k : ℝ) + 1)} :=
        Nat.rec ⟨hbase.choose, hbase.choose_spec.1, by simpa using hbase.choose_spec.2⟩ fun k prev ↦
          let h := hstep_w k prev.1 prev.2.1
          ⟨h.choose, h.choose_spec.1, by push_cast; convert h.choose_spec.2.2 using 2; ring⟩
      let w : ℕ → M := fun k ↦ (wPair k).1
      have hw_step : ∀ k : ℕ, S.ChronologicallyPrecedes (w (k + 1)) (w k) := fun k ↦
        (hstep_w k (wPair k).1 (wPair k).2.1).choose_spec.2.1
      have hw_fut : ∀ k : ℕ, w k ∈ S.chronologicalFuture C := fun k ↦ by
        have hge0 : 0 ≤ S.cauchyTime hf hexh hC (δ (t k)) := by
          by_contra hlt; push Not at hlt
          have hp : δ (t k) ∈ S.chronologicalPast C := by
            rw [S.chronologicalPast_cauchy_eq hf hexh hC]; exact hlt
          exact hcase1 (t k) (ht_nn k) hp
        have hpos : 0 < S.cauchyTime hf hexh hC (w k) :=
          (S.cauchyTime_lt_of_chronologicallyPrecedes hf hexh hC (wPair k).2.1).1 hge0
        rw [S.chronologicalFuture_cauchy_eq hf hexh hC]
        exact hpos
      have hw_nolim : ¬ ∃ z : M, Tendsto w atTop (𝓝 z) := by
        rintro ⟨z, hz⟩
        apply hδ_nolim
        refine ⟨z, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hz (ε / 3) (by linarith)
        obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
        obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hdiff_zero (ε / 3) (by linarith)
        set K : ℕ := max K₁ (max K₂ K₃)
        refine ⟨t K, fun s hs ↦ ?_⟩
        have hex_gt : ∃ m : ℕ, s < t m := by
          obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp ht_top (s + 1)
          exact ⟨M, by linarith [hM M le_rfl]⟩
        let m₀ : ℕ := Nat.find hex_gt
        have hm₀_gt : s < t m₀ := Nat.find_spec hex_gt
        have hm₀_pos : 0 < m₀ := by
          by_contra h0; push Not at h0
          have hm0 : m₀ = 0 := Nat.le_zero.mp h0
          have htm0 : t m₀ = t 0 := congrArg t hm0
          linarith [ht_mono.monotone (Nat.zero_le K), hs, hm₀_gt, htm0]
        set k : ℕ := m₀ - 1
        have hk_le : t k ≤ s := by
          by_contra hgt; push Not at hgt
          exact Nat.find_min hex_gt (Nat.sub_lt hm₀_pos Nat.one_pos) hgt
        have hs_lt : s < t (k + 1) := by rwa [Nat.sub_add_cancel hm₀_pos]
        have hk_ge : K ≤ k := by
          by_contra hlt; push Not at hlt
          have h2 : t (k + 1) ≤ t K := ht_mono.monotone hlt
          linarith
        have h1 : dist (δ s) (δ (t k)) < ε / 3 := by
          have hle1 : dist (δ s) (δ (t k)) ≤ |s - t k| := hδ_lip_lim s (t k)
          rw [abs_of_nonneg (sub_nonneg.mpr hk_le)] at hle1
          have hlt2 : t (k + 1) - t k < ε / 3 := by
            have hk3 : K₃ ≤ k :=
              (le_max_right K₂ K₃).trans ((le_max_right K₁ (max K₂ K₃)).trans hk_ge)
            have := hK₃ k hk3
            rw [Real.dist_eq, sub_zero,
              abs_of_pos (sub_pos.mpr (ht_mono (Nat.lt_succ_self k)))] at this
            exact this
          linarith
        have h2 : dist (δ (t k)) (w k) < ε / 3 := by
          rw [dist_comm]
          have hlt1 := (wPair k).2.2
          have hge2 : K₂ ≤ k :=
            (le_max_left K₂ K₃).trans ((le_max_right K₁ (max K₂ K₃)).trans hk_ge)
          have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₂ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hge2)
          exact hlt1.trans_le (hdiv.trans hK₂.le)
        have h3 : dist (w k) z < ε / 3 := hK₁ k ((le_max_left K₁ (max K₂ K₃)).trans hk_ge)
        calc dist (δ s) z
            ≤ dist (δ s) (δ (t k)) + dist (δ (t k)) (w k) + dist (w k) z := dist_triangle4 _ _ _ _
          _ < ε / 3 + ε / 3 + ε / 3 := by linarith
          _ = ε := by ring
      exact not_exists_pastTimelike_chain_in_future hf hexh hC hw_step hw_fut hw_nolim
    · push Not at hcase1
      obtain ⟨s₀, hs₀_nn, hs₀_past⟩ := hcase1
      have hopen_past : IsOpen (S.chronologicalPast C) := S.isOpen_chronologicalPast C
      have hev_past : ∀ᶠ n in atTop, δseq (φ₁ n) s₀ ∈ S.chronologicalPast C :=
        ((hδ_unif s₀ s₀).tendsto_at ⟨le_rfl, le_rfl⟩).eventually (hopen_past.mem_nhds hs₀_past)
      have hev_L : ∀ᶠ n in atTop, s₀ + 1 ≤ (U (ψ (φ₁ n))).L :=
        (hLψ_top.comp hφ₁_mono.tendsto_atTop).eventually (Filter.eventually_ge_atTop (s₀ + 1))
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev_past.and hev_L)
      have hp_mem : ∀ n : ℕ, pn (ψ (φ₁ (n + N₀))) ∈ K := fun n ↦ hpn_K _
      obtain ⟨p, hpK, φ₂, hφ₂_mono, hp_lim⟩ := hK.tendsto_subseq hp_mem
      let idx₂ : ℕ → ℕ := fun n ↦ ψ (φ₁ (φ₂ n + N₀))
      have hL₂_top : Tendsto (fun n ↦ (U (idx₂ n)).L - s₀) atTop atTop :=
        (hLψ_top.comp (hφ₁_mono.comp (hφ₂_mono.add_const N₀)).tendsto_atTop).atTop_add
          tendsto_const_nhds
      have hσ_lip : ∀ n s t, dist ((U (idx₂ n)).σ s) ((U (idx₂ n)).σ t) ≤ |s - t| :=
        fun n s t ↦ (U (idx₂ n)).hlip s t
      have hσ0 : Tendsto (fun n ↦ (U (idx₂ n)).σ 0) atTop (𝓝 p) := by
        have hEq : (fun n ↦ (U (idx₂ n)).σ 0) = fun n ↦ pn (idx₂ n) := by
          funext n; exact (U (idx₂ n)).h0
        rw [hEq]; exact hp_lim
      obtain ⟨φ₃, γ, hφ₃_mono, hγ0, hγ_lip, hγ_unif⟩ := exists_limit_curve_of_lipschitz hσ_lip hσ0
      have hγ_cont : Continuous γ :=
        (LipschitzWith.mk_one fun s t ↦ by simpa [Real.dist_eq] using hγ_lip s t).continuous
      have hL₃_top : Tendsto (fun n ↦ (U (idx₂ (φ₃ n))).L) atTop atTop :=
        hLψ_top.comp ((hφ₁_mono.comp ((hφ₂_mono.add_const N₀).comp hφ₃_mono)).tendsto_atTop)
      obtain ⟨hγ_caus, hγ_nolim⟩ := limit_curve_forward_props hf hL₃_top hγ_cont hγ_unif
        (fun n _ W _ _ hu huw hLn hin ↦ (U (idx₂ (φ₃ n))).hlog W hu huw hLn hin)
        (fun n _ W _ hcW hbd _ _ hu huw hLn hin ↦ (U (idx₂ (φ₃ n))).htime W hcW hbd hu huw hLn hin)
      have hγ_not_fut : ∀ s ≥ (0 : ℝ), γ s ∉ S.chronologicalFuture C := by
        intro s hs hfut
        have hev_f : ∀ᶠ n in atTop, (U (idx₂ (φ₃ n))).σ s ∈ S.chronologicalFuture C :=
          ((hγ_unif s s).tendsto_at ⟨le_rfl, le_rfl⟩).eventually
            ((S.isOpen_chronologicalFuture C).mem_nhds hfut)
        have hev_Ls : ∀ᶠ n in atTop, s < (U (idx₂ (φ₃ n))).L - s₀ :=
          (hL₂_top.comp hφ₃_mono.tendsto_atTop).eventually (Filter.eventually_gt_atTop s)
        obtain ⟨n, hnf, hnL⟩ := (hev_f.and hev_Ls).exists
        have hpast_end : (U (idx₂ (φ₃ n))).σ ((U (idx₂ (φ₃ n))).L - s₀) ∈ S.chronologicalPast C :=
          (hN₀ (φ₂ (φ₃ n) + N₀) (Nat.le_add_left N₀ _)).1
        have hprec : S.ChronologicallyPrecedes ((U (idx₂ (φ₃ n))).σ s)
            ((U (idx₂ (φ₃ n))).σ ((U (idx₂ (φ₃ n))).L - s₀)) :=
          (U (idx₂ (φ₃ n))).hprec s ((U (idx₂ (φ₃ n))).L - s₀) hs hnL (by linarith)
        rw [S.chronologicalPast_cauchy_eq hf hexh hC] at hpast_end
        rw [S.chronologicalFuture_cauchy_eq hf hexh hC] at hnf
        have h1 : S.cauchyTime hf hexh hC ((U (idx₂ (φ₃ n))).σ s) < 0 :=
          (S.cauchyTime_lt_of_chronologicallyPrecedes hf hexh hC hprec).2 (le_of_lt hpast_end)
        have h3 : 0 < S.cauchyTime hf hexh hC ((U (idx₂ (φ₃ n))).σ s) := hnf
        linarith
      obtain ⟨t, ht0, ht_mono, ht_top, hdiff_zero, hgrid⟩ :=
        exists_infinite_whitehead_grid (S := S) hγ_cont
      have ht_nn : ∀ k : ℕ, 0 ≤ t k := fun k ↦ ht0 ▸ ht_mono.monotone (Nat.zero_le k)
      have hbase : ∃ z₀ : M, S.ChronologicallyPrecedes z₀ (γ (t 0)) ∧ dist z₀ (γ (t 0)) < 1 := by
        let η : ℝ → M := maximalMIntegralCurve (S.completeTimelikeField f) (γ (t 0))
        have hη_tl := S.isFutureTimelikeCurve_completeTimelikeField hf hexh (γ (t 0))
        have hη0 : η 0 = γ (t 0) :=
          maximalMIntegralCurve_zero (S.completeTimelikeField f) (γ (t 0))
        have hmem : {s : ℝ | η s ∈ ball (η 0) 1} ∈ 𝓝 (0 : ℝ) :=
          hη_tl.1.continuousAt.eventually (Metric.ball_mem_nhds (η 0) zero_lt_one)
        rw [Metric.mem_nhds_iff] at hmem
        obtain ⟨r, hr, hrsub⟩ := hmem
        refine ⟨η (-(r / 2)), ⟨η, -(r / 2), 0, rfl, hη0, hη_tl.on_Icc (by linarith)⟩, ?_⟩
        have hb : η (-(r / 2)) ∈ ball (η 0) 1 := hrsub (by
          rw [mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hr)];
          exact half_lt_self hr)
        simpa [mem_ball, hη0] using hb
      have hstep_z : ∀ (k : ℕ) (z : M), S.ChronologicallyPrecedes z (γ (t k)) →
          ∃ z' : M, S.ChronologicallyPrecedes z' (γ (t (k + 1))) ∧
            S.ChronologicallyPrecedes z z' ∧ dist z' (γ (t (k + 1))) < 1 / ((k : ℝ) + 2) := by
        intro k z hz
        obtain ⟨q, W, hW⟩ := hgrid k
        have hcaus : W.IsCoordFutureCausalOrZero (extChartAt I q (γ (t k)))
            (W.log (extChartAt I q (γ (t k))) (extChartAt I q (γ (t (k + 1))))) :=
          hγ_caus W (ht_nn k) (ht_mono (Nat.lt_succ_self k)).le fun r hr ↦
            W.halfSet_subset_set (hW r hr)
        have hprec_all : S.ChronologicallyPrecedes z (γ (t (k + 1))) :=
          pushUp_across_whitehead W hz
            (W.halfSet_subset_set (hW (t k) ⟨le_rfl, (ht_mono (Nat.lt_succ_self k)).le⟩))
            (W.halfSet_subset_set (hW (t (k + 1)) ⟨(ht_mono (Nat.lt_succ_self k)).le,
              le_rfl⟩)) hcaus
        obtain ⟨γz, a, b, ha, hb, hγz⟩ := hprec_all
        have hmem : {s : ℝ | γz s ∈ ball (γ (t (k + 1))) (1 / ((k : ℝ) + 2))} ∈ 𝓝[Icc a b] b :=
          (hγz.2.1 b ⟨hγz.1.le, le_rfl⟩).eventually
            (isOpen_ball.mem_nhds (by rw [hb]; exact mem_ball_self (by positivity)))
        rw [Metric.mem_nhdsWithin_iff] at hmem
        obtain ⟨r, hr, hrsub⟩ := hmem
        set c : ℝ := max ((a + b) / 2) (b - r / 2)
        have hac : a < c := lt_of_lt_of_le (by linarith [hγz.1]) (le_max_left _ _)
        have hcb : c < b := max_lt (by linarith [hγz.1]) (by linarith)
        refine ⟨γz c, ⟨γz, c, b, rfl, hb, hγz.mono hac.le hcb le_rfl⟩,
          ⟨γz, a, c, ha, rfl, hγz.mono le_rfl hac hcb.le⟩, ?_⟩
        have hb' := hrsub ⟨by
          rw [mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hcb.le)]
          linarith [le_max_right ((a + b) / 2) (b - r / 2)], ⟨hac.le, hcb.le⟩⟩
        simpa [mem_ball] using hb'
      let zPair : (k : ℕ) → {p : M // S.ChronologicallyPrecedes p (γ (t k)) ∧
        dist p (γ (t k)) < 1 / ((k : ℝ) + 1)} :=
        Nat.rec ⟨hbase.choose, hbase.choose_spec.1, by simpa using hbase.choose_spec.2⟩ fun k prev ↦
          let h := hstep_z k prev.1 prev.2.1
          ⟨h.choose, h.choose_spec.1, by push_cast; convert h.choose_spec.2.2 using 2; ring⟩
      let z : ℕ → M := fun k ↦ (zPair k).1
      have hz_step : ∀ k : ℕ, S.ChronologicallyPrecedes (z k) (z (k + 1)) := fun k ↦
        (hstep_z k (zPair k).1 (zPair k).2.1).choose_spec.2.1
      have hz_past : ∀ k : ℕ, z k ∈ S.chronologicalPast C := fun k ↦ by
        have hle0 : S.cauchyTime hf hexh hC (γ (t k)) ≤ 0 := by
          by_contra hgt; push Not at hgt
          have hf_mem : γ (t k) ∈ S.chronologicalFuture C := by
            rw [S.chronologicalFuture_cauchy_eq hf hexh hC]; exact hgt
          exact hγ_not_fut (t k) (ht_nn k) hf_mem
        have hneg : S.cauchyTime hf hexh hC (z k) < 0 :=
          (S.cauchyTime_lt_of_chronologicallyPrecedes hf hexh hC (zPair k).2.1).2 hle0
        rw [S.chronologicalPast_cauchy_eq hf hexh hC]
        exact hneg
      have hz_nolim : ¬ ∃ w : M, Tendsto z atTop (𝓝 w) := by
        rintro ⟨w, hw⟩
        apply hγ_nolim
        refine ⟨w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hw (ε / 3) (by linarith)
        obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (show 0 < ε / 3 by linarith)
        obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hdiff_zero (ε / 3) (by linarith)
        set K : ℕ := max K₁ (max K₂ K₃)
        refine ⟨t K, fun s hs ↦ ?_⟩
        have hex_gt : ∃ m : ℕ, s < t m := by
          obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp ht_top (s + 1)
          exact ⟨M, by linarith [hM M le_rfl]⟩
        let m₀ : ℕ := Nat.find hex_gt
        have hm₀_gt : s < t m₀ := Nat.find_spec hex_gt
        have hm₀_pos : 0 < m₀ := by
          by_contra h0; push Not at h0
          have hm0 : m₀ = 0 := Nat.le_zero.mp h0
          have htm0 : t m₀ = t 0 := congrArg t hm0
          linarith [ht_mono.monotone (Nat.zero_le K), hs, hm₀_gt, htm0]
        set k : ℕ := m₀ - 1
        have hk_le : t k ≤ s := by
          by_contra hgt; push Not at hgt
          exact Nat.find_min hex_gt (Nat.sub_lt hm₀_pos Nat.one_pos) hgt
        have hs_lt : s < t (k + 1) := by rwa [Nat.sub_add_cancel hm₀_pos]
        have hk_ge : K ≤ k := by
          by_contra hlt; push Not at hlt
          have h2 : t (k + 1) ≤ t K := ht_mono.monotone hlt
          linarith
        have h1 : dist (γ s) (γ (t k)) < ε / 3 := by
          have hle1 : dist (γ s) (γ (t k)) ≤ |s - t k| := hγ_lip s (t k)
          rw [abs_of_nonneg (sub_nonneg.mpr hk_le)] at hle1
          have hlt2 : t (k + 1) - t k < ε / 3 := by
            have hk3 : K₃ ≤ k :=
              (le_max_right K₂ K₃).trans ((le_max_right K₁ (max K₂ K₃)).trans hk_ge)
            have := hK₃ k hk3
            rw [Real.dist_eq, sub_zero,
              abs_of_pos (sub_pos.mpr (ht_mono (Nat.lt_succ_self k)))] at this
            exact this
          linarith
        have h2 : dist (γ (t k)) (z k) < ε / 3 := by
          rw [dist_comm]
          have hlt1 := (zPair k).2.2
          have hge2 : K₂ ≤ k :=
            (le_max_left K₂ K₃).trans ((le_max_right K₁ (max K₂ K₃)).trans hk_ge)
          have hdiv : 1 / ((k : ℝ) + 1) ≤ 1 / ((K₂ : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hge2)
          exact hlt1.trans_le (hdiv.trans hK₂.le)
        have h3 : dist (z k) w < ε / 3 := hK₁ k ((le_max_left K₁ (max K₂ K₃)).trans hk_ge)
        calc dist (γ s) w
            ≤ dist (γ s) (γ (t k)) + dist (γ (t k)) (z k) + dist (z k) w := dist_triangle4 _ _ _ _
          _ < ε / 3 + ε / 3 + ε / 3 := by linarith
          _ = ε := by ring
      exact not_exists_futureTimelike_chain_in_past hf hexh hC hz_step hz_past hz_nolim
  obtain ⟨L_max, hL_max⟩ := hL_bdd
  have hL_mem : ∀ n : ℕ, (U n).L ∈ Icc (0 : ℝ) L_max := fun n ↦ ⟨(U n).hL.le, hL_max ⟨n, rfl⟩⟩
  obtain ⟨L, hL_Icc, φ₁, hφ₁_mono, hL_lim⟩ := isCompact_Icc.tendsto_subseq hL_mem
  obtain ⟨p, hpK, φ₂, hφ₂_mono, hp_lim⟩ := hK.tendsto_subseq (fun n ↦ hpn_K (φ₁ n))
  let idx : ℕ → ℕ := fun n ↦ φ₁ (φ₂ n)
  have hidx_mono : StrictMono idx := hφ₁_mono.comp hφ₂_mono
  have hL_lim' : Tendsto (fun n ↦ (U (idx n)).L) atTop (𝓝 L) := hL_lim.comp hφ₂_mono.tendsto_atTop
  have hσ0_lim : Tendsto (fun n ↦ (U (idx n)).σ 0) atTop (𝓝 p) := by
    have hEq : (fun n ↦ (U (idx n)).σ 0) = fun n ↦ pn (idx n) := funext fun n ↦ (U (idx n)).h0
    rw [hEq]; exact hp_lim
  obtain ⟨φ₃, γ, hφ₃_mono, hγ0, hγ_lip, hγ_unif⟩ :=
    exists_limit_curve_of_lipschitz (fun n s t ↦ (U (idx n)).hlip s t) hσ0_lim
  let sub : ℕ → ℕ := fun n ↦ idx (φ₃ n)
  have hsub_mono : StrictMono sub := hidx_mono.comp hφ₃_mono
  have hL_sub : Tendsto (fun n ↦ (U (sub n)).L) atTop (𝓝 L) := hL_lim'.comp hφ₃_mono.tendsto_atTop
  have hγ_cont : Continuous γ :=
    (LipschitzWith.mk_one fun s t ↦ by simpa [Real.dist_eq] using hγ_lip s t).continuous
  -- Show `γ L = x` and hence `0 < L` (since `p ∈ K` and `x ∉ K`).
  have hγL : γ L = x := by
    have h1 : Tendsto (fun n ↦ (U (sub n)).σ L) atTop (𝓝 (γ L)) :=
      (hγ_unif L L).tendsto_at ⟨le_rfl, le_rfl⟩
    have h2 : Tendsto (fun n ↦ (U (sub n)).σ ((U (sub n)).L)) atTop (𝓝 x) := by
      have hEq : (fun n ↦ (U (sub n)).σ ((U (sub n)).L)) = fun n ↦ xn (sub n) :=
        funext fun n ↦ (U (sub n)).hL_eq
      rw [hEq]; exact hxn_lim.comp hsub_mono.tendsto_atTop
    have hdist0 : Tendsto (fun n ↦
      dist ((U (sub n)).σ L) ((U (sub n)).σ ((U (sub n)).L))) atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (U (sub n)).hlip L ((U (sub n)).L)) ?_
      have h := (tendsto_const_nhds (x := L)).sub hL_sub
      simpa using h.abs
    have hlim_dist : Tendsto (fun n ↦ dist ((U (sub n)).σ L) ((U (sub n)).σ ((U (sub n)).L))) atTop
        (𝓝 (dist (γ L) x)) := h1.dist h2
    exact dist_eq_zero.mp (tendsto_nhds_unique hlim_dist hdist0)
  have hL_pos : 0 < L := by
    refine lt_of_le_of_ne hL_Icc.1 (Ne.symm ?_)
    intro h0; rw [h0, hγ0] at hγL; exact hxK (hγL ▸ hpK)
  -- Step 3: Local causality & local strict time growth on `[0, L]`.
  -- Notice: for any `0 ≤ u < w ≤ L`, if `γ '' Icc u w ⊆ W.set`, approximate by `[u, w - ε]` (or
  -- `[u, min w (L_n)]`).
  have hγ_local_caus : ∀ {q : M} (W : S.WhiteheadNbhd q) {u w : ℝ}, 0 ≤ u → u ≤ w → w ≤ L →
      (∀ r ∈ Icc u w, γ r ∈ W.set) →
      W.IsCoordFutureCausalOrZero (extChartAt I q (γ u))
        (W.log (extChartAt I q (γ u)) (extChartAt I q (γ w))) := by
    intro q W u w hu huw hwL hin
    let φ := extChartAt I q
    let e := trivializationAt E (TangentSpace I) q
    rcases eq_or_lt_of_le huw with rfl | hlt
    · have hxu : φ (γ u) ∈ W.coordSet := (W.mem_set_iff.mp (hin u ⟨le_rfl, le_rfl⟩)).2
      have hlog0 : W.log (φ (γ u)) (φ (γ u)) = 0 := by
        have h0 : (W.Φ 1 (φ (γ u), 0)).1 = φ (γ u) := by
          have hsc := (W.Φ_scale (φ (γ u)) (W.eucBall_subset hxu) 0 (mem_ball_self W.hδVel)
            0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
          simpa [W.Φ_zero (φ (γ u), 0) ⟨W.eucBall_subset hxu, mem_ball_self W.hδVel⟩] using hsc
        have h := W.log_exp (φ (γ u)) 0 hxu (mem_ball_self W.hδVel) (by rwa [h0])
        rwa [h0] at h
      rw [hlog0]; simp [WhiteheadNbhd.IsCoordFutureCausalOrZero]
    · -- Use `w_n := min w (U (sub n)).L` so `u < w_n ≤ (U (sub n)).L` and `w_n → w`!
      set wn : ℕ → ℝ := fun n ↦ min w ((U (sub n)).L)
      have hwn_lim : Tendsto wn atTop (𝓝 w) := by
        have h := tendsto_const_nhds (x := w) |>.min hL_sub
        simpa [min_eq_left hwL] using h
      have hev_in := eventually_mapsTo_of_tendstoUniformlyOn W.isOpen_set hγ_cont.continuousOn
        (hγ_unif u w) hin
      have hev_gt : ∀ᶠ n in atTop, u < wn n := hwn_lim.eventually (lt_mem_nhds hlt)
      have hev_tl : ∀ᶠ n in atTop, W.IsCoordFutureTimelike (φ ((U (sub n)).σ u))
          (W.log (φ ((U (sub n)).σ u)) (φ ((U (sub n)).σ (wn n)))) := by
        filter_upwards [hev_in, hev_gt] with n hn hgt
        exact (U (sub n)).hlog W hu hgt (min_le_right _ _) fun r hr ↦
          hn r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
      have hσu : Tendsto (fun n ↦ (U (sub n)).σ u) atTop (𝓝 (γ u)) :=
        (hγ_unif u w).tendsto_at ⟨le_rfl, hlt.le⟩
      have hσw : Tendsto (fun n ↦ (U (sub n)).σ (wn n)) atTop (𝓝 (γ w)) := by
        have h1 : Tendsto (fun n ↦ (U (sub n)).σ w) atTop (𝓝 (γ w)) :=
          (hγ_unif u w).tendsto_at ⟨hlt.le, le_rfl⟩
        rw [Metric.tendsto_atTop] at h1 ⊢
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hwn_lim (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        calc dist ((U (sub n)).σ (wn n)) (γ w)
            ≤ dist ((U (sub n)).σ (wn n)) ((U (sub n)).σ w) + dist ((U (sub n)).σ w) (γ w) :=
              dist_triangle _ _ _
          _ ≤ |wn n - w| + dist ((U (sub n)).σ w) (γ w) := by gcongr; exact (U (sub n)).hlip _ _
          _ < ε / 2 + ε / 2 :=
            add_lt_add (by simpa [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans hn))
              (hN₁ n ((le_max_left _ _).trans hn))
          _ = ε := add_halves ε
      exact isCoordFutureCausalOrZero_of_tendsto_futureTimelike W
        (hin u ⟨le_rfl, hlt.le⟩) (hin w ⟨hlt.le, le_rfl⟩) hσu hσw hev_tl
  -- Step 4: Global push-up along `γ` on `[0, L]`: `z ≪ γ s` and `0 ≤ s ≤ t ≤ L` implies `z ≪ γ t`.
  have hγ_pushUp : ∀ {z : M} {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ L →
      S.ChronologicallyPrecedes z (γ s) → S.ChronologicallyPrecedes z (γ t) := by
    intro z s t hs hst htL hzs
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact hzs
    obtain ⟨N, hN_pos, _, hW⟩ :=
      exists_whitehead_subdivision (S := S) hlt zero_lt_one hγ_cont.continuousOn
    have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    let pt : ℕ → ℝ := fun k ↦ s + (k : ℝ) * ((t - s) / N)
    have hpt_Icc : ∀ k ≤ N, pt k ∈ Icc s t := fun k hk ↦ by
      have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
      have h1 : (k : ℝ) * ((t - s) / N) ≤ (N : ℝ) * ((t - s) / N) :=
        mul_le_mul_of_nonneg_right hk' (div_pos (sub_pos.mpr hlt) hN_real).le
      rw [mul_div_cancel₀ _ hN_real.ne'] at h1
      refine ⟨?_, ?_⟩
      · dsimp [pt]
        nlinarith [Nat.cast_nonneg (α := ℝ) k, div_pos (sub_pos.mpr hlt) hN_real]
      · dsimp [pt]; linarith
    have hind : ∀ k ≤ N, S.ChronologicallyPrecedes z (γ (pt k)) := by
      intro k
      induction k with
      | zero => intro _; simpa [pt] using hzs
      | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_succ_le hk)
        obtain ⟨q, W, hWk⟩ := hW ⟨k, hk⟩
        have hle_k : pt k ≤ pt (k + 1) := by
          dsimp [pt]; push_cast; linarith [div_pos (sub_pos.mpr hlt) hN_real]
        have hptk : pt k ∈ Icc s t := hpt_Icc k (Nat.le_of_succ_le hk)
        have hptk1 : pt (k + 1) ∈ Icc s t := hpt_Icc (k + 1) hk
        have hinW : ∀ r ∈ Icc (pt k) (pt (k + 1)), γ r ∈ W.set := fun r hr ↦
          W.halfSet_subset_set (hWk r (by simpa [pt] using hr))
        have hcaus := hγ_local_caus W (hs.trans hptk.1) hle_k (hptk1.2.trans htL) hinW
        exact pushUp_across_whitehead W hprev (hinW (pt k) ⟨le_rfl, hle_k⟩)
          (hinW (pt (k + 1)) ⟨hle_k, le_rfl⟩) hcaus
    have hptN : pt N = t := by dsimp [pt]; rw [mul_div_cancel₀ _ hN_real.ne']; ring
    simpa [hptN] using hind N le_rfl
  -- Step 5: Achronality of `γ`: for all `0 ≤ s < t ≤ L`, `¬ S.ChronologicallyPrecedes (γ s) (γ t)`.
  have hγ_achronal : ∀ {s t : ℝ}, 0 ≤ s → s < t → t ≤ L → ¬ S.ChronologicallyPrecedes (γ s) (γ t) :=
    by
    intro s t hs hst htL hprec
    -- Pick intermediate `w` with `γ s ≪ w ≪ γ t`.
    obtain ⟨γw, a, b, ha, hb, hγw⟩ := hprec
    set mid : ℝ := (a + b) / 2
    have hamid : a < mid := by dsimp [mid]; linarith [hγw.1]
    have hmidb : mid < b := by dsimp [mid]; linarith [hγw.1]
    have h1 : S.ChronologicallyPrecedes (γ s) (γw mid) :=
      ⟨γw, a, mid, ha, rfl, hγw.mono le_rfl hamid hmidb.le⟩
    have h2 : S.ChronologicallyPrecedes (γw mid) (γ t) :=
      ⟨γw, mid, b, rfl, hb, hγw.mono hamid.le hmidb le_rfl⟩
    -- Since `I⁻({γw mid})` is open and contains `γ s`, for large `n`, `(U (sub n)).σ s ≪ γw mid`.
    have hmem_past : γ s ∈ S.chronologicalPast {γw mid} := ⟨γw mid, rfl, h1⟩
    have hev_past : ∀ᶠ n in atTop, (U (sub n)).σ s ∈ S.chronologicalPast {γw mid} :=
      ((hγ_unif 0 L).tendsto_at ⟨hs, hst.le.trans htL⟩).eventually
        ((S.isOpen_chronologicalPast _).mem_nhds hmem_past)
    have hev_L : ∀ᶠ n in atTop, s < (U (sub n)).L :=
      hL_sub.eventually (lt_mem_nhds (hst.trans_le htL))
    obtain ⟨n, ⟨_, rfl, hσs_mid⟩, hnL⟩ := (hev_past.and hev_L).exists
    -- So `γw mid ∈ I⁺(K)`.
    have hmid_fut : γw mid ∈ S.chronologicalFuture K := by
      rcases eq_or_lt_of_le hs with rfl | hspos
      · exact ⟨pn (sub n), hpn_K _, by rwa [(U (sub n)).h0] at hσs_mid⟩
      · exact ⟨pn (sub n), hpn_K _,
          ((U (sub n)).h0 ▸ (U (sub n)).hprec 0 s le_rfl hspos hnL.le).trans hσs_mid⟩
    -- Push `γw mid ≪ γ t` forward along `γ|_{[t, L]}` to `γ L = x`.
    have hmid_x : S.ChronologicallyPrecedes (γw mid) x := by
      rw [← hγL]; exact hγ_pushUp (hs.trans hst.le) htL le_rfl h2
    obtain ⟨k₀, hk₀K, hk₀_mid⟩ := hmid_fut
    exact hx_not_fut ⟨k₀, hk₀K, hk₀_mid.trans hmid_x⟩
  -- Step 6: Subdivide `[0, L]` into `N` Whitehead half-balls; each piece is joined by a future null
  -- radial geodesic, and `corner_pushUp` forces collinearity at every junction.
  obtain ⟨N, hN_pos, _, hW⟩ :=
    exists_whitehead_subdivision (S := S) hL_pos zero_lt_one hγ_cont.continuousOn
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let pt : ℕ → ℝ := fun k ↦ (k : ℝ) * (L / N)
  have hpt0 : pt 0 = 0 := by simp [pt]
  have hptN : pt N = L := by dsimp [pt]; rw [mul_div_cancel₀ _ hN_real.ne']
  have hpt_mono : StrictMono pt := fun i j hij ↦ by
    dsimp [pt]; exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (div_pos hL_pos hN_real)
  have hpt_Icc : ∀ k ≤ N, pt k ∈ Icc 0 L := fun k hk ↦ by
    refine ⟨by dsimp [pt]; positivity, ?_⟩
    have hk' : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
    calc (k : ℝ) * (L / N) ≤ (N : ℝ) * (L / N) :=
          mul_le_mul_of_nonneg_right hk' (div_pos hL_pos hN_real).le
      _ = L := mul_div_cancel₀ L hN_real.ne'
  -- Each piece `i < N` yields a future null radial geodesic `seg i` on `Ioo (-2) 2` from `γ (pt i)`
  -- to `γ (pt (i+1))`.
  have hseg_ex (i : Fin N) : ∃ v₀ : TangentBundle I M,
      v₀.proj = γ (pt i.1) ∧ S.IsFutureNull v₀.proj v₀.snd ∧
      (1 : ℝ) ∈ S.geoDomain v₀ ∧ (S.maxGeo v₀ 1).proj = γ (pt (i.1 + 1)) := by
    obtain ⟨q, W, hWi⟩ := hW i
    let φ := extChartAt I q
    let e := trivializationAt E (TangentSpace I) q
    have hlt_i : pt i.1 < pt (i.1 + 1) := hpt_mono (Nat.lt_succ_self _)
    have hpti : pt i.1 ∈ Icc 0 L := hpt_Icc i.1 i.2.le
    have hpti1 : pt (i.1 + 1) ∈ Icc 0 L := hpt_Icc (i.1 + 1) i.2
    have hin_half : ∀ r ∈ Icc (pt i.1) (pt (i.1 + 1)), γ r ∈ W.halfSet := fun r hr ↦ by
      apply hWi r
      simpa [pt, zero_add] using hr
    have hin_set : ∀ r ∈ Icc (pt i.1) (pt (i.1 + 1)), γ r ∈ W.set := fun r hr ↦
      W.halfSet_subset_set (hin_half r hr)
    set x_i := φ (γ (pt i.1))
    set y_i := φ (γ (pt (i.1 + 1)))
    have hxi : x_i ∈ W.coordSet := (W.mem_set_iff.mp (hin_set _ ⟨le_rfl, hlt_i.le⟩)).2
    have hyi : y_i ∈ W.coordSet := (W.mem_set_iff.mp (hin_set _ ⟨hlt_i.le, le_rfl⟩)).2
    have hcaus := hγ_local_caus W hpti.1 hlt_i.le hpti1.2 hin_set
    -- `γ (pt i) ≠ γ (pt (i + 1))` by `W.exists_completeMetric_time_ratio` + `(U (sub n)).htime`.
    have hne : x_i ≠ y_i := by
      obtain ⟨cW, hcW, hbd⟩ := W.exists_completeMetric_time_ratio f hf
      set wn : ℕ → ℝ := fun n ↦ min (pt (i.1 + 1)) (U (sub n)).L
      have hwn_lim : Tendsto wn atTop (𝓝 (pt (i.1 + 1))) := by
        have h := (tendsto_const_nhds (x := pt (i.1 + 1))).min hL_sub
        simpa [min_eq_left hpti1.2] using h
      have hev_in := eventually_mapsTo_of_tendstoUniformlyOn W.isOpen_halfSet hγ_cont.continuousOn
        (hγ_unif (pt i.1) (pt (i.1 + 1))) hin_half
      have hev_ge : ∀ᶠ n in atTop, pt i.1 ≤ wn n := hwn_lim.eventually (le_mem_nhds hlt_i)
      have hle_n : ∀ᶠ n in atTop, cW * (wn n - pt i.1) ≤
          W.ℓ (φ ((U (sub n)).σ (wn n))) - W.ℓ (φ ((U (sub n)).σ (pt i.1))) := by
        filter_upwards [hev_in, hev_ge] with n hn hge
        exact (U (sub n)).htime W hcW hbd hpti.1 hge (min_le_right _ _) fun r hr ↦
          hn r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
      have hσu : Tendsto (fun n ↦ (U (sub n)).σ (pt i.1)) atTop (𝓝 (γ (pt i.1))) :=
        (hγ_unif (pt i.1) (pt (i.1 + 1))).tendsto_at ⟨le_rfl, hlt_i.le⟩
      have hσw : Tendsto (fun n ↦ (U (sub n)).σ (wn n)) atTop (𝓝 (γ (pt (i.1 + 1)))) := by
        have h1 : Tendsto (fun n ↦ (U (sub n)).σ (pt (i.1 + 1))) atTop (𝓝 (γ (pt (i.1 + 1)))) :=
          (hγ_unif (pt i.1) (pt (i.1 + 1))).tendsto_at ⟨hlt_i.le, le_rfl⟩
        rw [Metric.tendsto_atTop] at h1 ⊢
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hwn_lim (ε / 2) (half_pos hε)
        refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
        calc dist ((U (sub n)).σ (wn n)) (γ (pt (i.1 + 1)))
            ≤ dist ((U (sub n)).σ (wn n)) ((U (sub n)).σ (pt (i.1 + 1))) +
              dist ((U (sub n)).σ (pt (i.1 + 1))) (γ (pt (i.1 + 1))) := dist_triangle _ _ _
          _ ≤ |wn n - pt (i.1 + 1)| + dist ((U (sub n)).σ (pt (i.1 + 1))) (γ (pt (i.1 + 1))) := by
              gcongr; exact (U (sub n)).hlip _ _
          _ < ε / 2 + ε / 2 :=
            add_lt_add (by simpa [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans hn))
              (hN₁ n ((le_max_left _ _).trans hn))
          _ = ε := add_halves ε
      have hu_src : γ (pt i.1) ∈ φ.source := by
        simpa [φ, extChartAt_source] using (W.mem_set_iff.mp (hin_set _ ⟨le_rfl, hlt_i.le⟩)).1
      have hw_src : γ (pt (i.1 + 1)) ∈ φ.source := by
        simpa [φ, extChartAt_source] using (W.mem_set_iff.mp (hin_set _ ⟨hlt_i.le, le_rfl⟩)).1
      have hφu : Tendsto (fun n ↦ φ ((U (sub n)).σ (pt i.1))) atTop (𝓝 x_i) :=
        ((continuousOn_extChartAt q).continuousAt
          ((isOpen_extChartAt_source q).mem_nhds hu_src)).tendsto.comp hσu
      have hφw : Tendsto (fun n ↦ φ ((U (sub n)).σ (wn n))) atTop (𝓝 y_i) :=
        ((continuousOn_extChartAt q).continuousAt
          ((isOpen_extChartAt_source q).mem_nhds hw_src)).tendsto.comp hσw
      have hlim_rhs : Tendsto (fun n ↦
        W.ℓ (φ ((U (sub n)).σ (wn n))) - W.ℓ (φ ((U (sub n)).σ (pt i.1))))
          atTop (𝓝 (W.ℓ y_i - W.ℓ x_i)) :=
        (W.ℓ.continuous.tendsto _ |>.comp hφw).sub (W.ℓ.continuous.tendsto _ |>.comp hφu)
      have hlim_lhs : Tendsto (fun n ↦
        cW * (wn n - pt i.1)) atTop (𝓝 (cW * (pt (i.1 + 1) - pt i.1))) :=
        tendsto_const_nhds.mul (hwn_lim.sub tendsto_const_nhds)
      have hle_lim : cW * (pt (i.1 + 1) - pt i.1) ≤ W.ℓ y_i - W.ℓ x_i :=
        le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hle_n
      intro heq; rw [heq, sub_self] at hle_lim
      linarith [mul_pos hcW (sub_pos.mpr hlt_i)]
    -- `W.log x_i y_i ≠ 0` and cannot be future timelike (by achronality of `γ`).
    have hv_ne : W.log x_i y_i ≠ 0 := by
      intro h0
      have hexp := W.exp_log x_i y_i hxi hyi
      have hzero : (W.Φ 1 (x_i, 0)).1 = x_i := by
        have hsc := (W.Φ_scale x_i (W.eucBall_subset hxi) 0 (mem_ball_self W.hδVel)
          0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).1
        simpa [W.Φ_zero (x_i, 0) ⟨W.eucBall_subset hxi, mem_ball_self W.hδVel⟩] using hsc
      rw [h0, hzero] at hexp
      exact hne hexp
    have hnot_tl : ¬ W.IsCoordFutureTimelike x_i (W.log x_i y_i) := by
      intro htl
      have hprec := W.chronologicallyPrecedes_of_log_futureTimelike hxi hyi htl
      have hsrc0 : γ (pt i.1) ∈ φ.source := by
        simpa [φ, extChartAt_source] using (W.mem_set_iff.mp (hin_set _ ⟨le_rfl, hlt_i.le⟩)).1
      have hsrc1 : γ (pt (i.1 + 1)) ∈ φ.source := by
        simpa [φ, extChartAt_source] using (W.mem_set_iff.mp (hin_set _ ⟨hlt_i.le, le_rfl⟩)).1
      have hxi_inv : φ.symm x_i = γ (pt i.1) := φ.left_inv hsrc0
      have hyi_inv : φ.symm y_i = γ (pt (i.1 + 1)) := φ.left_inv hsrc1
      rw [hxi_inv, hyi_inv] at hprec
      exact hγ_achronal hpti.1 hlt_i hpti1.2 hprec
    -- Hence `W.log x_i y_i` is future null.
    have hxi_base : φ.symm x_i ∈ e.baseSet := by
      simpa [e, TangentBundle.trivializationAt_baseSet, φ, extChartAt_source] using
        φ.map_target (W.coordSet_subset_target hxi)
    have hT_eq : e.symmL ℝ (φ.symm x_i)
      (e.continuousLinearMapAt ℝ (φ.symm x_i) (S.timeOrientation (φ.symm x_i))) =
        S.timeOrientation (φ.symm x_i) := by
      rw [Trivialization.symmL_apply e hxi_base, e.continuousLinearMapAt_apply_of_mem ℝ hxi_base]
      exact e.symm_apply_apply_mk hxi_base _
    have hsym_ne : e.symmL ℝ (φ.symm x_i) (W.log x_i y_i) ≠ 0 := fun h0 ↦ hv_ne (by
      have h1 := congrArg (e.continuousLinearMapAt ℝ (φ.symm x_i)) h0
      rw [map_zero, Trivialization.symmL_apply e hxi_base,
        e.continuousLinearMapAt_apply_of_mem ℝ hxi_base,
        e.apply_mk_symm hxi_base] at h1
      exact h1)
    have hT_lt : S.metricInCoord q x_i (W.log x_i y_i)
        (e.continuousLinearMapAt ℝ (φ.symm x_i) (S.timeOrientation (φ.symm x_i))) < 0 := by
      refine lt_of_le_of_ne hcaus.2 fun hT0 ↦ ?_
      have h1 : S.g (φ.symm x_i) (S.timeOrientation (φ.symm x_i))
          (e.symmL ℝ (φ.symm x_i) (W.log x_i y_i)) = 0 := by
        rw [S.symm, ← hT_eq]; exact hT0
      exact S.g_ne_zero_of_timelike_causal (S.isFutureTimelike_timeOrientation _).1
        ⟨hsym_ne, hcaus.1⟩ h1
    have hnull_eq : S.metricInCoord q x_i (W.log x_i y_i) (W.log x_i y_i) = 0 :=
      le_antisymm hcaus.1 (not_lt.mp fun hlt ↦ hnot_tl ⟨hlt, hT_lt⟩)
    -- `W.radialGeoVel x_i y_i` is a geodesic on the OPEN interval `Ioo (-2) 2`, so `1 ∈ S.geoDomain
    -- (u 0)`.
    have hz_i : (x_i, W.log x_i y_i) ∈ ball (φ q) W.rBall ×ˢ ball (0 : E) W.δVel :=
      ⟨W.eucBall_subset hxi, W.log_mem_ball x_i y_i hxi hyi⟩
    have hgeo_open : S.IsGeodesicVelocityCurveOn (W.radialGeoVel x_i y_i) (Ioo (-2 : ℝ) 2) := by
      have hsrc : ∀ t ∈ Ioo (-2 : ℝ) 2, (W.radialGeoVel x_i y_i t).proj ∈ (chartAt H q).source :=
        fun t ht ↦ by
        change φ.symm (W.Φ t (x_i, W.log x_i y_i)).1 ∈ (chartAt H q).source
        simpa [φ, extChartAt_source] using φ.map_target (W.Φ_ode t ht _ hz_i).1
      rw [S.isGeodesicVelocityCurveOn_iff_coord isOpen_Ioo.uniqueDiffOn hsrc]
      have hα_eq : ∀ t ∈ Ioo (-2 : ℝ) 2,
        φ (W.radialGeoVel x_i y_i t).proj = (W.Φ t (x_i, W.log x_i y_i)).1 :=
        fun t ht ↦ φ.right_inv (W.Φ_ode t ht _ hz_i).1
      have hv_eq : ∀ t ∈ Ioo (-2 : ℝ) 2,
          e.continuousLinearMapAt ℝ (W.radialGeoVel x_i y_i t).proj (W.radialGeoVel x_i y_i t).snd =
          (W.Φ t (x_i, W.log x_i y_i)).2 := fun t ht ↦ by
        have hbase : φ.symm (W.Φ t (x_i, W.log x_i y_i)).1 ∈ e.baseSet := by
          have hs : φ.symm (W.Φ t (x_i, W.log x_i y_i)).1 ∈ (chartAt H q).source := hsrc t ht
          rwa [show e.baseSet = (chartAt H q).source from TangentBundle.trivializationAt_baseSet q]
        change e.continuousLinearMapAt ℝ (φ.symm (W.Φ t (x_i, W.log x_i y_i)).1)
          (e.symmL ℝ (φ.symm (W.Φ t (x_i, W.log x_i y_i)).1) (W.Φ t (x_i, W.log x_i y_i)).2) = _
        rw [Trivialization.symmL_apply e hbase, e.continuousLinearMapAt_apply_of_mem ℝ hbase,
          e.apply_mk_symm hbase]
      refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact (((ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivAt t
          (W.Φ_ode t ht _ hz_i).2).hasDerivWithinAt.congr (fun s hs ↦
            hα_eq s hs) (hα_eq t ht)).congr_deriv
          (hv_eq t ht).symm
      · refine (((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt t
          (W.Φ_ode t ht _ hz_i).2).hasDerivWithinAt.congr (fun s hs ↦
            hv_eq s hs) (hv_eq t ht)).congr_deriv ?_
        change -S.christoffel q (W.Φ t (x_i, W.log x_i y_i)).1 (W.Φ t (x_i, W.log x_i y_i)).2
            (W.Φ t (x_i, W.log x_i y_i)).2 =
          -S.christoffel q (φ (W.radialGeoVel x_i y_i t).proj)
            (e.continuousLinearMapAt ℝ (W.radialGeoVel x_i y_i t).proj
              (W.radialGeoVel x_i y_i t).snd)
            (e.continuousLinearMapAt ℝ (W.radialGeoVel x_i y_i t).proj
              (W.radialGeoVel x_i y_i t).snd)
        rw [hα_eq t ht, hv_eq t ht]
    obtain ⟨hdom_sub, hmax_eq⟩ := S.maxGeo_eq_of_isGeodesicVelocityCurveOn_open isOpen_Ioo
      ordConnected_Ioo ⟨by norm_num, by norm_num⟩ rfl hgeo_open
    have hu0 : W.radialGeoVel x_i y_i 0 = ⟨φ.symm x_i, e.symmL ℝ (φ.symm x_i) (W.log x_i y_i)⟩ := by
      dsimp only [WhiteheadNbhd.radialGeoVel]; rw [W.Φ_zero _ hz_i]
    have hsrc0 : γ (pt i.1) ∈ φ.source := by
      simpa [φ, extChartAt_source] using (W.mem_set_iff.mp (hin_set _ ⟨le_rfl, hlt_i.le⟩)).1
    have hsrc1 : γ (pt (i.1 + 1)) ∈ φ.source := by
      simpa [φ, extChartAt_source] using (W.mem_set_iff.mp (hin_set _ ⟨hlt_i.le, le_rfl⟩)).1
    have hxi_inv : φ.symm x_i = γ (pt i.1) := φ.left_inv hsrc0
    have hyi_inv : φ.symm y_i = γ (pt (i.1 + 1)) := φ.left_inv hsrc1
    refine ⟨W.radialGeoVel x_i y_i 0, by rw [hu0]; exact hxi_inv, ?_,
      hdom_sub ⟨by norm_num, by norm_num⟩, ?_⟩
    · rw [hu0]
      exact ⟨⟨hsym_ne, hnull_eq⟩, by rw [← hT_eq]; exact hT_lt⟩
    · rw [hmax_eq ⟨by norm_num, by norm_num⟩]
      dsimp only [WhiteheadNbhd.radialGeoVel]
      rw [W.exp_log x_i y_i hxi hyi, hyi_inv]
  -- Step 7: Glue the `N` future null geodesic segments inductively via `corner_pushUp`,
  -- `maxGeo_smul`, and `maxGeo_add`.
  have hglue : ∀ k : ℕ, 1 ≤ k → k ≤ N →
      ∃ (v₀ : TangentBundle I M) (b : ℝ), 0 < b ∧
        v₀.proj = γ (pt 0) ∧ S.IsFutureNull v₀.proj v₀.snd ∧
        b ∈ S.geoDomain v₀ ∧ (S.maxGeo v₀ b).proj = γ (pt k) := by
    intro k
    induction k with
    | zero => intro h1 _; omega
    | succ k ih =>
      intro _ hkN
      rcases k with _ | k'
      · obtain ⟨v₀, hv0p, hv0n, h1dom, h1eq⟩ := hseg_ex ⟨0, hkN⟩
        exact ⟨v₀, 1, zero_lt_one, hv0p, hv0n, h1dom, h1eq⟩
      · obtain ⟨v₀, b, hb_pos, hv0p, hv0n, hb_dom, hbeq⟩ :=
          ih (Nat.succ_pos _) (Nat.le_of_succ_le hkN)
        obtain ⟨v₁, hv1p, hv1n, h1dom, h1eq⟩ := hseg_ex ⟨k' + 1, hkN⟩
        have hm : (S.maxGeo v₀ b).proj = v₁.proj := hbeq.trans hv1p.symm
        -- Show `v₁.snd` and `hm ▸ (S.maxGeo v₀ b).snd` are positively proportional.
        have hprop : ∃ c > (0 : ℝ), v₁.snd = c • (hm ▸ (S.maxGeo v₀ b).snd) := by
          by_contra hnot
          set ε : ℝ := min b 1
          have hε_pos : 0 < ε := lt_min hb_pos zero_lt_one
          have hIcc_b : Icc (0 : ℝ) b ⊆ S.geoDomain v₀ := fun r hr ↦
            (S.ordConnected_geoDomain v₀).out (S.zero_mem_geoDomain v₀) hb_dom hr
          have hIcc_1 : Icc (0 : ℝ) 1 ⊆ S.geoDomain v₁ := fun r hr ↦
            (S.ordConnected_geoDomain v₁).out (S.zero_mem_geoDomain v₁) h1dom hr
          have hu1_geo : S.IsGeodesicVelocityCurveOn (fun t ↦ S.maxGeo v₀ (b + t)) (Icc (-ε) 0) :=
            by
            have h1 :=
              S.isGeodesicVelocityCurveOn_comp_affine (S.isGeodesicVelocityCurveOn_maxGeo v₀) 1 b
            have hsub : Icc (-ε) 0 ⊆ (fun t ↦ 1 * t + b) ⁻¹' S.geoDomain v₀ := fun t ht ↦ by
              change 1 * t + b ∈ S.geoDomain v₀
              exact hIcc_b ⟨by linarith [ht.1, min_le_left b 1], by linarith [ht.2]⟩
            have h2 := h1.mono hsub
            have hEq : (fun t ↦
              (⟨(S.maxGeo v₀ (1 * t + b)).proj, (1 : ℝ) • (S.maxGeo v₀ (1 * t + b)).snd⟩ :
                TangentBundle I M)) = fun t ↦ S.maxGeo v₀ (b + t) := by
              funext t; rw [one_mul, add_comm, one_smul]
            rwa [hEq] at h2
          have hu2_geo : S.IsGeodesicVelocityCurveOn (S.maxGeo v₁) (Icc 0 ε) :=
            (S.isGeodesicVelocityCurveOn_maxGeo v₁).mono fun t ht ↦
              hIcc_1 ⟨ht.1, ht.2.trans (min_le_right b 1)⟩
          have hnull_eq_fn : ∀ {p₁ p₂ : TangentBundle I M}, p₁ = p₂ →
              S.IsFutureNull p₂.proj p₂.snd → S.IsFutureNull p₁.proj p₁.snd := by
            rintro _ _ rfl h; exact h
          have hv0n_zero : S.IsFutureNull (S.maxGeo v₀ 0).proj (S.maxGeo v₀ 0).snd :=
            hnull_eq_fn (S.maxGeo_zero v₀) hv0n
          have hv1n_zero : S.IsFutureNull (S.maxGeo v₁ 0).proj (S.maxGeo v₁ 0).snd :=
            hnull_eq_fn (S.maxGeo_zero v₁) hv1n
          have hb_null : S.IsFutureNull (S.maxGeo v₀ b).proj (S.maxGeo v₀ b).snd :=
            S.isFutureNull_of_isGeodesicVelocityCurveOn hb_pos
              ((S.isGeodesicVelocityCurveOn_maxGeo v₀).mono hIcc_b) hv0n_zero ⟨hb_pos.le, le_rfl⟩
          have hb_null0 : S.IsFutureNull (S.maxGeo v₀ (b + 0)).proj (S.maxGeo v₀ (b + 0)).snd :=
            hnull_eq_fn (congrArg (S.maxGeo v₀) (add_zero b)) hb_null
          have h0_eq : (S.maxGeo v₀ (b + 0)).proj = (S.maxGeo v₁ 0).proj := by
            rw [add_zero, S.maxGeo_zero]; exact hm
          have hnot' : ¬ ∃ c > (0 : ℝ),
            (S.maxGeo v₁ 0).snd = c • (h0_eq ▸ (S.maxGeo v₀ (b + 0)).snd) := by
            intro ⟨c, hc, heq⟩
            apply hnot
            refine ⟨c, hc, ?_⟩
            have h1 : S.maxGeo v₁ 0 = v₁ := S.maxGeo_zero v₁
            have h2 : S.maxGeo v₀ (b + 0) = S.maxGeo v₀ b := by rw [add_zero]
            have aux : ∀ {p₁ p₂ q₁ q₂ : TangentBundle I M} (hp : p₁ = p₂) (hq : q₁ = q₂)
                (h : p₁.proj = q₁.proj) (h' : p₂.proj = q₂.proj),
                q₁.snd = c • (h ▸ p₁.snd) → q₂.snd = c • (h' ▸ p₂.snd) := by
              rintro p₁ _ q₁ _ rfl rfl h h' heq'; exact heq'
            exact aux h2 h1 h0_eq hm heq
          obtain ⟨W_m⟩ := WhiteheadNbhd.exists_whiteheadNbhd S (S.maxGeo v₁ 0).proj
          obtain ⟨δ₁, δ₂, hδ₁_pos, hδ₁_le, hδ₂_pos, hδ₂_le, hprec_mid⟩ :=
            WhiteheadNbhd.corner_pushUp hε_pos hu1_geo hu2_geo h0_eq hb_null0 hv1n_zero hnot' W_m
          have harg_b : b + (-δ₁) = b - δ₁ := by ring
          rw [harg_b] at hprec_mid
          have hback : S.ChronologicallyPrecedes (S.maxGeo v₀ 0).proj (S.maxGeo v₁ δ₂).proj :=
            pushBack_along_futureNullGeodesic (by linarith [hδ₁_le.trans (min_le_left b 1)])
              ((S.isGeodesicVelocityCurveOn_maxGeo v₀).mono fun t ht ↦
                hIcc_b ⟨ht.1, by linarith [ht.2]⟩)
              hv0n_zero hprec_mid
          have hnull_δ₂ : S.IsFutureNull (S.maxGeo v₁ δ₂).proj (S.maxGeo v₁ δ₂).snd :=
            S.isFutureNull_of_isGeodesicVelocityCurveOn zero_lt_one
              ((S.isGeodesicVelocityCurveOn_maxGeo v₁).mono hIcc_1)
              hv1n_zero ⟨hδ₂_pos.le, hδ₂_le.trans (min_le_right b 1)⟩
          have hfwd : S.ChronologicallyPrecedes (S.maxGeo v₀ 0).proj (S.maxGeo v₁ 1).proj :=
            pushUp_along_futureNullGeodesic (hδ₂_le.trans (min_le_right b 1))
              ((S.isGeodesicVelocityCurveOn_maxGeo v₁).mono fun t ht ↦
                hIcc_1 ⟨hδ₂_pos.le.trans ht.1, ht.2⟩)
              hnull_δ₂ hback
          rw [S.maxGeo_zero, hv0p, h1eq] at hfwd
          exact hγ_achronal (hpt_Icc 0 (Nat.zero_le N)).1 (hpt_mono (Nat.succ_pos _))
            (hpt_Icc (k' + 2) hkN).2 hfwd
        obtain ⟨c, hc_pos, hc_eq⟩ := hprop
        have hv1_eq : v₁ = ⟨(S.maxGeo v₀ b).proj, c • (S.maxGeo v₀ b).snd⟩ := by
          refine TotalSpace.ext hm.symm ?_
          have aux : ∀ {a₁ a₂ : M} (h : a₁ = a₂) (u : TangentSpace I a₁) (w : TangentSpace I a₂),
              w = c • (h ▸ u) → HEq w (c • u) := by
            rintro a₁ _ rfl u _ rfl; exact HEq.rfl
          exact aux hm (S.maxGeo v₀ b).snd v₁.snd hc_eq
        have hsmul := S.maxGeo_smul v₁ c⁻¹ c (by
          have : c⁻¹ * c = 1 := inv_mul_cancel₀ hc_pos.ne'
          rwa [this])
        have hp_eq : (⟨v₁.proj, c⁻¹ • v₁.snd⟩ : TangentBundle I M) = S.maxGeo v₀ b := by
          rw [hv1_eq]
          refine TotalSpace.ext rfl (heq_of_eq ?_)
          rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
        have hc_dom : c ∈ S.geoDomain (S.maxGeo v₀ b) := by
          rw [← hp_eq]; exact hsmul.1
        obtain ⟨hbc_dom, hbc_eq⟩ := S.maxGeo_add hb_dom hc_dom
        have hproj_end : (S.maxGeo v₀ (b + c)).proj = γ (pt (k' + 2)) := by
          rw [hbc_eq, ← hp_eq, hsmul.2]
          change (S.maxGeo v₁ (c⁻¹ * c)).proj = _
          rw [inv_mul_cancel₀ hc_pos.ne', h1eq]
        exact ⟨v₀, b + c, by linarith, hv0p, hv0n, hbc_dom, hproj_end⟩
  obtain ⟨v₀, b, hb_pos, hv0p, hv0n, hb_dom, hbeq⟩ := hglue N (Nat.succ_le_of_lt hN_pos) le_rfl
  have hIcc_b : Icc (0 : ℝ) b ⊆ S.geoDomain v₀ := fun r hr ↦
    (S.ordConnected_geoDomain v₀).out (S.zero_mem_geoDomain v₀) hb_dom hr
  have hgeo_b : S.IsGeodesicVelocityCurveOn (S.maxGeo v₀) (Icc 0 b) :=
    (S.isGeodesicVelocityCurveOn_maxGeo v₀).mono hIcc_b
  have hv0n_zero : S.IsFutureNull (S.maxGeo v₀ 0).proj (S.maxGeo v₀ 0).snd := by
    have aux : ∀ {p₁ p₂ : TangentBundle I M}, p₁ = p₂ →
        S.IsFutureNull p₂.proj p₂.snd → S.IsFutureNull p₁.proj p₁.snd := by
      rintro _ _ rfl h; exact h
    exact aux (S.maxGeo_zero v₀) hv0n
  refine ⟨S.maxGeo v₀, b, hb_pos, hgeo_b, ?_, ?_, hv0n_zero, ?_⟩
  · rw [S.maxGeo_zero, hv0p, hpt0, hγ0]; exact hpK
  · rw [hbeq, hptN, hγL]
  · intro t ht ⟨k₀, hk₀K, hk₀t⟩
    have hnull_t : S.IsFutureNull (S.maxGeo v₀ t).proj (S.maxGeo v₀ t).snd :=
      S.isFutureNull_of_isGeodesicVelocityCurveOn hb_pos hgeo_b hv0n_zero ht
    have hk₀b := pushUp_along_futureNullGeodesic ht.2
      (hgeo_b.mono (Icc_subset_Icc_left ht.1)) hnull_t hk₀t
    rw [hbeq, hptN, hγL] at hk₀b
    exact hx_not_fut ⟨k₀, hk₀K, hk₀b⟩

end Spacetime

end Lorentzian


