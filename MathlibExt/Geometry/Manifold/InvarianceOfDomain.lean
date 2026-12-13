/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: Adam Kiezun, Muse Spark 1.3, @toskua, Avocado, Codex
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import MathlibExt.Topology.FixedPoint.Brouwer
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

@[expose] public section

/-!
# Invariance of domain and dimension

Brouwer's invariance of dimension: homeomorphic nonempty opens of `ℝ^m` and `ℝ^n`
imply `m = n`, via invariance of domain for continuous injective maps of `ℝⁿ`.
It also proves invariance of domain for continuous injective maps between boundaryless
manifolds of the same finite dimension.
-/

noncomputable section

open Topology
open scoped ENNReal

namespace MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted

/-- Brouwer in "zero" form. A continuous map `h` on the closed unit ball
whose displacement `h x - x` stays in the ball has a zero in the ball. -/
private theorem invDom_zero_of_continuousOn_mem_closedBall {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : ContinuousOn h (Metric.closedBall 0 1))
    (hmem : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, ‖h x - x‖ ≤ 1) :
    ∃ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, h x = 0 := by
  have hmaps : Set.MapsTo (fun x => x - h x)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
    intro x hx
    have hxmem := hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_sub_rev]
    exact hmem x hxmem
  let F : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    fun x => ⟨(x : EuclideanSpace ℝ (Fin n)) - h x, hmaps x.2⟩
  have hFcont : Continuous F := by
    have h1 : Continuous (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        h (x : EuclideanSpace ℝ (Fin n))) :=
      hh.comp_continuous continuous_subtype_val (fun x => x.2)
    have h2 : Continuous (fun x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        (x : EuclideanSpace ℝ (Fin n)) - h (x : EuclideanSpace ℝ (Fin n))) :=
      continuous_subtype_val.sub h1
    exact Continuous.subtype_mk h2 _
  obtain ⟨x, hx⟩ :=
    MathlibExt.Topology.FixedPoint.BrouwerWanted.brouwer_fixedPoint_closedBall F hFcont
  refine ⟨x, x.2, ?_⟩
  have hval : (x : EuclideanSpace ℝ (Fin n)) - h x = x := congrArg Subtype.val hx
  exact sub_eq_self.mp hval

/-- Smooth uniform approximation on a compact set. Every continuous
`G : 𝔼 n → 𝔼 n` is uniformly approximable on a compact set by a differentiable map. -/
private theorem invDom_smooth_approx_of_isCompact {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hG : Continuous G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Differentiable ℝ P ∧ ∀ y ∈ K, ‖P y - G y‖ < δ := by
  let A : Subalgebra ℝ C(EuclideanSpace ℝ (Fin n), ℝ) :=
    { carrier := {f | Differentiable ℝ (⇑f : EuclideanSpace ℝ (Fin n) → ℝ)},
      mul_mem' := fun hf hg => hf.mul hg,
      add_mem' := fun hf hg => hf.add hg,
      algebraMap_mem' := fun _ => differentiable_const _ }
  have hAsep : A.SeparatesPoints := by
    intro x y hxy
    have hxy' : (EuclideanSpace.equiv (Fin n) ℝ) x ≠ (EuclideanSpace.equiv (Fin n) ℝ) y :=
      (EuclideanSpace.equiv (Fin n) ℝ).injective.ne hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy'
    refine ⟨_, ⟨⟨fun z => (EuclideanSpace.equiv (Fin n) ℝ) z i,
      (continuous_apply i).comp
        (EuclideanSpace.equiv (Fin n) ℝ).continuous⟩, ?_, rfl⟩, hi⟩
    have hmem : Differentiable ℝ ((fun p : Fin n → ℝ => p i) ∘
        ⇑(EuclideanSpace.equiv (Fin n) ℝ)) :=
      (differentiable_apply i).comp (EuclideanSpace.equiv (Fin n) ℝ).differentiable
    exact hmem
  have hsqrt_nonneg : (0 : ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
  set ε := δ / (Real.sqrt n + 1) with hε
  have hεpos : 0 < ε := div_pos hδ (by positivity)
  have happrox : ∀ i : Fin n, ∃ g ∈ A,
      ∀ y ∈ K, ‖(g : EuclideanSpace ℝ (Fin n) → ℝ) y - G y i‖ < ε := by
    intro i
    obtain ⟨g, hgmem, hg⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
        hAsep ⟨fun y => (EuclideanSpace.equiv (Fin n) ℝ) (G y) i,
          ((continuous_apply i).comp
            (EuclideanSpace.equiv (Fin n) ℝ).continuous).comp hG⟩ hK hεpos
    exact ⟨g, hgmem, fun y hy => hg y hy⟩
  choose g hgmem hgapprox using happrox
  let E := EuclideanSpace.equiv (Fin n) ℝ
  set P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => E.symm (fun i => (g i : EuclideanSpace ℝ (Fin n) → ℝ) y) with hP
  have hPcoord : ∀ y i, (P y) i = (g i : EuclideanSpace ℝ (Fin n) → ℝ) y :=
    fun y i => rfl
  have hPdiff : Differentiable ℝ P := by
    have hinner : Differentiable ℝ (fun y i => (g i : EuclideanSpace ℝ (Fin n) → ℝ) y) :=
      differentiable_pi.mpr (fun i => hgmem i)
    exact E.symm.differentiable.comp hinner
  refine ⟨P, hPdiff, fun y hy => ?_⟩
  have hcoord : ∀ i, ‖(P y - G y) i‖ < ε := fun i => hgapprox i y hy
  have hsq : ‖P y - G y‖ ^ 2 ≤ (Real.sqrt n * ε) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, ‖(P y - G y) i‖ ^ 2 ≤ ∑ _i : Fin n, ε ^ 2 :=
          Finset.sum_le_sum fun i _ =>
            pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (hcoord i)) 2
      _ = (n : ℝ) * ε ^ 2 := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hle : ‖P y - G y‖ ≤ Real.sqrt n * ε :=
    le_of_sq_le_sq hsq (mul_nonneg hsqrt_nonneg (le_of_lt hεpos))
  have hlt : Real.sqrt n * ε < δ := by
    have h1 : (0 : ℝ) < Real.sqrt n + 1 := by positivity
    have h2 : Real.sqrt n / (Real.sqrt n + 1) < 1 := by
      rw [div_lt_one h1]
      linarith
    calc Real.sqrt n * ε = (Real.sqrt n / (Real.sqrt n + 1)) * δ := by rw [hε]; ring
      _ < 1 * δ := mul_lt_mul_of_pos_right h2 hδ
      _ = δ := one_mul δ
  exact lt_of_le_of_lt hle hlt

/-- Avoiding the image of a sphere. A differentiable map cannot cover a whole
ball around the origin with the image of a sphere (which has measure zero). -/
private theorem invDom_avoid_sphere_image {n : ℕ} (hn : 1 ≤ n)
    {P : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hP : Differentiable ℝ P)
    (c : EuclideanSpace ℝ (Fin n)) {ε η : ℝ} (hη : 0 < η) :
    ∃ v, ‖v‖ < η ∧ v ∉ P '' Metric.sphere c ε := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    obtain ⟨i₀⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have h1 : (fun _ : Fin n => (1 : ℝ)) ≠ 0 := Function.ne_iff.mpr ⟨i₀, by simp⟩
    refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (fun _ => 1), 0, ?_⟩
    simpa using (EuclideanSpace.equiv (Fin n) ℝ).symm.injective.ne h1
  by_contra hcon
  have hcon' : ∀ v, ‖v‖ < η → v ∈ P '' Metric.sphere c ε := by
    intro v hv
    by_contra hmem
    exact hcon ⟨v, hv, hmem⟩
  have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η ⊆
      P '' Metric.sphere c ε := by
    intro v hv
    rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hv
    exact hcon' v hv
  have hsphere : MeasureTheory.volume (Metric.sphere c ε) = 0 :=
    MeasureTheory.Measure.addHaar_sphere _ c ε
  have himage : MeasureTheory.volume (P '' Metric.sphere c ε) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _
      hP.differentiableOn hsphere
  have hball : (0 : ℝ≥0∞) <
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) :=
    Metric.measure_ball_pos _ _ hη
  have hle : MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) η) ≤ 0 :=
    himage ▸ MeasureTheory.measure_mono hball_sub
  exact absurd (lt_of_lt_of_le hball hle) (lt_irrefl _)

/-- Core interior point. A map continuous and injective on the closed unit ball
sends `0` to an interior point of the image. -/
private theorem invDom_interior_image_closedBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f (Metric.closedBall 0 1))
    (hfinj : Set.InjOn f (Metric.closedBall 0 1)) :
    f 0 ∈ interior (f '' Metric.closedBall 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0B : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Metric.closedBall 0 1 :=
      mem_closedBall_zero_iff.mpr (by simp)
    have huniv : f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro y
      exact ⟨0, h0B, Subsingleton.elim _ _⟩
    rw [huniv, interior_univ]
    exact Set.mem_univ _
  · have hn1 : 1 ≤ n := hn
    have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
    have hKcompact : IsCompact (f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      (isCompact_closedBall 0 1).image_of_continuousOn hf
    have hKclosed : IsClosed (f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      hKcompact.isClosed
    set F : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 →
        EuclideanSpace ℝ (Fin n) := fun x => f x with hFdef
    have hFcont : Continuous F :=
      hf.comp_continuous continuous_subtype_val (fun x => x.2)
    have hFinj : Function.Injective F := fun x y h => Subtype.ext (hfinj x.2 y.2 h)
    have hEmb := hFcont.isClosedEmbedding hFinj
    let hHome : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ≃ₜ
        ↥(Set.range F) := hEmb.toIsEmbedding.toHomeomorph
    have hRange : Set.range F =
        f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    have hmem_range : ∀ y : ↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
        y.1 ∈ Set.range F := by
      intro y
      rw [hRange]
      exact y.2
    have hinner : Continuous fun y : ↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =>
        (⟨y.1, hmem_range y⟩ : ↥(Set.range F)) :=
      Continuous.subtype_mk continuous_subtype_val (fun y => hmem_range y)
    have hgcont : Continuous ((fun b : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =>
        (↑b : EuclideanSpace ℝ (Fin n))) ∘
        (⇑hHome.symm : ↥(Set.range F) →
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ∘
        fun y : ↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) =>
        (⟨y.1, hmem_range y⟩ : ↥(Set.range F))) :=
      (continuous_subtype_val.comp hHome.symm.continuous).comp hinner
    let g : C(↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
        EuclideanSpace ℝ (Fin n)) :=
      ⟨fun y => hHome.symm ⟨y.1, hmem_range y⟩, hgcont⟩
    have hg_spec : ∀ (x : EuclideanSpace ℝ (Fin n))
        (hx : x ∈ Metric.closedBall 0 1),
        g ⟨f x, x, hx, rfl⟩ = (⟨x, hx⟩ :
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
      intro x hx
      have hA : hHome = hEmb.toIsEmbedding.toHomeomorph := rfl
      have hB : F ⟨x, hx⟩ = f x := rfl
      have h1 := IsEmbedding.toHomeomorph_symm_apply hEmb.toIsEmbedding
        (⟨x, hx⟩ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)
      have h2 : g ⟨f x, x, hx, rfl⟩ = ↑(hHome.symm ⟨f x, hmem_range
        (⟨f x, x, hx, rfl⟩ : ↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))⟩) := rfl
      have h3 : (⟨f x, hmem_range
          (⟨f x, x, hx, rfl⟩ : ↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))⟩ :
          ↥(Set.range F)) =
          (⟨F ⟨x, hx⟩, Set.mem_range_self (⟨x, hx⟩ :
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)⟩ :
            ↥(Set.range F)) :=
        Subtype.ext hB.symm
      rw [h2, hA, h3]
      exact congrArg Subtype.val h1
    obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hKclosed g
    have hGinv : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        G (f x) = x := by
      intro x hx
      have h1 : (G.restrict (f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
          (⟨f x, x, hx, rfl⟩ : ↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) =
          g (⟨f x, x, hx, rfl⟩ : ↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
        ContinuousMap.congr_fun hG _
      have h2 : G (f x) =
          g (⟨f x, x, hx, rfl⟩ : ↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := h1
      calc G (f x) = g (⟨f x, x, hx, rfl⟩ :
            ↥(f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := h2
        _ = x := hg_spec x hx
    have h0B : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 1 :=
      mem_closedBall_zero_iff.mpr (by simp)
    have hGf0 : G (f 0) = 0 := hGinv 0 h0B
    have hGcont : Continuous G := G.continuous
    have hGsmall : ∃ δ > 0, ∀ y, dist y (f 0) < δ → ‖G y‖ ≤ 1 / 4 := by
      have hcont : ContinuousAt G (f 0) := hGcont.continuousAt
      rw [Metric.continuousAt_iff] at hcont
      obtain ⟨δ, hδpos, hδ⟩ := hcont (1 / 4) (by norm_num)
      refine ⟨δ, hδpos, fun y hy => ?_⟩
      have h := hδ hy
      rw [hGf0, dist_eq_norm, sub_zero] at h
      exact le_of_lt h
    obtain ⟨δG, hδGpos, hδG⟩ := hGsmall
    set ε := δG / 4 with hεdef
    have hεpos : 0 < ε := by rw [hεdef]; linarith
    have hGball : ∀ y ∈ Metric.closedBall (f 0) (2 * ε), ‖G y‖ ≤ 1 / 4 := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      apply hδG
      have h2ε : 2 * ε = δG / 2 := by rw [hεdef]; ring
      rw [h2ε] at hy
      linarith
    by_contra hcon
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hcon
    have hball_not : ¬ Metric.ball (f 0) ε ⊆ f '' Metric.closedBall 0 1 := by
      intro hsub
      exact hcon ⟨ε, hεpos, hsub⟩
    obtain ⟨c, hcball, hcK⟩ := Set.not_subset.mp hball_not
    have hc_lt : ‖c - f 0‖ < ε := by
      have h := Metric.mem_ball.mp hcball
      rwa [dist_eq_norm] at h
    set S1 : Set (EuclideanSpace ℝ (Fin n)) :=
      f '' Metric.closedBall 0 1 ∩ {y | ε ≤ ‖y - c‖} with hS1def
    have hS1closed : IsClosed {y : EuclideanSpace ℝ (Fin n) | ε ≤ ‖y - c‖} :=
      isClosed_Ici.preimage
        (continuous_norm.comp (continuous_id.sub continuous_const))
    have hS1compact : IsCompact S1 := hKcompact.inter_right hS1closed
    have hnozero : ∀ y ∈ S1, G y ≠ 0 := by
      intro y hy hzero
      obtain ⟨x, hxB, hxy⟩ := hy.1
      have hGx : G y = x := by
        rw [← hxy]
        exact hGinv x hxB
      have hx0 : x = 0 := hGx.symm.trans hzero
      have hy0 : y = f 0 := by rw [← hxy, hx0]
      have hle : ε ≤ ‖y - c‖ := hy.2
      rw [hy0] at hle
      have hlt : ‖f 0 - c‖ < ε := by rw [norm_sub_rev] at hc_lt ⊢; assumption
      linarith
    obtain ⟨δ, hδpos, hδ14, hδmin⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 / 4 ∧
        ∀ y ∈ S1, 2 * δ ≤ ‖G y‖ := by
      rcases Set.eq_empty_or_nonempty S1 with hempty | hne
      · refine ⟨1 / 4, by norm_num, le_rfl, fun y hy => ?_⟩
        rw [hempty] at hy
        exact absurd hy (Set.notMem_empty y)
      · obtain ⟨a, haS1, hamin⟩ := hS1compact.exists_isMinOn hne
          (hGcont.norm.continuousOn (f := fun y => ‖G y‖))
        have ha0 : ‖G a‖ ≠ 0 := fun h => hnozero a haS1 (norm_eq_zero.mp h)
        have hapos : 0 < ‖G a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
        refine ⟨min (‖G a‖ / 2) (1 / 4), lt_min ?_ (by norm_num),
          min_le_right _ _, ?_⟩
        · linarith
        · intro y hy
          have h1 : ‖G a‖ ≤ ‖G y‖ := hamin hy
          have h2 : 2 * min (‖G a‖ / 2) (1 / 4) ≤ 2 * (‖G a‖ / 2) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
          linarith
    have hS2compact : IsCompact (Metric.sphere c ε) := isCompact_sphere c ε
    obtain ⟨P, hPdiff, hPapprox⟩ := invDom_smooth_approx_of_isCompact
      (hS1compact.union hS2compact) hGcont (show (0 : ℝ) < δ / 2 by linarith)
    obtain ⟨v, hvnorm, hvavoid⟩ := invDom_avoid_sphere_image hn1 hPdiff c (ε := ε)
      (show (0 : ℝ) < δ / 2 by linarith)
    have hQbound : ∀ y ∈ S1 ∪ Metric.sphere c ε, ‖(P y - v) - G y‖ < δ := by
      intro y hy
      have h1 := hPapprox y hy
      calc ‖(P y - v) - G y‖ ≤ ‖P y - G y‖ + ‖v‖ := by
            have h3 : (P y - v) - G y = (P y - G y) - v := by abel
            rw [h3]
            exact norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add h1 hvnorm
        _ = δ := by ring
    have hQne_sphere : ∀ y ∈ Metric.sphere c ε, (P y - v) ≠ 0 := by
      intro y hy hzero
      have hPv : P y = v := sub_eq_zero.mp hzero
      exact hvavoid ⟨y, hy, hPv⟩
    have hQne_S1 : ∀ y ∈ S1, (P y - v) ≠ 0 := by
      intro y hy hzero
      have h1 := hδmin y hy
      have h2 := hQbound y (Set.mem_union_left _ hy)
      rw [hzero, zero_sub, norm_neg] at h2
      linarith
    set Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun y => c + (1 ⊔ (ε / ‖y - c‖)) • (y - c) with hΦdef
    have hΦcont : ContinuousOn Φ (f '' Metric.closedBall 0 1) := by
      have hnorm : ContinuousOn (fun y => ‖y - c‖) (f '' Metric.closedBall 0 1) :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
      have hsub : ContinuousOn (fun y => y - c) (f '' Metric.closedBall 0 1) :=
        (continuous_id.sub continuous_const).continuousOn
      have hne : ∀ y ∈ f '' Metric.closedBall 0 1, ‖y - c‖ ≠ 0 := by
        intro y hy
        rw [norm_ne_zero_iff, sub_ne_zero]
        intro hyc
        subst hyc
        exact absurd hy hcK
      have hdiv : ContinuousOn (fun y => ε / ‖y - c‖) (f '' Metric.closedBall 0 1) :=
        ContinuousOn.div continuous_const.continuousOn hnorm hne
      have hsup : ContinuousOn (fun y => (1 : ℝ) ⊔ (ε / ‖y - c‖))
          (f '' Metric.closedBall 0 1) :=
        ContinuousOn.sup continuous_const.continuousOn hdiv
      have hsmul : ContinuousOn (fun y => ((1 : ℝ) ⊔ (ε / ‖y - c‖)) • (y - c))
          (f '' Metric.closedBall 0 1) :=
        ContinuousOn.smul hsup hsub
      exact ContinuousOn.add continuous_const.continuousOn hsmul
    have hpush_eq : ∀ y ∈ f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ε ≤ ‖y - c‖ → Φ y = y := by
      intro y hy hle
      have hpos : 0 < ‖y - c‖ := lt_of_lt_of_le hεpos hle
      have hmax : (1 : ℝ) ⊔ (ε / ‖y - c‖) = 1 :=
        sup_eq_left.mpr ((div_le_one hpos).mpr hle)
      have h1 : Φ y = c + (1 : ℝ) • (y - c) := by
        simp only [hΦdef]
        rw [hmax]
      rw [h1, one_smul, add_sub_cancel]
    have hpush_sphere : ∀ y ∈ f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖y - c‖ < ε → Φ y ∈ Metric.sphere c ε := by
      intro y hy hlt
      have hyne : y ≠ c := by
        intro hyc
        subst hyc
        exact absurd hy hcK
      have hpos : 0 < ‖y - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyne)
      have hmax : (1 : ℝ) ⊔ (ε / ‖y - c‖) = ε / ‖y - c‖ :=
        sup_eq_right.mpr (le_of_lt ((one_lt_div hpos).mpr hlt))
      have hΦeq : Φ y = c + (ε / ‖y - c‖) • (y - c) := by
        simp only [hΦdef]
        rw [hmax]
      rw [Metric.mem_sphere, dist_eq_norm, hΦeq]
      have hsub : c + (ε / ‖y - c‖) • (y - c) - c = (ε / ‖y - c‖) • (y - c) := by
        abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt (div_pos hεpos hpos)),
        div_mul_cancel₀ _ (ne_of_gt hpos)]
    have hΦmem : ∀ y ∈ f '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        Φ y ∈ S1 ∪ Metric.sphere c ε := by
      intro y hy
      rcases lt_or_ge ‖y - c‖ ε with hlt | hle
      · right
        exact hpush_sphere y hy hlt
      · left
        rw [hpush_eq y hy hle]
        exact ⟨hy, hle⟩
    have hQΦcont : ContinuousOn (fun y => P (Φ y) - v)
        (f '' Metric.closedBall 0 1) :=
      (hPdiff.continuous.sub continuous_const).comp_continuousOn hΦcont
    have hhcont : ContinuousOn (fun x => P (Φ (f x)) - v)
        (Metric.closedBall 0 1) :=
      hQΦcont.comp hf (fun x hx => ⟨x, hx, rfl⟩)
    have hbound : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        ‖(P (Φ (f x)) - v) - x‖ ≤ 1 := by
      intro x hx
      have hfxK : f x ∈ f '' Metric.closedBall 0 1 := ⟨x, hx, rfl⟩
      rcases lt_or_ge ‖f x - c‖ ε with hlt | hge
      · have hS2mem := hpush_sphere (f x) hfxK hlt
        have hΦball : Φ (f x) ∈ Metric.closedBall (f 0) (2 * ε) := by
          rw [Metric.mem_closedBall]
          have h1 : dist (Φ (f x)) (f 0) ≤ dist (Φ (f x)) c + dist c (f 0) :=
            dist_triangle _ _ _
          have h2 : dist (Φ (f x)) c = ε := Metric.mem_sphere.mp hS2mem
          have h3 : dist c (f 0) < ε := by
            rw [dist_eq_norm]
            exact hc_lt
          linarith
        have hfxball : f x ∈ Metric.closedBall (f 0) (2 * ε) := by
          rw [Metric.mem_closedBall]
          have h1 : dist (f x) (f 0) ≤ dist (f x) c + dist c (f 0) :=
            dist_triangle _ _ _
          have h2 : dist (f x) c < ε := by
            rw [dist_eq_norm]
            exact hlt
          have h3 : dist c (f 0) < ε := by
            rw [dist_eq_norm]
            exact hc_lt
          linarith
        have hxnorm : ‖x‖ ≤ 1 / 4 := by
          have h1 : G (f x) = x := hGinv x hx
          calc ‖x‖ = ‖G (f x)‖ := (congrArg Norm.norm h1).symm
            _ ≤ 1 / 4 := hGball (f x) hfxball
        have hGΦ : ‖G (Φ (f x))‖ ≤ 1 / 4 := hGball _ hΦball
        have hQb := hQbound (Φ (f x)) (Set.mem_union_right _ hS2mem)
        have hQnorm : ‖P (Φ (f x)) - v‖ < δ + 1 / 4 := by
          have h1 : ‖P (Φ (f x)) - v‖ ≤
              ‖(P (Φ (f x)) - v) - G (Φ (f x))‖ + ‖G (Φ (f x))‖ := by
            have hle := norm_add_le ((P (Φ (f x)) - v) - G (Φ (f x))) (G (Φ (f x)))
            rwa [sub_add_cancel] at hle
          exact lt_of_le_of_lt h1 (add_lt_add_of_lt_of_le hQb hGΦ)
        have hlt1 : ‖(P (Φ (f x)) - v) - x‖ < 1 := by
          calc ‖(P (Φ (f x)) - v) - x‖ ≤ ‖P (Φ (f x)) - v‖ + ‖x‖ := norm_sub_le _ _
            _ < (δ + 1 / 4) + 1 / 4 := add_lt_add_of_lt_of_le hQnorm hxnorm
            _ < 1 := by linarith [hδ14]
        exact le_of_lt hlt1
      · have hΦeq : Φ (f x) = f x := hpush_eq _ hfxK hge
        have hS1mem : Φ (f x) ∈ S1 := by
          rw [hΦeq]
          exact ⟨hfxK, hge⟩
        have hGfx : G (f x) = x := hGinv x hx
        have hQb := hQbound (Φ (f x)) (Set.mem_union_left _ hS1mem)
        rw [hΦeq, hGfx] at hQb
        rw [hΦeq]
        exact le_of_lt (lt_of_lt_of_le hQb (by linarith [hδ14]))
    have hN1 := invDom_zero_of_continuousOn_mem_closedBall
      (h := fun x => P (Φ (f x)) - v) hhcont hbound
    obtain ⟨x, hxB, hx0⟩ := hN1
    have hΦx := hΦmem (f x) ⟨x, hxB, rfl⟩
    rcases hΦx with hS1 | hS2
    · exact hQne_S1 _ hS1 hx0
    · exact hQne_sphere _ hS2 hx0

/-- Invariance of domain, open-map form in `𝔼 n`. A map continuous and injective
on an open set has open image. -/
private theorem invDom_open_image_of_injOn {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContinuousOn f U) (hfinj : Set.InjOn f U) :
    IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hxU, rfl⟩
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hU x hxU
  have hrr : (0 : ℝ) < r / 2 := by linarith
  set g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => f (x + (r / 2) • y) with hgdef
  have hg0 : g 0 = f x := by simp [hgdef]
  have hUmem : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      x + (r / 2) • y ∈ U := by
    intro y hy
    apply hrball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hy1 : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    calc ‖(r / 2) • y‖ = (r / 2) * ‖y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hrr)]
      _ ≤ (r / 2) * 1 := mul_le_mul_of_nonneg_left hy1 (le_of_lt hrr)
      _ < r := by linarith
  have hinner : Continuous fun y : EuclideanSpace ℝ (Fin n) => x + (r / 2) • y := by
    fun_prop
  have hgcont : ContinuousOn g (Metric.closedBall 0 1) :=
    hf.comp hinner.continuousOn (fun y hy => hUmem y hy)
  have hginj : Set.InjOn g (Metric.closedBall 0 1) := by
    intro a haA b hbB hab
    have h1 : f (x + (r / 2) • a) = f (x + (r / 2) • b) := hab
    have h2 : x + (r / 2) • a = x + (r / 2) • b :=
      hfinj (hUmem a haA) (hUmem b hbB) h1
    have h3 : (r / 2) • a = (r / 2) • b := add_left_cancel h2
    have hr2 : (r / 2 : ℝ) ≠ 0 := ne_of_gt hrr
    exact smul_right_injective _ hr2 h3
  have hmem : f x ∈ interior (g '' Metric.closedBall 0 1) := by
    have h := invDom_interior_image_closedBall hgcont hginj
    rwa [hg0] at h
  have hsub : g '' Metric.closedBall 0 1 ⊆ f '' U := by
    rintro z ⟨y, hyB, rfl⟩
    exact ⟨x + (r / 2) • y, hUmem y hyB, rfl⟩
  have hmemU : f x ∈ interior (f '' U) := interior_mono hsub hmem
  exact mem_interior_iff_mem_nhds.mp hmemU

/-- Helper: the `m < n` case is impossible. The zero-padding embedding of `𝔼 m`
into `𝔼 n`, pushed through the homeomorphism, has open image contained in a
hyperplane-like range with empty interior. -/
private theorem invDom_dimension_lt {m n : ℕ} (hmn : m < n)
    {s : Set (EuclideanSpace ℝ (Fin m))} {t : Set (EuclideanSpace ℝ (Fin n))}
    (ht_open : IsOpen t) (ht_nonempty : t.Nonempty)
    (h_homeo : Nonempty (s ≃ₜ t)) : False := by
  classical
  obtain ⟨φ⟩ := h_homeo
  set ψ : EuclideanSpace ℝ (Fin m) → Fin n → ℝ :=
    fun x j => if h : j.val < m then
      (EuclideanSpace.equiv (Fin m) ℝ) x ⟨j.val, h⟩ else 0 with hψdef
  have hψcont : Continuous ψ := by
    rw [continuous_pi_iff]
    intro j
    by_cases h : j.val < m
    · have heq : (fun x : EuclideanSpace ℝ (Fin m) => ψ x j) =
          (fun x => (EuclideanSpace.equiv (Fin m) ℝ) x ⟨j.val, h⟩) := by
        funext x
        simp only [hψdef]
        rw [dite_eq_left h]
      rw [heq]
      exact (continuous_apply _).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
    · have heq : (fun x : EuclideanSpace ℝ (Fin m) => ψ x j) = fun _ => (0 : ℝ) := by
        funext x
        simp only [hψdef]
        rw [dite_eq_right h]
      rw [heq]
      exact continuous_const
  set ι : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun x => (EuclideanSpace.equiv (Fin n) ℝ).symm (ψ x) with hιdef
  have hιcont : Continuous ι :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp hψcont
  have hψcast : ∀ (x : EuclideanSpace ℝ (Fin m)) (i : Fin m),
      ψ x (Fin.castLE hmn.le i) = (EuclideanSpace.equiv (Fin m) ℝ) x i := by
    intro x i
    have hcond : (Fin.castLE hmn.le i).val < m := i.isLt
    simp only [hψdef]
    rw [dite_eq_left hcond]
    congr 1
  have hιinj : Function.Injective ι := by
    intro x1 x2 h
    have hψ : ψ x1 = ψ x2 :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.injective h
    have hE : (EuclideanSpace.equiv (Fin m) ℝ) x1 =
        (EuclideanSpace.equiv (Fin m) ℝ) x2 := by
      funext i
      have h := congrFun hψ (Fin.castLE hmn.le i)
      rwa [hψcast, hψcast] at h
    exact (EuclideanSpace.equiv (Fin m) ℝ).injective hE
  set F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => if h : y ∈ t then ι ((φ.symm ⟨y, h⟩).1) else 0 with hFdef
  have heq : ∀ y : ↥t, F ↑y = ι ((φ.symm y).1) := by
    intro y
    simp only [hFdef]
    rw [dite_eq_left y.2]
  have hval : Continuous fun y : ↥t => ι ((φ.symm y).1) :=
    hιcont.comp (continuous_subtype_val.comp φ.symm.continuous)
  have hrest : Continuous (t.domRestrict F) := by
    have h1 : t.domRestrict F = fun y : ↥t => ι ((φ.symm y).1) := funext fun y => heq y
    rw [h1]
    exact hval
  have hFcont : ContinuousOn F t :=
    continuousOn_iff_continuous_domRestrict.mpr hrest
  have hFinj : Set.InjOn F t := by
    intro a haA b hbB hab
    have ea : F a = ι ((φ.symm ⟨a, haA⟩).1) := by
      simp only [hFdef]
      rw [dite_eq_left haA]
    have eb : F b = ι ((φ.symm ⟨b, hbB⟩).1) := by
      simp only [hFdef]
      rw [dite_eq_left hbB]
    have hι : ι ((φ.symm ⟨a, haA⟩).1) = ι ((φ.symm ⟨b, hbB⟩).1) := by
      rw [← ea, ← eb]
      exact hab
    have hco : (φ.symm ⟨a, haA⟩).1 = (φ.symm ⟨b, hbB⟩).1 := hιinj hι
    have hsymm : φ.symm ⟨a, haA⟩ = φ.symm ⟨b, hbB⟩ := Subtype.ext hco
    have hab2 : (⟨a, haA⟩ : ↥t) = ⟨b, hbB⟩ := φ.symm.injective hsymm
    exact congrArg Subtype.val hab2
  have hopen : IsOpen (F '' t) := invDom_open_image_of_injOn ht_open hFcont hFinj
  have hrange : F '' t ⊆ Set.range ι := by
    rintro z ⟨y, hyt, rfl⟩
    have ea : F y = ι ((φ.symm ⟨y, hyt⟩).1) := by
      simp only [hFdef]
      rw [dite_eq_left hyt]
    exact ⟨_, ea.symm⟩
  have hιcoord : ∀ x : EuclideanSpace ℝ (Fin m),
      (EuclideanSpace.equiv (Fin n) ℝ) (ι x) ⟨m, hmn⟩ = 0 := by
    intro x
    have e2 : (EuclideanSpace.equiv (Fin n) ℝ) (ι x) ⟨m, hmn⟩ =
        (ι x).ofLp ⟨m, hmn⟩ :=
      PiLp.continuousLinearEquiv_apply 2 ℝ _ _ _
    rw [e2]
    have hneg : ¬ ((⟨m, hmn⟩ : Fin n).val < m) := lt_irrefl m
    calc (ι x).ofLp ⟨m, hmn⟩ = (WithLp.toLp 2 (ψ x)).ofLp ⟨m, hmn⟩ := by
            have s1 : (EuclideanSpace.equiv (Fin n) ℝ).symm (ψ x) =
                WithLp.toLp 2 (ψ x) :=
              PiLp.continuousLinearEquiv_symm_apply 2 ℝ _ _
            have c := congrArg (fun z => z.ofLp (⟨m, hmn⟩ : Fin n)) s1
            have c2 : (ι x).ofLp ⟨m, hmn⟩ =
                (WithLp.toLp 2 (ψ x)).ofLp ⟨m, hmn⟩ := c
            exact c2
      _ = ψ x ⟨m, hmn⟩ := PiLp.toLp_apply 2 (fun _ => ℝ) (ψ x) _
      _ = 0 := by
          simp only [hψdef]
          rw [dite_eq_right hneg]
  set d : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single (⟨m, hmn⟩ : Fin n) (1 : ℝ) with hddef
  have hd1 : ‖d‖ = 1 := by simp [hddef]
  have hcoord_single : d.ofLp ⟨m, hmn⟩ = 1 := by
    have e1 : d.ofLp = Pi.single (⟨m, hmn⟩ : Fin n) (1 : ℝ) := PiLp.ofLp_single _ _ _
    rw [e1]
    exact Pi.single_eq_same _ _
  have hdcoord : (EuclideanSpace.equiv (Fin n) ℝ) d ⟨m, hmn⟩ = 1 := by
    have e1 : (EuclideanSpace.equiv (Fin n) ℝ) d ⟨m, hmn⟩ = d.ofLp ⟨m, hmn⟩ :=
      PiLp.continuousLinearEquiv_apply 2 ℝ _ _ _
    rw [e1]
    exact hcoord_single
  obtain ⟨p₀, hp₀⟩ := ht_nonempty.image F
  obtain ⟨x₀, hx₀⟩ := hrange hp₀
  have hp₀coord : (EuclideanSpace.equiv (Fin n) ℝ) p₀ ⟨m, hmn⟩ = 0 := by
    rw [← hx₀]
    exact hιcoord x₀
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hopen p₀ hp₀
  set q : EuclideanSpace ℝ (Fin n) := p₀ + (r / 2) • d with hqdef
  have hrr : (0 : ℝ) < r / 2 := by linarith
  have hqball : q ∈ Metric.ball p₀ r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p₀ = (r / 2) • d := by
      simp only [hqdef]
      abel
    rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hrr), hd1, mul_one]
    linarith
  have hqmem : q ∈ F '' t := hrball hqball
  have hqrange : q ∈ Set.range ι := hrange hqmem
  obtain ⟨x₁, hx₁⟩ := hqrange
  have hqc : (EuclideanSpace.equiv (Fin n) ℝ) q ⟨m, hmn⟩ = 0 := by
    rw [← hx₁]
    exact hιcoord x₁
  have hqcalc : (EuclideanSpace.equiv (Fin n) ℝ) q ⟨m, hmn⟩ = r / 2 := by
    have e1 : (EuclideanSpace.equiv (Fin n) ℝ) (p₀ + (r / 2) • d) =
        (EuclideanSpace.equiv (Fin n) ℝ) p₀ +
          (r / 2) • (EuclideanSpace.equiv (Fin n) ℝ) d := by
      simp only [map_add, map_smul]
    have h2 : (EuclideanSpace.equiv (Fin n) ℝ) q ⟨m, hmn⟩ =
        (EuclideanSpace.equiv (Fin n) ℝ) p₀ ⟨m, hmn⟩ +
          (r / 2) • ((EuclideanSpace.equiv (Fin n) ℝ) d ⟨m, hmn⟩) := by
      simp only [hqdef]
      rw [e1]
      rfl
    rw [h2, hp₀coord, hdcoord]
    simp
  rw [hqcalc] at hqc
  exact (ne_of_gt hrr) hqc

section Dimension

/--
If nonempty open `s ⊂ ℝ^m` and `t ⊂ ℝ^n` are homeomorphic as subtypes, then `m = n`.
Only `s` needs an explicit nonemptiness hypothesis: the homeomorphism carries a point of `s`
to a point of `t`.

Sources: L. E. J. Brouwer, Beweis der Invarianz der Dimensionenzahl, Math. Ann. 70 (1911),
161–165, DOI 10.1007/BF01461154; Munkres, Topology; Hatcher, Algebraic Topology, Theorem 2.26.
-/
public theorem invarianceOfDimension
    {m n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin m))} {t : Set (EuclideanSpace ℝ (Fin n))}
    (hs_open : IsOpen s) (ht_open : IsOpen t)
    (hs_nonempty : s.Nonempty)
    (h_homeo : Nonempty (s ≃ₜ t)) :
    m = n := by
  obtain ⟨φ⟩ := h_homeo
  have ht_nonempty : t.Nonempty := by
    obtain ⟨x, hx⟩ := hs_nonempty
    exact ⟨(φ ⟨x, hx⟩).val, (φ ⟨x, hx⟩).property⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact invDom_dimension_lt hlt ht_open ht_nonempty ⟨φ⟩
  · exact invDom_dimension_lt hgt hs_open hs_nonempty ⟨φ.symm⟩

end Dimension

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {M : Type*} [TopologicalSpace M]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [TopologicalSpace G]
variable {N : Type*} [TopologicalSpace N]

/-- Chart images of open sets are open, for any boundaryless model. -/
private theorem invDomMfd_isOpen_chart_image
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    (x : M') {W : Set M'} (hW : IsOpen W)
    (hWsub : W ⊆ (extChartAt I' x).source) :
    IsOpen ((extChartAt I' x) '' W) := by
  rw [(extChartAt I' x).image_eq_target_inter_inv_preimage hWsub]
  exact (continuousOn_extChartAt_symm (I := I') x).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I') x) hW

/-- Open sets inside a chart source are detected by the chart. -/
private theorem invDomMfd_isOpen_of_chart_image
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {G' : Type*} [TopologicalSpace G']
    {J' : ModelWithCorners ℝ F' G'}
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
    (y : N') {A : Set N'} (hAsub : A ⊆ (extChartAt J' y).source)
    (hopen : IsOpen ((extChartAt J' y) '' A)) : IsOpen A := by
  have hinj : Set.InjOn (extChartAt J' y) (extChartAt J' y).source :=
    (extChartAt J' y).injOn
  have heq :
      A = (extChartAt J' y).source ∩ (extChartAt J' y) ⁻¹' ((extChartAt J' y) '' A) := by
    have h := hinj.preimage_image_inter hAsub
    rw [Set.inter_comm]
    exact h.symm
  rw [heq]
  exact isOpen_extChartAt_preimage' (I := J') y hopen

/-- Local openness at a point, by transfer to Euclidean space. -/
private theorem invDomMfd_local_open
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [ChartedSpace H M]
    (J : ModelWithCorners ℝ F G) [ChartedSpace G N]
    {n : ℕ} (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (f : M → N) (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U) :
    ∃ V : Set N, IsOpen V ∧ f x ∈ V ∧ V ⊆ f '' U := by
  set φ := extChartAt I x with hφ
  set ψ := extChartAt J (f x) with hψ
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (hE.trans finrank_euclideanSpace_fin.symm)
  let e' : F ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (hF.trans finrank_euclideanSpace_fin.symm)
  set W := U ∩ φ.source ∩ f ⁻¹' ψ.source with hW
  have hWsubφ : W ⊆ φ.source := fun z hz => hz.1.2
  have hWopen : IsOpen W :=
    (hU.inter (isOpen_extChartAt_source (I := I) x)).inter
      (IsOpen.preimage hf_cont (isOpen_extChartAt_source (I := J) (f x)))
  have hxW : x ∈ W :=
    ⟨⟨hx, mem_extChartAt_source (I := I) x⟩, mem_extChartAt_source (I := J) (f x)⟩
  have hφWsub : φ '' W ⊆ φ.target := by
    rintro _ ⟨z, hzW, rfl⟩
    exact φ.map_source (hWsubφ hzW)
  set S := ⇑e '' (φ '' W) with hS
  have hSopen : IsOpen S :=
    e.isOpenMap _ (invDomMfd_isOpen_chart_image x hWopen hWsubφ)
  set g := ⇑e' ∘ ⇑ψ ∘ f ∘ ⇑φ.symm ∘ ⇑e.symm with hg
  have hSimg : ⇑e.symm '' S = φ '' W := by
    rw [hS]
    exact e.symm_image_image _
  have hφimg : ⇑φ.symm '' (φ '' W) = W :=
    φ.symm_image_image_of_subset_source hWsubφ
  have m1 : Set.MapsTo ⇑e.symm S (φ '' W) := by
    rw [← hSimg]
    exact Set.mapsTo_image _ _
  have c1 : ContinuousOn ⇑e.symm S := e.symm.continuous.continuousOn
  have c2 : ContinuousOn ⇑φ.symm (φ '' W) :=
    (continuousOn_extChartAt_symm (I := I) x).mono hφWsub
  have c12 : ContinuousOn (⇑φ.symm ∘ ⇑e.symm) S := c2.comp c1 m1
  have m12 : Set.MapsTo (⇑φ.symm ∘ ⇑e.symm) S W := by
    intro z hz
    have hze : ⇑e.symm z ∈ φ '' W := m1 hz
    obtain ⟨v, hvW, hveq⟩ := hze
    rw [Function.comp_apply, ← hveq, φ.left_inv (hWsubφ hvW)]
    exact hvW
  have c123 : ContinuousOn (f ∘ ⇑φ.symm ∘ ⇑e.symm) S :=
    hf_cont.continuousOn.comp c12 m12
  have m123 : Set.MapsTo (f ∘ ⇑φ.symm ∘ ⇑e.symm) S ψ.source := by
    intro z hz
    have hmem : (⇑φ.symm ∘ ⇑e.symm) z ∈ W := m12 hz
    rw [Function.comp_apply]
    exact hmem.2
  have c1234 : ContinuousOn (⇑ψ ∘ f ∘ ⇑φ.symm ∘ ⇑e.symm) S :=
    (continuousOn_extChartAt (I := J) (f x)).comp c123 m123
  have hgcont : ContinuousOn g S := by
    rw [hg]
    exact e'.continuous.continuousOn.comp c1234 (Set.mapsTo_univ _ _)
  have i1 : Set.InjOn ⇑e.symm S := e.symm.injective.injOn
  have hsymsub : φ '' W ⊆ φ.symm.source := by
    rw [PartialEquiv.symm_source]
    exact hφWsub
  have i2 : Set.InjOn ⇑φ.symm (φ '' W) := Set.InjOn.mono hsymsub φ.symm.injOn
  have i12 : Set.InjOn (⇑φ.symm ∘ ⇑e.symm) S := i2.comp i1 m1
  have i123 : Set.InjOn (f ∘ ⇑φ.symm ∘ ⇑e.symm) S := hf_inj.injOn.comp i12 m12
  have i1234 : Set.InjOn (⇑ψ ∘ f ∘ ⇑φ.symm ∘ ⇑e.symm) S :=
    ψ.injOn.comp i123 m123
  have hginj : Set.InjOn g S := by
    rw [hg]
    exact e'.injective.injOn.comp i1234 (Set.mapsTo_univ _ _)
  have hgSopen : IsOpen (g '' S) := invDom_open_image_of_injOn hSopen hgcont hginj
  have himg : g '' S = ⇑e' '' (ψ '' (f '' W)) := by
    rw [hg, hS]
    simp only [Set.image_comp]
    rw [e.symm_image_image, hφimg]
  have hψopen : IsOpen (ψ '' (f '' W)) := by
    have hbase : ψ '' (f '' W) = ⇑e'.symm '' (g '' S) := by
      rw [himg]
      exact (e'.symm_image_image _).symm
    rw [hbase]
    exact e'.symm.isOpenMap _ hgSopen
  have hfWsub : f '' W ⊆ ψ.source := by
    rintro _ ⟨z, hzW, rfl⟩
    exact hzW.2
  have hfWopen : IsOpen (f '' W) :=
    invDomMfd_isOpen_of_chart_image (f x) hfWsub hψopen
  exact ⟨f '' W, hfWopen, ⟨x, hxW, rfl⟩,
    Set.image_mono (fun z hz => hz.1.1)⟩

/--
A continuous injective map from a charted space modelled on a boundaryless finite-dimensional
model into a charted space modelled on a finite-dimensional model of the same dimension, possibly
with boundary, is an open map. Source: L. E. J. Brouwer, Beweis der Invarianz des n-dimensionalen
Gebiets, Math. Ann. 71 (1911), 305–313; J. Lee, *Introduction to Smooth Manifolds*, 2nd ed.
-/
public theorem invarianceOfDomain_chartedSpace
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [ChartedSpace H M]
    (J : ModelWithCorners ℝ F G) [ChartedSpace G N]
    {n : ℕ}
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (f : M → N) (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  intro y hy
  obtain ⟨x, hxU, rfl⟩ := hy
  obtain ⟨V, hVopen, hfxV, hVU⟩ :=
    invDomMfd_local_open I J hE hF f hf_cont hf_inj hU hxU
  exact Filter.mem_of_superset (hVopen.mem_nhds hfxV) hVU

/--
A continuous injective map between Hausdorff second-countable boundaryless
smooth `n`-manifolds of the same finite dimension (`finrank ℝ E = finrank ℝ F = n`) is an open map.
Source: L. E. J. Brouwer,
Beweis der Invarianz des n-dimensionalen Gebiets, Math. Ann. 71 (1911), 305–313, DOI
10.1007/BF01456846; invariance for manifolds, Hirsch, Differential Topology; J. Lee, Introduction
to Smooth Manifolds, 2nd ed.; Lean states finite-dimensional boundaryless same-dimension
specialization.


Proof: This specializes `invarianceOfDomain_chartedSpace`.
-/
@[nolint unusedArguments]
theorem invarianceOfDomain_manifold
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
    [T2Space M] [SecondCountableTopology M]
    (J : ModelWithCorners ℝ F G) [J.Boundaryless] [ChartedSpace G N] [IsManifold J (⊤ : ℕ∞) N]
    [T2Space N] [SecondCountableTopology N]
    {n : ℕ}
    (hE : Module.finrank ℝ E = n) (hF : Module.finrank ℝ F = n)
    (f : M → N) (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpenMap f := invarianceOfDomain_chartedSpace I J hE hF f hf_cont hf_inj

end Manifold

end MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted
