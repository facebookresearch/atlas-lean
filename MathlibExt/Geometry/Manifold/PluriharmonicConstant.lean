/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.PlanarHarmonicMaximumPrinciple
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Pluriharmonic functions on a compact connected complex manifold are constant

Let `M` be a compact connected topological space charted on a complex normed space `E` (for
instance a compact connected complex manifold, with the charts of a holomorphic atlas), and let
`f : M → ℝ` be of class `C²` in the preferred charts. In a chart, the Levi form of `f` at `y` in
the direction `v` is `D²f(y)(v, v) + D²f(y)(i v, i v)`. In finite-dimensional complex coordinates
`z_1, …, z_n` it is `4 ∑_{j,k} ∂²f/∂z_j∂z̄_k (y) v_j v̄_k`, so it vanishes for every `v` exactly
when the Hermitian form `(∂²f/∂z_j∂z̄_k (y))` does, that is, when `∂∂̄f = 0` (equivalently
`dd^c f = 0`) at `y`. If it vanishes at every point of every preferred chart, then `f` is constant.

Proof: `f` attains its maximum `m` on the compact space `M`, and the set where `f = m` is closed
and, by the strong maximum principle for planar harmonic functions applied on complex lines
through a point of a chart, open; it is everything, as `M` is connected. The restriction of `f`
to a complex line `t ↦ y + t v` of a chart has Laplacian the Levi form in the direction `v`, so
it is harmonic.

## Main results

* `InnerProductSpace.harmonicOnNhd_comp_line_of_pluriharmonic`: a `C²` function with vanishing
  Levi form on an open subset `U` of a complex normed space is harmonic on every complex line,
  `{t | y + t v ∈ U}`.
* `ChartedSpace.exists_eq_const_of_pluriharmonic`: a function with vanishing Levi form in the
  charts of a compact connected space charted on a complex normed space is constant.

For charts to `ℂ` itself (compact Riemann surfaces),
`ChartedSpace.exists_eq_const_of_harmonicAt` gives the same conclusion from harmonicity at the
centre of each preferred chart.

## References

* L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <http://www.numdam.org/item/AST_1985__129__1_0/>: Chapitre II, proof of Proposition 2.1,
  p. 49, where it is used as "`f` est harmonique, donc `f = 1`" for the ratio `f` of two
  hermitian norms on a line bundle over a complex abelian variety, with `f(e_A) = 1`.
-/

public section

open InnerProductSpace Set Filter Topology Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The restriction of a function with vanishing Levi form to a complex line is harmonic.** Let
`U` be an open subset of a complex normed space `E` and `F : E → ℝ` of class `C²` on `U` with
`D²F(y)(v, v) + D²F(y)(i v, i v) = 0` for all `y ∈ U` and `v ∈ E` (that is, `∂∂̄F = 0` on `U`).
Then for all `y, v ∈ E` the function `t ↦ F (y + t v)` is harmonic on the open set
`{t ∈ ℂ | y + t v ∈ U}`: its Laplacian at `t` is the Levi form of `F` at `y + t v` in the
direction `v`. -/
theorem InnerProductSpace.harmonicOnNhd_comp_line_of_pluriharmonic {F : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U)
    (hlevi : ∀ y ∈ U, ∀ v : E,
      iteratedFDeriv ℝ 2 F y ![v, v] + iteratedFDeriv ℝ 2 F y ![Complex.I • v, Complex.I • v] = 0)
    (y v : E) : HarmonicOnNhd (fun t : ℂ => F (y + t • v)) {t : ℂ | y + t • v ∈ U} := by
  set L : ℂ →L[ℝ] E := (1 : ℂ →L[ℝ] ℂ).smulRight v with hL
  have hLapp : ∀ t : ℂ, L t = t • v := fun t => by simp [hL]
  set G : E → ℝ := fun z => F (y + z) with hG
  set V : Set E := {z | y + z ∈ U} with hV
  have hVo : IsOpen V := hU.preimage (continuous_const.add continuous_id)
  have hGV : ContDiffOn ℝ 2 G V :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn fun z hz => hz
  have hD : {t : ℂ | y + t • v ∈ U} = L ⁻¹' V := by
    ext t
    simp [hV, hLapp]
  have hDo : IsOpen (L ⁻¹' V) := hVo.preimage L.continuous
  have hg : (fun t : ℂ => F (y + t • v)) = G ∘ L := by
    ext t
    simp [hG, hLapp]
  rw [hD, hg]
  -- the second derivative of `G ∘ L` on the open set `L ⁻¹' V`
  have hsecond : ∀ s ∈ L ⁻¹' V, ∀ a : ℂ,
      iteratedFDeriv ℝ 2 (G ∘ L) s ![a, a] = iteratedFDeriv ℝ 2 F (y + s • v) ![a • v, a • v] := by
    intro s hs a
    rw [← iteratedFDerivWithin_of_isOpen 2 hDo hs,
      L.iteratedFDerivWithin_comp_right hGV hVo.uniqueDiffOn hDo.uniqueDiffOn hs le_rfl,
      iteratedFDerivWithin_of_isOpen 2 hVo hs,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, hG,
      iteratedFDeriv_comp_add_left, hLapp]
    congr 1
    ext i
    fin_cases i <;> simp [hLapp]
  intro t ht
  refine ⟨(hGV.contDiffAt (hVo.mem_nhds ht)).comp t L.contDiff.contDiffAt, ?_⟩
  filter_upwards [hDo.mem_nhds ht] with s hs
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [Pi.zero_apply, hsecond s hs, hsecond s hs, one_smul]
  exact hlevi _ hs v

namespace ChartedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- A real-valued function of class `C²` in the preferred charts of a space charted on a complex
normed space is continuous. -/
private theorem continuous_of_contDiffOn_chart {f : M → ℝ}
    (hf : ∀ x : M, ContDiffOn ℝ 2 (f ∘ (chartAt E x).symm) (chartAt E x).target) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hsrc : (chartAt E x).source ∈ 𝓝 x :=
    (chartAt E x).open_source.mem_nhds (mem_chart_source E x)
  have h1 : ContinuousOn ((f ∘ (chartAt E x).symm) ∘ chartAt E x) (chartAt E x).source :=
    (hf x).continuousOn.comp (chartAt E x).continuousOn fun z hz => (chartAt E x).map_source hz
  refine (h1.continuousAt hsrc).congr ?_
  filter_upwards [hsrc] with z hz
  simp [(chartAt E x).left_inv hz]

/-- **Pluriharmonic functions on a compact connected complex manifold are constant.** Let `M` be
a compact connected topological space charted on a complex normed space `E`, and let `f : M → ℝ`
be such that, in every preferred chart `φ = chartAt E x`, the function `F = f ∘ φ⁻¹` is of class
`C²` on the target of `φ` and its Hessian sum vanishes there:
`D²F(y)(v, v) + D²F(y)(i v, i v) = 0` for every `y` in the target of `φ` and every `v ∈ E`.
Then `f` is constant.

This applies for instance to a compact connected complex manifold, with the charts of a
holomorphic atlas, where this condition is `∂∂̄f = 0`; compatibility of the charts is not used,
and only the charts `chartAt E x` enter.

This is the lemma used in the proof of Proposition 2.1 of L. Moret-Bailly, *Pinceaux de variétés
abéliennes*, Astérisque 129 (1985), Chapitre II, p. 49 ("`f` est harmonique, donc `f = 1`"); the
proof takes a maximum and applies the strong maximum principle for planar harmonic functions on
the complex lines of a chart. -/
theorem exists_eq_const_of_pluriharmonic [CompactSpace M] [ConnectedSpace M] {f : M → ℝ}
    (hf : ∀ x : M, ContDiffOn ℝ 2 (f ∘ (chartAt E x).symm) (chartAt E x).target)
    (hlevi : ∀ x : M, ∀ y ∈ (chartAt E x).target, ∀ v : E,
      iteratedFDeriv ℝ 2 (f ∘ (chartAt E x).symm) y ![v, v] +
        iteratedFDeriv ℝ 2 (f ∘ (chartAt E x).symm) y ![Complex.I • v, Complex.I • v] = 0) :
    ∃ c : ℝ, ∀ x : M, f x = c := by
  have hcont := continuous_of_contDiffOn_chart hf
  obtain ⟨x₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hcont.continuousOn
  refine ⟨f x₀, fun x => ?_⟩
  set Z : Set M := {x | f x = f x₀}
  have hZo : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    set φ := chartAt E p
    have hy : φ p ∈ φ.target := φ.map_source (mem_chart_source E p)
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) hy
    -- `f ∘ φ.symm = f x₀` on the ball `ball (φ p) r`
    have hball : ∀ w ∈ ball (φ p) r, f (φ.symm w) = f x₀ := by
      intro w hw
      set v := w - φ p
      set L : ℂ →L[ℝ] E := (1 : ℂ →L[ℝ] ℂ).smulRight v with hL
      have hLapp : ∀ t : ℂ, L t = t • v := fun t => by simp [hL]
      set D : Set ℂ := L ⁻¹' ball 0 r with hDdef
      have hmemD : ∀ t : ℂ, t ∈ D ↔ φ p + t • v ∈ ball (φ p) r := fun t => by
        simp [hDdef, hLapp, mem_ball, dist_eq_norm]
      have hDo : IsOpen D := isOpen_ball.preimage L.continuous
      have hDc : IsPreconnected D :=
        ((convex_ball (0 : E) r).linear_preimage (L.toLinearMap.restrictScalars ℝ)).isPreconnected
      have hharm : HarmonicOnNhd (fun t : ℂ => (f ∘ φ.symm) (φ p + t • v)) D :=
        fun t ht => harmonicOnNhd_comp_line_of_pluriharmonic φ.open_target (hf p) (hlevi p)
          (φ p) v t (hrU ((hmemD t).1 ht))
      have h0 : (0 : ℂ) ∈ D := (hmemD 0).2 (by rw [zero_smul, add_zero]; exact mem_ball_self hr)
      have hval0 : (fun t : ℂ => (f ∘ φ.symm) (φ p + t • v)) 0 = f x₀ := by
        simp only [Function.comp_apply, zero_smul, add_zero]
        rw [φ.left_inv (mem_chart_source E p)]
        exact hp
      have hmaxD : IsMaxOn (fun t : ℂ => (f ∘ φ.symm) (φ p + t • v)) D 0 := by
        intro t _
        exact le_of_le_of_eq (hmax (mem_univ _)) hval0.symm
      have heq := MathlibExt.Analysis.PDE.PlanarHarmonicMaximumPrinciple.eqOn_of_isMaxOn_complex
        hDo hDc hharm h0 hmaxD
      have h1 : (1 : ℂ) ∈ D := (hmemD 1).2 (by simpa [v] using hw)
      have := heq h1
      simp only [one_smul, add_sub_cancel, Function.comp_apply, v] at this
      rw [this, ← hval0]
      simp
    have hnhds : φ.source ∩ φ ⁻¹' ball (φ p) r ∈ 𝓝 p :=
      inter_mem (φ.open_source.mem_nhds (mem_chart_source E p))
        (φ.continuousAt (mem_chart_source E p) (isOpen_ball.mem_nhds (mem_ball_self hr)))
    filter_upwards [hnhds] with z ⟨hzs, hzb⟩
    have := hball (φ z) hzb
    rwa [φ.left_inv hzs] at this
  have hZc : IsClosed Z := isClosed_eq hcont continuous_const
  have hZ_univ : Z = univ := IsClopen.eq_univ ⟨hZc, hZo⟩ ⟨x₀, rfl⟩
  have hx : x ∈ Z := hZ_univ ▸ mem_univ x
  exact hx

end ChartedSpace
