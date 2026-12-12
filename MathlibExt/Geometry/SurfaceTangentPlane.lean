/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Geometry.FaryMilnorShared
import Mathlib

@[expose] public section

namespace WantedExt.Geometry.SurfaceTangentPlaneWanted

/-!
# Tangent plane of a smooth embedded surface

`WantedExt.Geometry.SurfaceTangentPlaneWanted.chartPartialU` and
`WantedExt.Geometry.SurfaceTangentPlaneWanted.chartPartialV` define chart partial derivatives.
`WantedExt.Geometry.SurfaceTangentPlaneWanted.tangentVectors` defines tangent vectors using
globally smooth curves that remain in the surface near the specified time.
`WantedExt.Geometry.SurfaceTangentPlaneWanted.IsSurfaceChart` supplies an open parameter domain,
a smooth regular chart, and a continuous inverse on an open patch of the surface.

## Main results

* `WantedExt.Geometry.SurfaceTangentPlaneWanted.tangentPlane_eq_span` identifies tangent vectors
  at a point of a chart patch with the span of the chart partial derivatives and proves that
  this span has dimension two. The proof differentiates continuous chart coordinates using
  a linear left inverse and extends local chart curves using a smooth bump function.

Source: Petrunin and Zamora Barrera, *What is differential geometry: curves and
surfaces*, v7, Definition 9.1 and Proposition–Definition 9.2, pp. 82–83
(arXiv:2012.11814, https://arxiv.org/abs/2012.11814).
-/

noncomputable section

open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem
open scoped ContDiff Topology
open Filter

/-- **First partial derivative of a surface chart.** For a chart `s : ℝ × ℝ → ℝ³`
and parameters `q = (u, v)`, the partial derivative `s_u(u, v)` is the derivative
at `u` of `u' ↦ s (u', v)`, taken to be `0` when not differentiable. -/
def chartPartialU (s : ℝ × ℝ → Space) (q : ℝ × ℝ) : Space :=
  deriv (fun u : ℝ => s (u, q.2)) q.1

/-- **Second partial derivative of a surface chart.** For a chart `s : ℝ × ℝ → ℝ³`
and parameters `q = (u, v)`, the partial derivative `s_v(u, v)` is the derivative
at `v` of `v' ↦ s (u, v')`, taken to be `0` when not differentiable. -/
def chartPartialV (s : ℝ × ℝ → Space) (q : ℝ × ℝ) : Space :=
  deriv (fun v : ℝ => s (q.1, v)) q.2

/-- **Tangent vectors of a surface.** Let `S` be a subset of Euclidean 3-space and
`p` a point. A vector `w` is tangent to `S` at `p` when some C^∞ (smooth) curve
`r : ℝ → ℝ³` with `r t = p`, running in `S` near `t`, has velocity `w` at `t`.
No regularity is imposed on `r`, so for `p ∈ S` the constant path yields the
zero velocity. Petrunin and Zamora Barrera define these velocities for a smooth surface `S`
(Definition 9.1); the definition here applies to any subset of three-space.

Source: Petrunin and Zamora Barrera, *What is differential geometry: curves and
surfaces*, v7, Definition 9.1, p. 82 (arXiv:2012.11814,
https://arxiv.org/abs/2012.11814). -/
def tangentVectors (S : Set Space) (p : Space) : Set Space :=
  { w : Space |
    ∃ (r : ℝ → Space) (t : ℝ),
      ContDiff ℝ ∞ r ∧
        r t = p ∧
        (∃ δ : ℝ, 0 < δ ∧ ∀ t' : ℝ, t' ∈ Set.Ioo (t - δ) (t + δ) → r t' ∈ S) ∧
        velocity r t = w }

/-- **Smooth regular surface chart.** A map `s : ℝ × ℝ → ℝ³` is a C^∞ (smooth)
regular chart of `S` on the parameter domain `U` when `U` is open, `s` is C^∞
(smooth) on `U`, maps `U` into `S`, is an open embedding onto its image (so the
image is the trace of an open set on `S`, with a continuous inverse), and is
regular: the partial derivatives `s_u` and `s_v` are linearly independent at
every point of `U`. In Petrunin and Zamora Barrera a chart is a smooth regular embedding of an
open connected parameter set onto an open patch of a smooth surface (§8F); the definition here
is local chart data for any subset of three-space, without connectedness of the domain.

Source: Petrunin and Zamora Barrera, *What is differential geometry: curves and
surfaces*, v7, §8F, pp. 78–79 (arXiv:2012.11814, https://arxiv.org/abs/2012.11814). -/
structure IsSurfaceChart (S : Set Space) (s : ℝ × ℝ → Space) (U : Set (ℝ × ℝ)) : Prop where
  /-- The parameter domain is open. -/
  domain_open : IsOpen U
  /-- The chart is C^∞ (smooth) on its domain. -/
  smooth : ContDiffOn ℝ ∞ s U
  /-- The chart maps its domain into the surface. -/
  maps_into : Set.MapsTo s U S
  /-- The chart is an open embedding: its image is the trace on `S` of an open
  set, with a continuous inverse. -/
  openEmbedding :
    ∃ V : Set Space,
      IsOpen V ∧
        s '' U = S ∩ V ∧
        ∃ toParam : Space → ℝ × ℝ,
          ContinuousOn toParam (S ∩ V) ∧
            (∀ q : ℝ × ℝ, q ∈ U → toParam (s q) = q) ∧
            ∀ y : Space, y ∈ S ∩ V → s (toParam y) = y
  /-- The chart is regular: the partial derivatives are linearly independent at
  every point of the domain. -/
  regular :
    ∀ q : ℝ × ℝ, q ∈ U → LinearIndependent ℝ ![chartPartialU s q, chartPartialV s q]

private theorem chart_derivative {s : ℝ × ℝ → Space} {U : Set (ℝ × ℝ)}
    {q : ℝ × ℝ} (hU : IsOpen U) (hs : ContDiffOn ℝ ∞ s U) (hq : q ∈ U) :
    HasFDerivAt s (fderiv ℝ s q) q ∧
      fderiv ℝ s q (1, 0) = chartPartialU s q ∧
      fderiv ℝ s q (0, 1) = chartPartialV s q := by
  have hd := (hs.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  refine ⟨hd.hasFDerivAt, ?_, ?_⟩
  · exact (hd.hasFDerivAt.comp_hasDerivAt q.1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))).deriv.symm
  · exact (hd.hasFDerivAt.comp_hasDerivAt q.2
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))).deriv.symm

/-- **Tangent plane of a smooth embedded surface.** Let `S` be a subset of Euclidean 3-space,
`p ∈ S`, `s` a smooth regular chart of `S` on `U`, and `q ∈ U` with `s q = p`. Then the set of
tangent vectors of `S` at `p` is the span of the chart partial derivatives `s_u(q)` and `s_v(q)`,
and that span is two-dimensional. Nothing is required of `S` away from the patch. Petrunin and
Zamora Barrera state this for a smooth surface `S` (v7, Proposition–Definition 9.2, pp. 82–83).

Source: Petrunin and Zamora Barrera, *What is differential geometry: curves and
surfaces*, v7, Definition 9.1 and Proposition–Definition 9.2, pp. 82–83
(arXiv:2012.11814, https://arxiv.org/abs/2012.11814). -/
public theorem tangentPlane_eq_span {S : Set Space} {p : Space}
    {s : ℝ × ℝ → Space} {U : Set (ℝ × ℝ)} {q : ℝ × ℝ} (_hp : p ∈ S)
    (_hchart : IsSurfaceChart S s U) (_hq : q ∈ U) (_hpq : s q = p) :
    tangentVectors S p = ↑(Submodule.span ℝ {chartPartialU s q, chartPartialV s q}) ∧
      Module.finrank ℝ ↥(Submodule.span ℝ {chartPartialU s q, chartPartialV s q}) = 2
    := by
  obtain ⟨hd, hu, hv⟩ := chart_derivative _hchart.domain_open _hchart.smooth _hq
  let L := fderiv ℝ s q
  have hpair (a : ℝ × ℝ) :
      L a = a.1 • chartPartialU s q + a.2 • chartPartialV s q := by
    have ha : a = a.1 • (1, 0) + a.2 • (0, 1) := by ext <;> simp
    calc
      L a = L (a.1 • (1, 0) + a.2 • (0, 1)) := congrArg L ha
      _ = a.1 • chartPartialU s q + a.2 • chartPartialV s q := by
        simp only [map_add, map_smul, hu, hv, L]
  have hinj : Function.Injective L := by
    intro a b hab
    have hz : L (a - b) = 0 := by simp only [map_sub, hab, sub_self]
    obtain ⟨h1, h2⟩ := (LinearIndependent.pair_iff.mp (_hchart.regular q _hq))
      (a - b).1 (a - b).2 ((hpair (a - b)).symm.trans hz)
    apply sub_eq_zero.mp
    exact Prod.ext h1 h2
  have hrange : L.range = Submodule.span ℝ {chartPartialU s q, chartPartialV s q} := by
    ext w
    constructor
    · rintro ⟨a, rfl⟩
      exact Submodule.mem_span_pair.mpr ⟨a.1, a.2, (hpair a).symm⟩
    · intro hw
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hw
      exact ⟨(a, b), (hpair (a, b)).trans hab⟩
  refine ⟨?_, ?_⟩
  · ext w
    change w ∈ tangentVectors S p ↔ w ∈ Submodule.span ℝ {chartPartialU s q, chartPartialV s q}
    rw [← hrange]
    constructor
    · rintro ⟨r, t, hr, hrt, ⟨δ, hδ, hrS⟩, hrw⟩
      obtain ⟨V, hV, himage, toParam, hcont, hleft, hright⟩ := _hchart.openEmbedding
      have hpV : p ∈ S ∩ V := by
        rw [← himage]
        exact ⟨q, _hq, _hpq⟩
      have hS : ∀ᶠ t' in 𝓝 t, r t' ∈ S :=
        Filter.mem_of_superset (Ioo_mem_nhds (a := t - δ) (b := t + δ)
          (by linarith) (by linarith)) hrS
      have hV' : ∀ᶠ t' in 𝓝 t, r t' ∈ V :=
        hr.continuous.continuousAt.tendsto.eventually (hrt.symm ▸ hV.mem_nhds hpV.2)
      have hpatch : ∀ᶠ t' in 𝓝 t, r t' ∈ S ∩ V := hS.and hV'
      have hbase : toParam (r t) = q := by
        rw [hrt, ← _hpq]
        exact hleft q _hq
      have hgc : ContinuousAt (toParam ∘ r) t :=
        (hcont (r t) (by simpa only [hrt] using hpV)).tendsto.comp
          (tendsto_nhdsWithin_iff.mpr ⟨hr.continuous.continuousAt, hpatch⟩)
      have hcomp : s ∘ (toParam ∘ r) =ᶠ[𝓝 t] r :=
        hpatch.mono fun t' ht' => hright (r t') ht'
      have hd' : HasFDerivAt s L ((toParam ∘ r) t) := by
        simpa only [Function.comp_apply, hbase] using hd
      obtain ⟨A, hA⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
      have hg := hd'.of_comp_of_leftInverse hgc
        (hr.contDiffAt.differentiableAt (by simp)).hasFDerivAt hcomp hA
      have hder := ((hd'.comp t hg).congr_of_eventuallyEq hcomp.symm).hasDerivAt.deriv
      refine ⟨(A.comp (fderiv ℝ r t)) 1, ?_⟩
      change L ((A.comp (fderiv ℝ r t)) 1) = w
      rw [← hrw]
      exact hder.symm
    · rintro ⟨a, rfl⟩
      let c : ℝ → ℝ × ℝ := fun t => q + t • a
      have hc : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_id.smul contDiff_const)
      have hW : c ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
        apply hc.continuous.continuousAt.preimage_mem_nhds
        simpa only [c, zero_smul, add_zero] using _hchart.domain_open.mem_nhds _hq
      obtain ⟨ε, hε, hεW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hW
      let b : ContDiffBump (0 : ℝ) :=
        { rIn := ε / 2
          rOut := ε
          rIn_pos := half_pos hε
          rIn_lt_rOut := half_lt_self hε }
      let r : ℝ → Space := fun t => p + b t • (s (c t) - p)
      have hr : ContDiff ℝ ∞ r := by
        rw [contDiff_iff_contDiffAt]
        intro t
        by_cases ht : t ∈ tsupport b
        · have hct : c t ∈ U := hεW (by simpa only [b.tsupport_eq] using ht)
          exact contDiffAt_const.add (b.contDiffAt.smul
            (((_hchart.smooth.contDiffAt (_hchart.domain_open.mem_nhds hct)).comp t
              hc.contDiffAt).sub contDiffAt_const))
        · apply contDiffAt_const.congr_of_eventuallyEq (f := fun _ : ℝ => p)
          exact (notMem_tsupport_iff_eventuallyEq.mp ht).mono fun t' ht' => by
            simp only [r, ht', Pi.zero_apply, zero_smul, add_zero]
      have heq : r =ᶠ[𝓝 (0 : ℝ)] s ∘ c :=
        b.eventuallyEq_one.mono fun t ht => by simp only [r, ht, Pi.one_apply, one_smul,
          add_sub_cancel, Function.comp_apply]
      have hrS : ∀ᶠ t in 𝓝 (0 : ℝ), r t ∈ S := by
        filter_upwards [heq, hW] with t ht hct
        rw [ht]
        exact _hchart.maps_into hct
      obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.mp hrS
      refine ⟨r, 0, hr, ?_, ⟨δ, hδ, ?_⟩, ?_⟩
      · simpa only [c, zero_smul, add_zero, Function.comp_apply, _hpq] using
          heq.self_of_nhds
      · intro t ht
        apply hδS
        simp only [Set.mem_Ioo, zero_sub, zero_add] at ht
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr ht
      · have hdc : HasDerivAt c a 0 := by
          convert (hasDerivAt_const (0 : ℝ) q).add
            ((hasDerivAt_id (0 : ℝ)).smul_const a) using 1 <;> simp [c]
          rfl
        have hds : HasDerivAt (s ∘ c) (L a) 0 := by
          apply HasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) _ hdc
          simpa only [c, zero_smul, add_zero] using hd
        exact (hds.congr_of_eventuallyEq heq).deriv
  · have hfin := finrank_span_eq_card (_hchart.regular q _hq)
    have hset : Set.range ![chartPartialU s q, chartPartialV s q] =
        {chartPartialU s q, chartPartialV s q} :=
      Matrix.range_cons_cons_empty _ _ _
    rw [hset] at hfin
    exact hfin

end

end WantedExt.Geometry.SurfaceTangentPlaneWanted
