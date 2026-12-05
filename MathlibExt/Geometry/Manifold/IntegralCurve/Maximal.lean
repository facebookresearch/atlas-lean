/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Maximal integral curves and the algebra of the maximal flow

Fix a vector field `v : (x : M) → TangentSpace I x` on a manifold `M` modelled on a real normed
space, and a point `p : M`. The set `maximalMIntegralCurveDomain v p ⊆ ℝ` consists of the times
`t` for which there are `a < 0 < b` with `t ∈ Ioo a b` and a curve `γ` with `γ 0 = p` and
`IsMIntegralCurveOn γ v (Ioo a b)`. At such a time, `maximalMIntegralCurve v p t` is `γ t` for
one such witness `γ`, chosen with `Exists.choose`; when `v` is `C¹` and `M` is a Hausdorff `C¹`
manifold without boundary, all witnesses give the same value (`eqOn_maximalMIntegralCurve`).
We also set `maximalMFlow v (t, p) = maximalMIntegralCurve v p t` and let
`maximalMFlowDomain v ⊆ ℝ × M` be the set of `(t, p)` with `t ∈ maximalMIntegralCurveDomain v p`.

Under these hypotheses on `v` and `M`: the set `maximalMIntegralCurveDomain v p` is open and
order-connected, and it contains `0` if the model space is complete; the curve
`maximalMIntegralCurve v p` satisfies `IsMIntegralCurveOn` on it; and whenever `γ 0 = p` and
`IsMIntegralCurveOn γ v J` for an open order-connected `J ∋ 0`, we get
`J ⊆ maximalMIntegralCurveDomain v p` and `maximalMIntegralCurve v p = γ` on `J`. Writing `θ`
for `maximalMFlow v` and `𝒟` for `maximalMFlowDomain v`, we prove
`θ (t, θ (s, p)) = θ (t + s, p)` when `(s, p)` and `(t + s, p)` lie in `𝒟`; that for
`(s, p) ∈ 𝒟`, the pair `(t, θ (s, p))` lies in `𝒟` exactly when `(t + s, p)` does; and that
`p ↦ θ (t, p)` is a bijection from `{p | (t, p) ∈ 𝒟}` onto `{p | (-t, p) ∈ 𝒟}` whose inverse is
`p ↦ θ (-t, p)`.

Openness of `𝒟` in `ℝ × M` and smoothness of `θ` are not treated here.

## Main definitions

* `maximalMIntegralCurveDomain v p`, `maximalMIntegralCurve v p`: as above; the curve equals `p`
  at times outside `maximalMIntegralCurveDomain v p`.
* `maximalMFlowDomain v`, `maximalMFlow v`: as above; `maximalMFlow v` is defined on all of
  `ℝ × M` and equals `p` at `(t, p) ∉ maximalMFlowDomain v`.

## Main results

* `isOpen_maximalMIntegralCurveDomain`, `ordConnected_maximalMIntegralCurveDomain`,
  `zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt`.
* `subset_maximalMIntegralCurveDomain`, `eqOn_maximalMIntegralCurve`: maximality.
* `isMIntegralCurveOn_maximalMIntegralCurve`.
* `maximalMFlow_add`, `maximalMIntegralCurveDomain_maximalMIntegralCurve`,
  `mem_maximalMFlowDomain_maximalMFlow_iff`.
* `mapsTo_maximalMFlow`, `leftInvOn_maximalMFlow`, `bijOn_maximalMFlow`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorem 9.12: parts
  (a) and (b), the group law, and the bijectivity statement of part (c); openness of the domain
  and smoothness are not proved here.
* Adapted from Lean code by co-author Tsutomu Okano (toskua), his original work, which is not
  publicly available.
-/

@[expose] public section

open Set Function
open scoped Topology Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {p : M}

/-! ### The maximal domain and the maximal integral curve -/

variable (v) in
/-- The set of `t : ℝ` for which there are `a < 0 < b` with `t ∈ Ioo a b` and a curve
`γ : ℝ → M` with `γ 0 = p` and `IsMIntegralCurveOn γ v (Ioo a b)`. -/
def maximalMIntegralCurveDomain (p : M) : Set ℝ :=
  {t | ∃ γ : ℝ → M, γ 0 = p ∧ ∃ a b : ℝ, (0 : ℝ) ∈ Ioo a b ∧ t ∈ Ioo a b ∧
    IsMIntegralCurveOn γ v (Ioo a b)}

open Classical in
variable (v) in
/-- For `t ∈ maximalMIntegralCurveDomain v p`, the value at `t` is `γ t`, where `γ` is a curve
witnessing `t ∈ maximalMIntegralCurveDomain v p`, chosen with `Exists.choose`. For a `C¹` field
on a Hausdorff `C¹` manifold without boundary, every witness gives the same value
(`eqOn_maximalMIntegralCurve`). For `t ∉ maximalMIntegralCurveDomain v p` the value is `p`, which
carries no meaning. -/
def maximalMIntegralCurve (p : M) (t : ℝ) : M :=
  if h : t ∈ maximalMIntegralCurveDomain v p then h.choose t else p

/-- Membership in `maximalMIntegralCurveDomain v p`, unfolded. -/
theorem mem_maximalMIntegralCurveDomain {t : ℝ} :
    t ∈ maximalMIntegralCurveDomain v p ↔ ∃ γ : ℝ → M, γ 0 = p ∧ ∃ a b : ℝ,
      (0 : ℝ) ∈ Ioo a b ∧ t ∈ Ioo a b ∧ IsMIntegralCurveOn γ v (Ioo a b) :=
  Iff.rfl

/-- At time `0`, `maximalMIntegralCurve v p` takes the value `p`. -/
@[simp]
theorem maximalMIntegralCurve_zero (v : (x : M) → TangentSpace I x) (p : M) :
    maximalMIntegralCurve v p 0 = p := by
  unfold maximalMIntegralCurve
  split_ifs with h
  · exact h.choose_spec.1
  · rfl

/-- `maximalMIntegralCurveDomain v p` is an open subset of `ℝ`. -/
theorem isOpen_maximalMIntegralCurveDomain (v : (x : M) → TangentSpace I x) (p : M) :
    IsOpen (maximalMIntegralCurveDomain v p) := by
  refine isOpen_iff_mem_nhds.mpr fun t ⟨γ, hγ0, a, b, h0, ht, hγ⟩ ↦ ?_
  exact Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ ⟨γ, hγ0, a, b, h0, hs, hγ⟩

/-- If `maximalMIntegralCurveDomain v p` contains some `t`, it contains `0`. -/
theorem zero_mem_maximalMIntegralCurveDomain_of_mem {t : ℝ}
    (ht : t ∈ maximalMIntegralCurveDomain v p) : (0 : ℝ) ∈ maximalMIntegralCurveDomain v p := by
  obtain ⟨γ, hγ0, a, b, h0, -, hγ⟩ := ht
  exact ⟨γ, hγ0, a, b, h0, h0, hγ⟩

/-- `maximalMIntegralCurveDomain v p` is order-connected: it contains every time between two of its
elements. -/
theorem ordConnected_maximalMIntegralCurveDomain (v : (x : M) → TangentSpace I x) (p : M) :
    (maximalMIntegralCurveDomain v p).OrdConnected := by
  refine ⟨fun x ⟨γ, hγ0, a, b, h0, hx, hγ⟩ y ⟨γ', hγ0', a', b', h0', hy, hγ'⟩ z hz ↦ ?_⟩
  rcases le_total z 0 with hz0 | hz0
  · exact ⟨γ, hγ0, a, b, h0, ⟨hx.1.trans_le hz.1, hz0.trans_lt h0.2⟩, hγ⟩
  · exact ⟨γ', hγ0', a', b', h0', ⟨h0'.1.trans_le hz0, hz.2.trans_lt hy.2⟩, hγ'⟩

/-- `maximalMIntegralCurveDomain v p` is a convex subset of `ℝ`. -/
theorem convex_maximalMIntegralCurveDomain (v : (x : M) → TangentSpace I x) (p : M) :
    Convex ℝ (maximalMIntegralCurveDomain v p) :=
  (ordConnected_maximalMIntegralCurveDomain v p).convex

/-- Let `M` be a `C¹` manifold without boundary modelled on a real Banach space, and let `v` be
`C¹` at `p`. Then `0 ∈ maximalMIntegralCurveDomain v p`. -/
theorem zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M] (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) p) :
    (0 : ℝ) ∈ maximalMIntegralCurveDomain v p := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 hv
  obtain ⟨ε, hε, hγε⟩ := isMIntegralCurveAt_iff'.mp hγ
  have hball : Metric.ball (0 : ℝ) ε = Ioo (-ε) ε := by
    ext t
    simp [abs_lt]
  rw [hball] at hγε
  exact ⟨γ, hγ0, -ε, ε, ⟨by linarith, hε⟩, ⟨by linarith, hε⟩, hγε⟩

@[deprecated (since := "2026-12-01")]
alias zero_mem_maximalMIntegralCurveDomain :=
  zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt

/-- Two points `t₀, t₁` of an open order-connected `J ⊆ ℝ` lie in some `Ioo a b ⊆ J`. -/
private lemma exists_Ioo_subset {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ J) (ht₁ : t₁ ∈ J) :
    ∃ a b : ℝ, t₀ ∈ Ioo a b ∧ t₁ ∈ Ioo a b ∧ Ioo a b ⊆ J := by
  have hmin : min t₀ t₁ ∈ J := by rcases min_choice t₀ t₁ with h | h <;> rw [h] <;> assumption
  have hmax : max t₀ t₁ ∈ J := by rcases max_choice t₀ t₁ with h | h <;> rw [h] <;> assumption
  obtain ⟨l, l', ⟨hl, hl'⟩, hlJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hmin)
  obtain ⟨u', u, ⟨hu', hu⟩, huJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJ.mem_nhds hmax)
  have hsub := hJc.out (hlJ ⟨show l < (l + min t₀ t₁) / 2 by linarith, by linarith⟩)
    (huJ ⟨show u' < (max t₀ t₁ + u) / 2 by linarith, by linarith⟩)
  refine ⟨(l + min t₀ t₁) / 2, (max t₀ t₁ + u) / 2, ?_, ?_, Ioo_subset_Icc_self.trans hsub⟩ <;>
    constructor <;> linarith [min_le_left t₀ t₁, min_le_right t₀ t₁, le_max_left t₀ t₁,
      le_max_right t₀ t₁]

/-- **Maximality of the domain.** Let `J ⊆ ℝ` be open and order-connected with `0 ∈ J`, and let
`γ : ℝ → M` satisfy `γ 0 = p` and `IsMIntegralCurveOn γ v J`. Then
`J ⊆ maximalMIntegralCurveDomain v p`. -/
theorem subset_maximalMIntegralCurveDomain {γ : ℝ → M} {J : Set ℝ} (hJ : IsOpen J)
    (hJc : J.OrdConnected) (h0 : (0 : ℝ) ∈ J) (hγ0 : γ 0 = p) (hγ : IsMIntegralCurveOn γ v J) :
    J ⊆ maximalMIntegralCurveDomain v p := fun t ht ↦ by
  obtain ⟨a, b, h0', ht', hsub⟩ := exists_Ioo_subset hJ hJc h0 ht
  exact ⟨γ, hγ0, a, b, h0', ht', hγ.mono hsub⟩

variable [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M]

/-- **Maximality of the curve.** Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold
without boundary. Let `J ⊆ ℝ` be open and order-connected with `0 ∈ J`, and let `γ : ℝ → M`
satisfy `γ 0 = p` and `IsMIntegralCurveOn γ v J`. Then `maximalMIntegralCurve v p t = γ t` for
every `t ∈ J`. -/
theorem eqOn_maximalMIntegralCurve (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    {γ : ℝ → M} {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hγ0 : γ 0 = p) (hγ : IsMIntegralCurveOn γ v J) :
    EqOn (maximalMIntegralCurve v p) γ J := fun t ht ↦ by
  obtain ⟨a, b, h0ab, htab, hsub⟩ := exists_Ioo_subset hJ hJc h0 ht
  have hmem : t ∈ maximalMIntegralCurveDomain v p := ⟨γ, hγ0, a, b, h0ab, htab, hγ.mono hsub⟩
  obtain ⟨hc0, a', b', h0', ht', hc⟩ := hmem.choose_spec
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless
    (a := max a a') (b := min b b') (t₀ := 0) ⟨max_lt h0ab.1 h0'.1, lt_min h0ab.2 h0'.2⟩ hv
    (hc.mono (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)))
    ((hγ.mono hsub).mono (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)))
    (by rw [hc0, hγ0])
  have hchoice : maximalMIntegralCurve v p t = hmem.choose t := dite_eq_left hmem
  rw [hchoice]
  exact heq ⟨max_lt htab.1 ht'.1, lt_min htab.2 ht'.2⟩

/-- Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold without boundary. Then
`IsMIntegralCurveOn (maximalMIntegralCurve v p) v (maximalMIntegralCurveDomain v p)`: the curve is
tangent to `v` at every time of `maximalMIntegralCurveDomain v p`. -/
theorem isMIntegralCurveOn_maximalMIntegralCurve
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (p : M) :
    IsMIntegralCurveOn (maximalMIntegralCurve v p) v (maximalMIntegralCurveDomain v p) := by
  refine IsMIntegralCurveAt.isMIntegralCurveOn fun t ⟨γ, hγ0, a, b, h0, htab, hγ⟩ ↦ ?_
  have hEq := eqOn_maximalMIntegralCurve hv isOpen_Ioo ordConnected_Ioo h0 hγ0 hγ
  have hmax : IsMIntegralCurveOn (maximalMIntegralCurve v p) v (Ioo a b) := fun s hs ↦ by
    have h := ((hγ s hs).hasMFDerivAt (Ioo_mem_nhds hs.1 hs.2)).congr_of_eventuallyEq
      (hEq.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2))
    rw [← hEq hs] at h
    exact h.hasMFDerivWithinAt
  exact hmax.isMIntegralCurveAt (Ioo_mem_nhds htab.1 htab.2)

/-! ### The maximal flow -/

variable (v) in
/-- The set of pairs `(t, p) : ℝ × M` with `t ∈ maximalMIntegralCurveDomain v p`. -/
def maximalMFlowDomain : Set (ℝ × M) :=
  {q | q.1 ∈ maximalMIntegralCurveDomain v q.2}

variable (v) in
/-- `maximalMFlow v (t, p)` is `maximalMIntegralCurve v p t`. It is defined on all of `ℝ × M`;
at `(t, p) ∉ maximalMFlowDomain v` its value is `p`, which carries no meaning. -/
def maximalMFlow (q : ℝ × M) : M :=
  maximalMIntegralCurve v q.2 q.1

omit [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M] in
/-- `maximalMFlow v (t, p)` unfolds to `maximalMIntegralCurve v p t`. -/
@[simp]
theorem maximalMFlow_apply (v : (x : M) → TangentSpace I x) (t : ℝ) (p : M) :
    maximalMFlow v (t, p) = maximalMIntegralCurve v p t :=
  rfl

omit [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M] in
/-- Membership in `maximalMFlowDomain v`, unfolded. -/
theorem mem_maximalMFlowDomain {q : ℝ × M} :
    q ∈ maximalMFlowDomain v ↔ q.1 ∈ maximalMIntegralCurveDomain v q.2 :=
  Iff.rfl

omit [T2Space M] in
/-- Let `M` be a `C¹` manifold without boundary modelled on a real Banach space, and let `v` be
`C¹` at `p`. Then `(0, p) ∈ maximalMFlowDomain v`. -/
theorem zero_mem_maximalMFlowDomain_of_contMDiffAt [CompleteSpace E]
    (hv : CMDiffAt 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) p) :
    ((0 : ℝ), p) ∈ maximalMFlowDomain v :=
  zero_mem_maximalMIntegralCurveDomain_of_contMDiffAt hv

@[deprecated (since := "2026-12-01")]
alias zero_mem_maximalMFlowDomain := zero_mem_maximalMFlowDomain_of_contMDiffAt

omit [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M] in
/-- `maximalMFlow v (0, p) = p`. -/
theorem maximalMFlow_zero (v : (x : M) → TangentSpace I x) (p : M) :
    maximalMFlow v (0, p) = p :=
  maximalMIntegralCurve_zero v p

/-- Let `s ∈ maximalMIntegralCurveDomain v p` and `q = maximalMIntegralCurve v p s`. Every `u` with
`u + s ∈ maximalMIntegralCurveDomain v p` lies in `maximalMIntegralCurveDomain v q`, and for such
`u`, `maximalMIntegralCurve v q u = maximalMIntegralCurve v p (u + s)`. -/
private lemma translate_aux (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {s : ℝ}
    (hs : s ∈ maximalMIntegralCurveDomain v p) :
    (· + s) ⁻¹' maximalMIntegralCurveDomain v p ⊆
        maximalMIntegralCurveDomain v (maximalMIntegralCurve v p s) ∧
      EqOn (maximalMIntegralCurve v (maximalMIntegralCurve v p s))
        (fun u ↦ maximalMIntegralCurve v p (u + s))
        ((· + s) ⁻¹' maximalMIntegralCurveDomain v p) := by
  have hJ : IsOpen ((· + s) ⁻¹' maximalMIntegralCurveDomain v p) :=
    (isOpen_maximalMIntegralCurveDomain v p).preimage (continuous_id.add continuous_const)
  have hJc : ((· + s) ⁻¹' maximalMIntegralCurveDomain v p).OrdConnected :=
    ⟨fun x hx y hy z hz ↦ (ordConnected_maximalMIntegralCurveDomain v p).out hx hy
      ⟨by simpa using hz.1, by simpa using hz.2⟩⟩
  have h0 : (0 : ℝ) ∈ (· + s) ⁻¹' maximalMIntegralCurveDomain v p := by simpa using hs
  have hγ0 : (fun u ↦ maximalMIntegralCurve v p (u + s)) 0 = maximalMIntegralCurve v p s := by
    simp
  have hγ : IsMIntegralCurveOn (fun u ↦ maximalMIntegralCurve v p (u + s)) v
      ((· + s) ⁻¹' maximalMIntegralCurveDomain v p) :=
    (isMIntegralCurveOn_maximalMIntegralCurve hv p).comp_add s
  exact ⟨subset_maximalMIntegralCurveDomain hJ hJc h0 hγ0 hγ,
    eqOn_maximalMIntegralCurve hv hJ hJc h0 hγ0 hγ⟩

/-- **Composition of flow maps.** Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold
without boundary. Suppose `(s, p)` and `(t + s, p)` belong to `maximalMFlowDomain v`. Then
`maximalMFlow v (t, maximalMFlow v (s, p)) = maximalMFlow v (t + s, p)`. -/
theorem maximalMFlow_add (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {s t : ℝ}
    (hs : (s, p) ∈ maximalMFlowDomain v) (hts : (t + s, p) ∈ maximalMFlowDomain v) :
    maximalMFlow v (t, maximalMFlow v (s, p)) = maximalMFlow v (t + s, p) :=
  (translate_aux hv hs).2 (show t + s ∈ maximalMIntegralCurveDomain v p from hts)

/-- Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold without boundary. Let
`s ∈ maximalMIntegralCurveDomain v p` and `q = maximalMIntegralCurve v p s`. Then
`t ∈ maximalMIntegralCurveDomain v q` exactly when `t + s ∈ maximalMIntegralCurveDomain v p`. -/
theorem maximalMIntegralCurveDomain_maximalMIntegralCurve
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {s : ℝ}
    (hs : s ∈ maximalMIntegralCurveDomain v p) :
    maximalMIntegralCurveDomain v (maximalMIntegralCurve v p s) =
      (· + s) ⁻¹' maximalMIntegralCurveDomain v p := by
  set q := maximalMIntegralCurve v p s
  refine Subset.antisymm (fun t ht ↦ ?_) (translate_aux hv hs).1
  have h0 : (0 : ℝ) ∈ maximalMIntegralCurveDomain v p :=
    zero_mem_maximalMIntegralCurveDomain_of_mem hs
  have hneg : -s ∈ maximalMIntegralCurveDomain v q :=
    (translate_aux hv hs).1 (show -s + s ∈ maximalMIntegralCurveDomain v p by simpa using h0)
  have hback : maximalMIntegralCurve v q (-s) = p := by
    have h := (translate_aux hv hs).2 (show -s + s ∈ maximalMIntegralCurveDomain v p by
      simpa using h0)
    simpa using h
  have h := (translate_aux hv hneg).1 (show t + s + -s ∈ maximalMIntegralCurveDomain v q by
    simpa using ht)
  rwa [hback] at h

/-- Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold without boundary. For
`(s, p) ∈ maximalMFlowDomain v`, the pair `(t, maximalMFlow v (s, p))` belongs to
`maximalMFlowDomain v` if and only if `(t + s, p)` does. -/
theorem mem_maximalMFlowDomain_maximalMFlow_iff
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) {s t : ℝ}
    (hs : (s, p) ∈ maximalMFlowDomain v) :
    (t, maximalMFlow v (s, p)) ∈ maximalMFlowDomain v ↔ (t + s, p) ∈ maximalMFlowDomain v := by
  change t ∈ maximalMIntegralCurveDomain v (maximalMIntegralCurve v p s) ↔ _
  rw [maximalMIntegralCurveDomain_maximalMIntegralCurve hv hs]
  rfl

/-- Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold without boundary. For every `t : ℝ`,
`p ↦ maximalMFlow v (t, p)` sends `{p | (t, p) ∈ maximalMFlowDomain v}` into
`{p | (-t, p) ∈ maximalMFlowDomain v}`. -/
theorem mapsTo_maximalMFlow (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (t : ℝ) :
    MapsTo (fun p ↦ maximalMFlow v (t, p)) {p | (t, p) ∈ maximalMFlowDomain v}
      {p | (-t, p) ∈ maximalMFlowDomain v} := fun p hp ↦ by
  have h0 := zero_mem_maximalMIntegralCurveDomain_of_mem (show t ∈ _ from hp)
  exact (mem_maximalMFlowDomain_maximalMFlow_iff hv hp).mpr
    (show -t + t ∈ maximalMIntegralCurveDomain v p by simpa using h0)

/-- Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold without boundary. For every
`t : ℝ` and every `p` with `(t, p) ∈ maximalMFlowDomain v`,
`maximalMFlow v (-t, maximalMFlow v (t, p)) = p`. -/
theorem leftInvOn_maximalMFlow (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
    (t : ℝ) :
    LeftInvOn (fun p ↦ maximalMFlow v (-t, p)) (fun p ↦ maximalMFlow v (t, p))
      {p | (t, p) ∈ maximalMFlowDomain v} := fun p hp ↦ by
  have h0 := zero_mem_maximalMIntegralCurveDomain_of_mem (show t ∈ _ from hp)
  have h := maximalMFlow_add hv (t := -t) hp (show -t + t ∈ maximalMIntegralCurveDomain v p by
    simpa using h0)
  simpa using h

/-- Let `v` be a `C¹` vector field on a Hausdorff `C¹` manifold without boundary. For every `t : ℝ`,
`p ↦ maximalMFlow v (t, p)` is a bijection from `{p | (t, p) ∈ maximalMFlowDomain v}` onto
`{p | (-t, p) ∈ maximalMFlowDomain v}`; its inverse is `p ↦ maximalMFlow v (-t, p)`. -/
theorem bijOn_maximalMFlow (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (t : ℝ) :
    BijOn (fun p ↦ maximalMFlow v (t, p)) {p | (t, p) ∈ maximalMFlowDomain v}
      {p | (-t, p) ∈ maximalMFlowDomain v} := by
  refine InvOn.bijOn ⟨leftInvOn_maximalMFlow hv t, ?_⟩ (mapsTo_maximalMFlow hv t) ?_
  · simpa using leftInvOn_maximalMFlow hv (-t)
  · simpa using mapsTo_maximalMFlow hv (-t)
