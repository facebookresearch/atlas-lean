/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.WeierstrassParametrization
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.LatticeDiscriminant
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.DiscriminantNeZero
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The Weierstrass parametrization is locally biholomorphic

Let $L$ be a period pair with lattice $\Lambda$, invariants $g_2, g_3$, Weierstrass function $\wp$
and derivative $\wp'$, and let $E_L : Y^2Z = 4X^3 - g_2XZ^2 - g_3Z^3$. Milne's Proposition 3.7
states that $z \mapsto (\wp(z) : \wp'(z) : 1)$, $0 \mapsto (0 : 1 : 0)$, induces an isomorphism of
Riemann surfaces $\mathbb{C}/\Lambda \to E_L(\mathbb{C})$. Its bijectivity is
`PeriodPair.bijective_weierstrassParamQuot`. Mathlib has no complex-manifold structure on
$\mathbb{C}/\Lambda$ (only a charted-space structure on quotients by properly discontinuous
actions, without smoothness of the transition maps) and none on a projective plane curve, so the
global statement cannot be formulated yet. This module proves its local content on $\mathbb{C}$:
in the standard charts of $E_L(\mathbb{C})$ (the coordinate $x$ near affine points with $y \ne 0$,
the coordinate $y$ near the three affine points with $y = 0$, and the coordinate $u = x/y$ near the
point at infinity, in the affine chart $u = X/Y$, $v = Z/Y$), the parametrization is a local
biholomorphism of open subsets of $\mathbb{C}$, in the sense of Mathlib's `IsLocalDiffeomorphAt`
for the model `𝓘(ℂ)` and smoothness `ω` (analytic).

## Main results

* `PeriodPair.analyticAt_weierstrassP_prod`: $z \mapsto (\wp(z), \wp'(z))$ is analytic off
  $\Lambda$.
* `PeriodPair.deriv_derivWeierstrassP`: $\wp'' = 6\wp^2 - g_2/2$ off $\Lambda$.
* `PeriodPair.deriv_derivWeierstrassP_ne_zero`: $\wp''(z) \ne 0$ at the half periods.
* `PeriodPair.isLocalDiffeomorphAt_weierstrassP`: $\wp$ is a local biholomorphism at
  $z \notin \Lambda$ with $\wp'(z) \ne 0$.
* `PeriodPair.isLocalDiffeomorphAt_derivWeierstrassP`: $\wp'$ is a local biholomorphism at the half
  periods.
* `PeriodPair.analyticAt_chartAtInfinity`, `PeriodPair.deriv_weierstrassP_div_derivWeierstrassP`,
  `PeriodPair.isLocalDiffeomorphAt_weierstrassP_div_derivWeierstrassP`,
  `PeriodPair.analyticOrderAt_inv_derivWeierstrassP`: near a lattice point, $(\wp/\wp', 1/\wp')$ is
  analytic with value $(0, 0)$, $\wp/\wp'$ has derivative $-1/2$ and is a local biholomorphism, and
  $1/\wp'$ has a zero of order $3$.
* `PeriodPair.inv_derivWeierstrassP_eq`: the chart-at-infinity equation
  $v = 4u^3 - g_2uv^2 - g_3v^3$ for $u = \wp/\wp'$, $v = 1/\wp'$.
* `PeriodPair.curve_nonsingular`: the affine curve $y^2 = 4x^3 - g_2x - g_3$ is nonsingular.
* `PeriodPair.isLocalDiffeomorphAt_chart`: at every $z \in \mathbb{C}$ one of the three chart
  coordinates composed with the parametrization is a local biholomorphism at $z$.

## References

* J. S. Milne, *Elliptic Curves*, 2nd ed., World Scientific, 2021; author's version at
  <https://jmilne.org/math/Books/EC2.pdf>, Chapter III, §3, Proposition 3.7 and its proof, p. 95.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Manifold

/-- **An analytic function with nonzero derivative is a local biholomorphism.** If
$f : \mathbb{C} \to \mathbb{C}$ is analytic at $z$ and $f'(z) \ne 0$, then $f$ is a local
diffeomorphism of class $C^\omega$ (a local biholomorphism) at $z$ for the model `𝓘(ℂ)`. -/
theorem Complex.isLocalDiffeomorphAt_of_analyticAt {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hf' : deriv f z ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω f z := by
  obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1
    (hf.eventually_analyticAt.and (hf.deriv.continuousAt.eventually_ne hf'))
  set e := (hf.hasStrictDerivAt.hasStrictFDerivAt_equiv hf').toOpenPartialHomeomorph f
  set e' := e.restrOpen U hUo
  have hsrc : e'.source ⊆ U := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact Set.inter_subset_right
  have hcoe : (e' : ℂ → ℂ) = f := by
    simp [e', e, OpenPartialHomeomorph.coe_restrOpen]
  have h1 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e'.toPartialEquiv e'.toPartialEquiv.source := by
    rw [contMDiffOn_iff_contDiffOn]
    refine DifferentiableOn.contDiffOn (fun w hw ↦ ?_) e'.open_source
    have : (e'.toPartialEquiv : ℂ → ℂ) = f := hcoe
    rw [this]
    exact (hU (hsrc hw)).1.differentiableAt.differentiableWithinAt
  have h2 : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e'.toPartialEquiv.invFun e'.toPartialEquiv.target := by
    rw [contMDiffOn_iff_contDiffOn]
    refine DifferentiableOn.contDiffOn (fun a ha ↦ ?_) e'.open_target
    have hs : e'.symm a ∈ e'.source := e'.map_target ha
    have hd : HasDerivAt e' (deriv f (e'.symm a)) (e'.symm a) := by
      rw [hcoe]
      exact (hU (hsrc hs)).1.differentiableAt.hasDerivAt
    exact (e'.hasDerivAt_symm ha (hU (hsrc hs)).2 hd).differentiableAt.differentiableWithinAt
  have hz : z ∈ e'.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact ⟨HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _, hzU⟩
  have key := (PartialDiffeomorph.mk e'.toPartialEquiv e'.open_source e'.open_target h1
    h2).isLocalDiffeomorphAt _ _ _ hz
  convert key using 1
  exact hcoe.symm

namespace PeriodPair

variable (L : PeriodPair)

/-- **The affine part of the Weierstrass parametrization is holomorphic.** For a period pair $L$
with lattice $\Lambda$ and $z \notin \Lambda$, the map $w \mapsto (\wp(w), \wp'(w))$ from
$\mathbb{C}$ to $\mathbb{C}^2$ is analytic at $z$.

Source: Milne, *Elliptic Curves*, 2nd ed., Chapter III, §3, proof of Proposition 3.7, p. 95
(the map is holomorphic on the complement of the lattice). -/
theorem analyticAt_weierstrassP_prod {z : ℂ} (hz : z ∉ L.lattice) :
    AnalyticAt ℂ (fun w ↦ (L.weierstrassP w, L.derivWeierstrassP w)) z :=
  (L.analyticOnNhd_weierstrassP z hz).prod (L.analyticOnNhd_derivWeierstrassP z hz)

/-- The Weierstrass function $\wp$ has derivative $\wp'(z)$ at every $z \notin \Lambda$. -/
theorem hasDerivAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := (L.analyticOnNhd_weierstrassP z hz).differentiableAt.hasDerivAt
  rwa [L.deriv_weierstrassP] at this

private theorem derivWeierstrassP_mul_deriv {z : ℂ} (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - (12 * L.weierstrassP z ^ 2 - L.g₂)) = 0 := by
  have hp := L.hasDerivAt_weierstrassP hz
  have hq : HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
    (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt.hasDerivAt
  have hF := (hq.pow 2).sub ((((hp.pow 3).const_mul 4).sub (hp.const_mul L.g₂)).sub_const L.g₃)
  have h0 : HasDerivAt (fun w ↦ L.derivWeierstrassP w ^ 2 -
      (4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃)) 0 z := by
    refine (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with w hw
    simp [L.derivWeierstrassP_sq w hw]
  have := hF.unique h0
  norm_num at this
  linear_combination this

/-- **The second derivative of $\wp$.** For a period pair $L$ with lattice $\Lambda$ and
invariant $g_2$, $\wp''(z) = 6\wp(z)^2 - g_2/2$ for every $z \notin \Lambda$.

This is the derivative of the differential equation $\wp'^2 = 4\wp^3 - g_2\wp - g_3$, divided by
$2\wp'$ where $\wp' \ne 0$, and extended by continuity to the half periods. -/
theorem deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  by_cases hd : L.derivWeierstrassP z ≠ 0
  · linear_combination (mul_eq_zero.1 (L.derivWeierstrassP_mul_deriv hz)).resolve_left hd / 2
  push Not at hd
  have h2 := (L.derivWeierstrassP_eq_zero_iff hz).1 hd
  set G : ℂ → ℂ := fun w ↦ deriv L.derivWeierstrassP w - (6 * L.weierstrassP w ^ 2 - L.g₂ / 2)
  have hGc : ContinuousAt G z :=
    (L.analyticOnNhd_derivWeierstrassP z hz).deriv.continuousAt.sub
      ((((L.analyticOnNhd_weierstrassP z hz).continuousAt.pow 2).const_mul 6).sub
        continuousAt_const)
  have ht : Tendsto (fun w ↦ 2 * (w - z)) (𝓝 z) (𝓝 0) := by
    have : Continuous (fun w : ℂ ↦ 2 * (w - z)) := by fun_prop
    simpa using this.tendsto z
  have hev : ∀ᶠ w in 𝓝[≠] z, G w = 0 := by
    filter_upwards [nhdsWithin_le_nhds (L.isClosed_lattice.isOpen_compl.mem_nhds hz),
      self_mem_nhdsWithin,
      nhdsWithin_le_nhds (ht.eventually (L.compl_lattice_sdiff_singleton_mem_nhds 0))]
      with w hw hwz hw2
    have hdw : L.derivWeierstrassP w ≠ 0 := by
      intro h0
      have h2w := (L.derivWeierstrassP_eq_zero_iff hw).1 h0
      apply hw2
      refine ⟨by rw [mul_sub]; exact sub_mem h2w h2, ?_⟩
      have : w - z ≠ 0 := sub_ne_zero.2 hwz
      simpa using this
    have := (mul_eq_zero.1 (L.derivWeierstrassP_mul_deriv hw)).resolve_left hdw
    simp only [G]
    linear_combination this / 2
  have hlim : Tendsto G (𝓝[≠] z) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun w hw ↦ hw.symm)
  have := tendsto_nhds_unique (hGc.tendsto.mono_left nhdsWithin_le_nhds) hlim
  simp only [G] at this
  linear_combination this

/-- **The affine Weierstrass curve of a lattice is nonsingular.** For a period pair $L$ with
invariants $g_2, g_3$ and a point $(x, y)$ with $y^2 = 4x^3 - g_2x - g_3$, the partial derivatives
$F_y = 2y$ and $F_x = g_2 - 12x^2$ of $F(x, y) = y^2 - (4x^3 - g_2x - g_3)$ do not both vanish; the
conclusion is stated with $-F_x = 12x^2 - g_2$. The implicit function theorem then gives $y$ as a
local coordinate when $y = 0$, and $x$ otherwise; that chart statement is not proved here.

Source: Milne, *Elliptic Curves*, 2nd ed., Chapter III, §3, Lemma 3.6 and the proof of
Proposition 3.7, p. 95. -/
theorem curve_nonsingular {x y : ℂ} (h : y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃) :
    y ≠ 0 ∨ 12 * x ^ 2 - L.g₂ ≠ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨hy, hx⟩ := hc
  apply L.discriminant_ne_zero
  have hg2 : L.g₂ = 12 * x ^ 2 := by linear_combination -hx
  have hg3 : L.g₃ = -8 * x ^ 3 := by
    rw [hy] at h
    linear_combination h - x * hg2
  rw [hg2, hg3]
  ring

/-- **$\wp''$ does not vanish at the half periods.** For a period pair $L$ with lattice $\Lambda$
and $z \notin \Lambda$ with $2z \in \Lambda$, $\wp''(z) \ne 0$.

The proof: $\wp'(z) = 0$, so $(\wp(z), 0)$ lies on the curve $y^2 = 4x^3 - g_2x - g_3$, and
`PeriodPair.curve_nonsingular` gives $12\wp(z)^2 - g_2 \ne 0$, that is,
$\wp''(z) = 6\wp(z)^2 - g_2/2 \ne 0$. -/
theorem deriv_derivWeierstrassP_ne_zero {z : ℂ} (hz : z ∉ L.lattice) (h2 : 2 * z ∈ L.lattice) :
    deriv L.derivWeierstrassP z ≠ 0 := by
  rw [L.deriv_derivWeierstrassP hz]
  intro h
  have h0 : L.derivWeierstrassP z = 0 := (L.derivWeierstrassP_eq_zero_iff hz).2 h2
  have hc := L.derivWeierstrassP_sq z hz
  rw [h0] at hc
  rcases L.curve_nonsingular (x := L.weierstrassP z) (y := 0) (by linear_combination hc) with
    hy | hx
  · exact hy rfl
  · exact hx (by linear_combination 2 * h)

/-- **$\wp$ is a local biholomorphism away from the lattice and the half periods.** For a period
pair $L$ with lattice $\Lambda$ and $z \notin \Lambda$ with $\wp'(z) \ne 0$ (equivalently
$2z \notin \Lambda$, by `PeriodPair.derivWeierstrassP_eq_zero_iff`), $\wp$ is a local
diffeomorphism of class $C^\omega$ at $z$ for the model `𝓘(ℂ)`.

This is the part of Milne's Proposition 3.7 at the points of $E_L(\mathbb{C})$ with $y \ne 0$,
where $x$ is a local coordinate. Source: Milne, *Elliptic Curves*, 2nd ed., Chapter III, §3,
proof of Proposition 3.7, p. 95. -/
theorem isLocalDiffeomorphAt_weierstrassP {z : ℂ} (hz : z ∉ L.lattice)
    (hd : L.derivWeierstrassP z ≠ 0) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω L.weierstrassP z :=
  Complex.isLocalDiffeomorphAt_of_analyticAt (L.analyticOnNhd_weierstrassP z hz)
    (by rwa [L.deriv_weierstrassP])

/-- **$\wp'$ is a local biholomorphism at the half periods.** For a period pair $L$ with lattice
$\Lambda$ and $z \notin \Lambda$ with $2z \in \Lambda$, $\wp'$ is a local diffeomorphism of class
$C^\omega$ at $z$ for the model `𝓘(ℂ)`.

This is the part of Milne's Proposition 3.7 at the three points of $E_L(\mathbb{C})$ with $y = 0$,
where $y$ is a local coordinate. Source: Milne, *Elliptic Curves*, 2nd ed., Chapter III, §3,
Proposition 3.7, p. 95 (the geometric result), with Lemma 3.6 for the distinct roots
$\wp(z)$ at the half periods. -/
theorem isLocalDiffeomorphAt_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice)
    (h2 : 2 * z ∈ L.lattice) : IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω L.derivWeierstrassP z :=
  Complex.isLocalDiffeomorphAt_of_analyticAt (L.analyticOnNhd_derivWeierstrassP z hz)
    (L.deriv_derivWeierstrassP_ne_zero hz h2)

private theorem weierstrassP_div_eq (l : L.lattice) (z : ℂ) :
    L.weierstrassP z / L.derivWeierstrassP z =
      ((z - l) ^ 3 * (L.weierstrassPExcept l z - 1 / (l : ℂ) ^ 2) + (z - l)) /
        ((z - l) ^ 3 * L.derivWeierstrassPExcept l z - 2) := by
  by_cases hz : z = l
  · subst hz
    simp [L.weierstrassP_coe, L.derivWeierstrassP_coe]
  have hz' : z - l ≠ 0 := sub_ne_zero.2 hz
  have ht : (z - l) ^ 3 ≠ 0 := pow_ne_zero _ hz'
  have e1 : L.weierstrassP z =
      ((z - l) ^ 3 * (L.weierstrassPExcept l z - 1 / (l : ℂ) ^ 2) + (z - l)) / (z - l) ^ 3 := by
    rw [eq_div_iff ht, ← L.weierstrassPExcept_add l z]
    field_simp
    ring
  have e2 : L.derivWeierstrassP z =
      ((z - l) ^ 3 * L.derivWeierstrassPExcept l z - 2) / (z - l) ^ 3 := by
    rw [eq_div_iff ht, ← L.derivWeierstrassPExcept_sub l z]
    field_simp
  rw [e1, e2, div_div_div_cancel_right₀ ht]

private theorem inv_derivWeierstrassP_eq' (l : L.lattice) (z : ℂ) :
    (L.derivWeierstrassP z)⁻¹ =
      (z - l) ^ 3 / ((z - l) ^ 3 * L.derivWeierstrassPExcept l z - 2) := by
  by_cases hz : z = l
  · subst hz
    simp [L.derivWeierstrassP_coe]
  have hz' : z - l ≠ 0 := sub_ne_zero.2 hz
  have ht : (z - l) ^ 3 ≠ 0 := pow_ne_zero _ hz'
  have e2 : L.derivWeierstrassP z =
      ((z - l) ^ 3 * L.derivWeierstrassPExcept l z - 2) / (z - l) ^ 3 := by
    rw [eq_div_iff ht, ← L.derivWeierstrassPExcept_sub l z]
    field_simp
  rw [e2, inv_div]

/-- **The chart at infinity is holomorphic.** For a period pair $L$ with lattice $\Lambda$ and
$l \in \Lambda$, the map $z \mapsto (\wp(z)/\wp'(z), 1/\wp'(z))$ (the parametrization in the
affine chart $u = X/Y$, $v = Z/Y$ of $\mathbb{P}^2$ around $\infty = (0 : 1 : 0)$; here
$\wp(l)/\wp'(l)$ and $1/\wp'(l)$ are $0$ by Lean's conventions) is analytic at $l$ and sends $l$
to $(0, 0)$, the point at infinity.

Source: Milne, *Elliptic Curves*, 2nd ed., Chapter III, §3, Proposition 3.7, p. 95 (the geometric
result); the Laurent expansions of $\wp$ and $\wp'$ at the lattice points are those of the proof
of Chapter III, Proposition 2.6, pp. 89–90. -/
theorem analyticAt_chartAtInfinity {l : ℂ} (hl : l ∈ L.lattice) :
    AnalyticAt ℂ (fun z ↦ (L.weierstrassP z / L.derivWeierstrassP z, (L.derivWeierstrassP z)⁻¹))
      l ∧ L.weierstrassP l / L.derivWeierstrassP l = 0 ∧ (L.derivWeierstrassP l)⁻¹ = 0 := by
  lift l to L.lattice using hl
  have hA : AnalyticAt ℂ (L.weierstrassPExcept l) l := L.analyticAt_weierstrassPExcept l
  have hB : AnalyticAt ℂ (L.derivWeierstrassPExcept l) l := L.analyticAt_derivWeierstrassPExcept l
  have hD : AnalyticAt ℂ (fun z ↦ (z - l) ^ 3 * L.derivWeierstrassPExcept l z - 2) (l : ℂ) := by
    fun_prop
  have hD0 : (fun z ↦ (z - l) ^ 3 * L.derivWeierstrassPExcept l z - 2) (l : ℂ) ≠ 0 := by simp
  refine ⟨?_, by simp [L.weierstrassP_coe, L.derivWeierstrassP_coe],
    by simp [L.derivWeierstrassP_coe]⟩
  have e : (fun z ↦ (L.weierstrassP z / L.derivWeierstrassP z, (L.derivWeierstrassP z)⁻¹)) =
      fun z ↦ (((z - l) ^ 3 * (L.weierstrassPExcept l z - 1 / (l : ℂ) ^ 2) + (z - l)) /
        ((z - l) ^ 3 * L.derivWeierstrassPExcept l z - 2),
        (z - l) ^ 3 / ((z - l) ^ 3 * L.derivWeierstrassPExcept l z - 2)) :=
    funext fun z ↦ by rw [L.weierstrassP_div_eq l, L.inv_derivWeierstrassP_eq' l]
  rw [e]
  refine AnalyticAt.prod (AnalyticAt.div (by fun_prop) hD hD0) (AnalyticAt.div (by fun_prop) hD hD0)

/-- **The coordinate $x/y$ at the point at infinity.** For a period pair $L$ with lattice
$\Lambda$ and $l \in \Lambda$, the function $z \mapsto \wp(z)/\wp'(z)$ has derivative $-1/2$ at
$l$ (its value at $l$ is $0$, `PeriodPair.analyticAt_chartAtInfinity`). -/
theorem hasDerivAt_weierstrassP_div_derivWeierstrassP {l : ℂ} (hl : l ∈ L.lattice) :
    HasDerivAt (fun z ↦ L.weierstrassP z / L.derivWeierstrassP z) (-1 / 2) l := by
  lift l to L.lattice using hl
  rw [funext (L.weierstrassP_div_eq l)]
  have hA := (L.analyticAt_weierstrassPExcept l).differentiableAt.hasDerivAt
  have hB := (L.analyticAt_derivWeierstrassPExcept l).differentiableAt.hasDerivAt
  have ht : HasDerivAt (fun z : ℂ ↦ z - l) 1 l := (hasDerivAt_id _).sub_const _
  have hN := ((ht.pow 3).mul (hA.sub_const (1 / (l : ℂ) ^ 2))).add ht
  have hD := ((ht.pow 3).mul hB).sub_const 2
  convert hN.div hD (by simp) using 1
  simp
  norm_num

/-- The derivative of $z \mapsto \wp(z)/\wp'(z)$ at a lattice point is $-1/2$. -/
theorem deriv_weierstrassP_div_derivWeierstrassP {l : ℂ} (hl : l ∈ L.lattice) :
    deriv (fun z ↦ L.weierstrassP z / L.derivWeierstrassP z) l = -1 / 2 :=
  (L.hasDerivAt_weierstrassP_div_derivWeierstrassP hl).deriv

/-- **The parametrization is a local biholomorphism at the point at infinity.** For a period pair
$L$ with lattice $\Lambda$ and $l \in \Lambda$, the function $z \mapsto \wp(z)/\wp'(z)$, the
coordinate $u = X/Y$ of the parametrization near $\infty = (0 : 1 : 0)$ (its value at $l$ is $0$,
`PeriodPair.analyticAt_chartAtInfinity`), is a local diffeomorphism of class $C^\omega$ at $l$ for
the model `𝓘(ℂ)`.

This is the part of Milne's Proposition 3.7 at the point at infinity of $E_L(\mathbb{C})$, where
$x/y$ is a local coordinate. Source: Milne, *Elliptic Curves*, 2nd ed., Chapter III, §3,
Proposition 3.7, p. 95 (the geometric result); the derivative $-1/2$ comes from the Laurent
expansions in the proof of Chapter III, Proposition 2.6, pp. 89–90. -/
theorem isLocalDiffeomorphAt_weierstrassP_div_derivWeierstrassP {l : ℂ} (hl : l ∈ L.lattice) :
    IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun z ↦ L.weierstrassP z / L.derivWeierstrassP z) l :=
  Complex.isLocalDiffeomorphAt_of_analyticAt
    (analyticAt_fst.comp (L.analyticAt_chartAtInfinity hl).1)
    (by rw [L.deriv_weierstrassP_div_derivWeierstrassP hl]; norm_num)

/-- **$1/\wp'$ has a zero of order $3$ at the lattice points.** For a period pair $L$ with lattice
$\Lambda$ and $l \in \Lambda$, the function $z \mapsto 1/\wp'(z)$ (with value $0$ at $l$), the
coordinate $v = Z/Y$ of the parametrization near $\infty$, is analytic at $l$ with a zero of
order exactly $3$ there. -/
theorem analyticOrderAt_inv_derivWeierstrassP {l : ℂ} (hl : l ∈ L.lattice) :
    analyticOrderAt (fun z ↦ (L.derivWeierstrassP z)⁻¹) l = 3 := by
  have han : AnalyticAt ℂ (fun z ↦ (L.derivWeierstrassP z)⁻¹) l :=
    analyticAt_snd.comp (L.analyticAt_chartAtInfinity hl).1
  lift l to L.lattice using hl
  rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, han.analyticOrderAt_eq_natCast]
  refine ⟨fun z ↦ ((z - l) ^ 3 * L.derivWeierstrassPExcept l z - 2)⁻¹, ?_, by simp, ?_⟩
  · have hB : AnalyticAt ℂ (L.derivWeierstrassPExcept l) l :=
      L.analyticAt_derivWeierstrassPExcept l
    exact AnalyticAt.inv (by fun_prop) (by simp)
  · refine Eventually.of_forall fun z ↦ ?_
    rw [L.inv_derivWeierstrassP_eq' l z, smul_eq_mul, div_eq_mul_inv]

/-- **The parametrization satisfies the equation of the chart at infinity.** For a period pair
$L$ with invariants $g_2, g_3$ and every $z \in \mathbb{C}$, $u = \wp(z)/\wp'(z)$ and
$v = 1/\wp'(z)$ satisfy $v = 4u^3 - g_2uv^2 - g_3v^3$, the equation of $E_L$ in the affine chart
$u = X/Y$, $v = Z/Y$ (both sides are $0$ where $\wp'(z) = 0$, by Lean's conventions). -/
theorem inv_derivWeierstrassP_eq (z : ℂ) :
    (L.derivWeierstrassP z)⁻¹ =
      4 * (L.weierstrassP z / L.derivWeierstrassP z) ^ 3 -
        L.g₂ * (L.weierstrassP z / L.derivWeierstrassP z) * (L.derivWeierstrassP z)⁻¹ ^ 2 -
        L.g₃ * (L.derivWeierstrassP z)⁻¹ ^ 3 := by
  by_cases hd : L.derivWeierstrassP z = 0
  · simp [hd]
  have hz : z ∉ L.lattice := fun h ↦ hd (L.derivWeierstrassP_coe ⟨z, h⟩)
  have hc := L.derivWeierstrassP_sq z hz
  field_simp
  linear_combination hc

/-- **The Weierstrass parametrization is locally biholomorphic in the charts of $E_L$.** Let $L$
be a period pair with lattice $\Lambda$, Weierstrass function $\wp$ and derivative $\wp'$. For
every $z \in \mathbb{C}$ exactly one of the following holds, and in each case the indicated chart
coordinate of $E_L(\mathbb{C})$ composed with the parametrization is a local diffeomorphism of
class $C^\omega$ at $z$ for the model `𝓘(ℂ)`:
* $z \notin \Lambda$ and $\wp'(z) \ne 0$ (the image is an affine point with $y \ne 0$, where $x$
  is a chart): $\wp$ is a local biholomorphism at $z$;
* $z \notin \Lambda$ and $\wp'(z) = 0$ (the image is an affine point with $y = 0$, where $y$ is a
  chart): $\wp'$ is a local biholomorphism at $z$;
* $z \in \Lambda$ (the image is the point at infinity, where $x/y$ is a chart): $\wp/\wp'$ is a
  local biholomorphism at $z$.

This is the local content of Milne's Proposition 3.7 on $\mathbb{C}$ (before passing to the
quotient $\mathbb{C}/\Lambda$); the statement that the induced bijection
$\mathbb{C}/\Lambda \to E_L(\mathbb{C})$ is an isomorphism of Riemann surfaces is not stated,
since Mathlib has no complex-manifold structures on these spaces. Source: Milne, *Elliptic
Curves*, 2nd ed., Chapter III, §3, Proposition 3.7 and its proof, p. 95. -/
theorem isLocalDiffeomorphAt_chart (z : ℂ) :
    (z ∉ L.lattice ∧ L.derivWeierstrassP z ≠ 0 ∧
        IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω L.weierstrassP z) ∨
      (z ∉ L.lattice ∧ L.derivWeierstrassP z = 0 ∧
        IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω L.derivWeierstrassP z) ∨
      (z ∈ L.lattice ∧
        IsLocalDiffeomorphAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w ↦ L.weierstrassP w / L.derivWeierstrassP w) z) := by
  by_cases hz : z ∈ L.lattice
  · exact Or.inr (Or.inr ⟨hz, L.isLocalDiffeomorphAt_weierstrassP_div_derivWeierstrassP hz⟩)
  by_cases hd : L.derivWeierstrassP z = 0
  · exact Or.inr (Or.inl ⟨hz, hd, L.isLocalDiffeomorphAt_derivWeierstrassP hz
      ((L.derivWeierstrassP_eq_zero_iff hz).1 hd)⟩)
  · exact Or.inl ⟨hz, hd, L.isLocalDiffeomorphAt_weierstrassP hz hd⟩

end PeriodPair
