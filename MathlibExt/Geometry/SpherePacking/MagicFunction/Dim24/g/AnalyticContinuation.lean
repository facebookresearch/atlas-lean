/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/MagicFunction/g/CohnElkies/AnotherIntegral/A/IntegralLemmas.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) 2025 Auguste Poiroux. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Auguste Poiroux, Chris Birkbeck

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.MagicFunction.Dim8.g.IntegralLemmas
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Analytic continuation on a right half-plane with finitely many points removed

The "another integral" representations of the radial profiles `a₂₄'` and `b₂₄'` of Cohn, Kumar,
Miller, Radchenko and Viazovska [CKMRV, (2.10) and p. 10] are first proved for `u > 4`, where the
Laplace representations (2.7) and (3.5) converge, and then extended to every `u > 0` with
`u ∉ {2, 4}` by analytic continuation. This file provides the continuation step: both sides
extend to analytic functions on the right half-plane with the finite set `{2, 4}` removed, which
is connected, so agreement on the ray `(4, ∞)` gives agreement everywhere.

## Main definitions

* `rightHalfPlaneMinus S`: the right half-plane `{u : ℂ | 0 < re u}` with the real points of a
  set `S ⊆ ℝ` removed.

## Main statements

* `rightHalfPlaneMinus_isPreconnected`: removing countably many points keeps it connected.
* `analytic_continuation_of_gt`: an identity between a real function with an analytic extension
  and the restriction of an analytic function, valid on a ray `(c, ∞)`, holds on all of
  `(0, ∞) \ S` for a finite set `S`.
* `analyticOnNhd_const_mul_sinSq_mul`: `u ↦ c sin²(πu/2) F(u)` is analytic wherever `F` is.

## References

* [CKMRV] H. Cohn, A. Kumar, S. D. Miller, D. Radchenko, M. Viazovska, *The sphere packing
  problem in dimension 24*, Ann. of Math. 185 (2017), arXiv:1603.06518, Sections 2 and 3.
-/

open Complex (rightHalfPlane)

namespace MathlibExt.Geometry.SpherePacking.Dim24

open Complex Filter Topology Real

noncomputable section

/-- For a set $S \subseteq \mathbb{R}$, the right half-plane
$\{u \in \mathbb{C} : \operatorname{Re} u > 0\}$
with the points of $S$, viewed in $\mathbb{C}$, removed. -/
@[expose] public def rightHalfPlaneMinus (S : Set ℝ) : Set ℂ :=
  rightHalfPlane \ ((↑) '' S)

/-- A positive real number outside `S` lies in `rightHalfPlaneMinus S`. -/
private lemma ofReal_mem_rightHalfPlaneMinus {S : Set ℝ} {u : ℝ} (hu : 0 < u) (huS : u ∉ S) :
    (u : ℂ) ∈ rightHalfPlaneMinus S := by
  refine ⟨by simpa [rightHalfPlane] using hu, ?_⟩
  rintro ⟨s, hs, hsu⟩
  exact huS (by simpa [Complex.ofReal_inj.1 hsu] using hs)

/-- For every $S \subseteq \mathbb{R}$, `rightHalfPlaneMinus S` is a subset of the right half-plane
$\{u \in \mathbb{C} : \operatorname{Re} u > 0\}$. -/
public lemma rightHalfPlaneMinus_subset (S : Set ℝ) : rightHalfPlaneMinus S ⊆ rightHalfPlane :=
  Set.sdiff_subset

/-- A homeomorphism `(Ioi 0) × ℝ ≃ₜ {u : ℂ // 0 < u.re}` sending `(x, y)` to `x + yi`. -/
private noncomputable def rightHalfPlaneProdHomeomorph₂₄ :
    (Set.Ioi (0 : ℝ) × ℝ) ≃ₜ {u : ℂ // 0 < u.re} where
  toEquiv :=
    { toFun := fun p =>
        ⟨(p.1 : ℝ) + p.2 * Complex.I, by have hp : (0 : ℝ) < (p.1 : ℝ) := p.1.2; simpa using hp⟩
      invFun := fun z => (⟨z.1.re, z.2⟩, z.1.im)
      left_inv := by rintro ⟨x, y⟩; ext <;> simp
      right_inv := by rintro ⟨z, hz⟩; exact Subtype.ext (by simp [Complex.re_add_im]) }
  continuous_toFun :=
    (show Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => (p.1 : ℝ) + p.2 * Complex.I) by
      fun_prop).subtype_mk fun p => by have hp : (0 : ℝ) < (p.1 : ℝ) := p.1.2; simpa using hp
  continuous_invFun := by fun_prop

/-- A homeomorphism `ℂ ≃ₜ {u : ℂ // 0 < u.re}` obtained by exponentiating the real part. -/
private noncomputable def rightHalfPlaneHomeomorph₂₄ : ℂ ≃ₜ {u : ℂ // 0 < u.re} :=
  (Complex.equivRealProdCLM.toHomeomorph.trans
    ((Real.expOrderIso.toHomeomorph).prodCongr (Homeomorph.refl ℝ))).trans
    rightHalfPlaneProdHomeomorph₂₄

/-- For a countable set $S \subseteq \mathbb{R}$, the right half-plane
$\{u \in \mathbb{C} : \operatorname{Re} u > 0\}$ with the points of $S$ removed
(`rightHalfPlaneMinus S`) is preconnected. -/
public lemma rightHalfPlaneMinus_isPreconnected {S : Set ℝ} (hS : S.Countable) :
    IsPreconnected (rightHalfPlaneMinus S) := by
  let h := rightHalfPlaneHomeomorph₂₄
  let g : ℂ → ℂ := fun x => ((h x : {u : ℂ // 0 < u.re}) : ℂ)
  have hg_inj : Function.Injective g := fun x y hxy => h.injective (Subtype.ext hxy)
  let A : Set ℂ := g ⁻¹' ((↑) '' S)
  have hA : A.Countable := (hS.image _).preimage hg_inj
  have hconn : IsConnected Aᶜ :=
    hA.isConnected_compl_of_one_lt_rank (rank_real_complex ▸ Nat.one_lt_ofNat)
  have himage : g '' Aᶜ = rightHalfPlaneMinus S := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa [rightHalfPlane] using (h x).2, hx⟩
    · rintro ⟨hu, hS'⟩
      have hu' : 0 < u.re := by simpa [rightHalfPlane] using hu
      refine ⟨h.symm ⟨u, hu'⟩, ?_, by simp [g]⟩
      simpa [A, g] using hS'
  rw [← himage]
  exact hconn.isPreconnected.image g (continuous_subtype_val.comp h.continuous).continuousOn

/-- **Analytic continuation from a ray.** Let $c \in \mathbb{R}$, let $S \subseteq \mathbb{R}$ be
finite, and let $U$ be the right half-plane $\{u \in \mathbb{C} : \operatorname{Re} u > 0\}$
with the points of $S$ removed. Let $v, g : \mathbb{R} \to \mathbb{C}$ and
$G : \mathbb{C} \to \mathbb{C}$
(`value`, `rhsR`, `rhsC`). Suppose some $f : \mathbb{C} \to \mathbb{C}$ analytic at every point of
$U$ satisfies $f(u) = v(u)$ for all real $u > 0$ with $u \notin S$; that $G$ is analytic at every
point of $U$ with $G(u) = g(u)$ for all real $u > 0$ with $u \notin S$; and that $v(r) = g(r)$ for
all real $r > c$ with $r \notin S$. Then $v(u) = g(u)$ for every real $u > 0$ with
$u \notin S$. -/
public theorem analytic_continuation_of_gt (c : ℝ) (S : Set ℝ) (hS : S.Finite)
    {value : ℝ → ℂ} {rhsC : ℂ → ℂ} {rhsR : ℝ → ℂ}
    (h_extension : ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (rightHalfPlaneMinus S) ∧
      ∀ u : ℝ, 0 < u → u ∉ S → f (u : ℂ) = value u)
    (h_rhs_analytic : AnalyticOnNhd ℂ rhsC (rightHalfPlaneMinus S))
    (h_rhs_ofReal : ∀ u : ℝ, 0 < u → u ∉ S → rhsC (u : ℂ) = rhsR u)
    (h_gt : ∀ r : ℝ, c < r → r ∉ S → value r = rhsR r)
    {u : ℝ} (hu : 0 < u) (huS : u ∉ S) :
    value u = rhsR u := by
  rcases h_extension with ⟨f, hf_analytic, hf_ofReal⟩
  have hgood : ∀ r : ℝ, max c 0 < r → r ∉ S → f (r : ℂ) = rhsC (r : ℂ) := fun r hr hrS => by
    have hc : c < r := lt_of_le_of_lt (le_max_left _ _) hr
    have h0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
    rw [hf_ofReal r h0 hrS, h_gt r hc hrS, h_rhs_ofReal r h0 hrS]
  obtain ⟨x0, hx0, hx0S⟩ := ((Set.Ioi_infinite (max c 0)).sdiff hS).nonempty
  have hx0' : max c 0 < x0 := hx0
  have hx0pos : 0 < x0 := lt_of_le_of_lt (le_max_right _ _) hx0'
  have hFreq : ∃ᶠ z in 𝓝[≠] (x0 : ℂ), f z = rhsC z := Filter.frequently_iff.2 <| by
    intro U hU
    obtain ⟨V, hVnhds, hVsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
    obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.1 hVnhds
    obtain ⟨r, hr, hrS⟩ := ((Set.Ioo_infinite (by linarith : x0 < x0 + ε)).sdiff hS).nonempty
    have hr' : x0 < r ∧ r < x0 + ε := hr
    refine ⟨(r : ℂ), hVsub ⟨hball ?_, ?_⟩, hgood r (by linarith) hrS⟩
    · rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    · simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using (ne_of_gt hr'.1)
  have hEqOn : Set.EqOn f rhsC (rightHalfPlaneMinus S) :=
    AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf_analytic h_rhs_analytic
      (rightHalfPlaneMinus_isPreconnected hS.countable)
      (ofReal_mem_rightHalfPlaneMinus hx0pos hx0S) hFreq
  exact (hf_ofReal u hu huS).symm.trans
    ((hEqOn (ofReal_mem_rightHalfPlaneMinus hu huS)).trans (h_rhs_ofReal u hu huS))

/-- For $c \in \mathbb{C}$, a set $s \subseteq \mathbb{C}$ and a function
$F : \mathbb{C} \to \mathbb{C}$
analytic at every point of $s$, the function $u \mapsto c \sin^2(\pi u/2)\, F(u)$ is analytic at
every point of $s$. -/
public lemma analyticOnNhd_const_mul_sinSq_mul (c : ℂ) {s : Set ℂ} {inner : ℂ → ℂ}
    (hinner : AnalyticOnNhd ℂ inner s) :
    AnalyticOnNhd ℂ (fun u : ℂ => c * (Complex.sin ((π : ℂ) * u / 2)) ^ (2 : ℕ) * inner u) s := by
  have hsin : AnalyticOnNhd ℂ (fun u : ℂ => Complex.sin ((π : ℂ) * u / 2)) s := by
    simpa [Function.comp_def] using
      ((by simpa using (analyticOnNhd_sin (s := (Set.univ : Set ℂ)))) :
        AnalyticOnNhd ℂ (fun z : ℂ => Complex.sin z) (Set.univ : Set ℂ)).comp
      (AnalyticOnNhd.div_const (analyticOnNhd_const.mul analyticOnNhd_id) :
        AnalyticOnNhd ℂ (fun u : ℂ => (π : ℂ) * u / 2) s) (by intro _ _; simp)
  exact (analyticOnNhd_const.mul (hsin.pow 2)).mul hinner

end

end MathlibExt.Geometry.SpherePacking.Dim24
