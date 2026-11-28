/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariantHomothety
public import MathlibExt.Analysis.SpecialFunctions.Elliptic.HomothetyClasses
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The $j$-invariant determines the homothety class

For period pairs `L`, `L'`, equal $j$-invariants `L.jInvariant = L'.jInvariant` imply that the
lattices are homothetic (`PeriodPair.isHomothetic_of_jInvariant_eq`); for $\tau, \tau'$ in the upper
half-plane, equal $j$-invariants of $(1, \tau)$ and $(1, \tau')$ imply $\tau' = \gamma\tau$ for some
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$ (`PeriodPair.exists_eq_smul_of_jInvariant_ofTau_eq`). These
are the converse directions of Sutherland's Theorem 15.5 and Lemma 15.9.

## Main results

* `PeriodPair.lattice_eq_of_g₂_eq_of_g₃_eq`: period pairs with the same invariants $g_2$ and
  $g_3$ have the same lattice.
* `PeriodPair.discriminant_ne_zero`: $g_2^3 - 27 g_3^2 \ne 0$ for every period pair.
* `PeriodPair.exists_g₂_eq_g₃_eq_of_jInvariant_eq`: equal $j$-invariants give
  $g_2(L') = \mu^4 g_2(L)$ and $g_3(L') = \mu^6 g_3(L)$ for some $\mu \ne 0$.
* `PeriodPair.isHomothetic_of_jInvariant_eq` and
  `PeriodPair.exists_eq_smul_of_jInvariant_ofTau_eq`: the two converses.
* `PeriodPair.jInvariant_eq_iff_isHomothetic` and `PeriodPair.jInvariant_ofTau_eq_iff`:
  Sutherland's Theorem 15.5 and Lemma 15.9 in full, with the forward directions of
  `MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariantHomothety`.

## Proof

Write $\wp_L(z) = z^{-2} + \varphi_L(z)$ with $\varphi_L$ analytic at $0$. Multiplying
$\wp'^2 = 4\wp^3 - g_2\wp - g_3$ by $z^4$ shows that if $\varphi_L - \varphi_{L'}$ vanished to
exact order $m$ at $0$, its leading coefficient would be killed by $-4m - 12 \ne 0$; so
$\varphi_L = \varphi_{L'}$ near $0$ when $(g_2, g_3)$ agree. The identity theorem on the connected
complement of the countable set $\Lambda \cup \Lambda'$ then gives $\wp_L = \wp_{L'}$ there, and the
poles of order $2$ of $\wp$ (`PeriodPair.order_weierstrassP`) recover the lattices. The same
uniqueness argument, applied to $z^{-2}$ when $g_2 = g_3 = 0$ and to
$k^2 / \sin^2(kz) - k^2/3$ (whose poles lie on the line $\pi k^{-1} \mathbb{Z}$) when
$g_2 = 4k^4/3$ and $g_3 = 8k^6/27$, shows that the discriminant cannot vanish. The rest is the
algebra of Sutherland's Theorem 13.13 and the scaling of `PeriodPair.lattice_scale`.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 15, Theorem 15.5 and its proof (p. 4) and Lemma 15.9 (p. 6); Lecture 14, Theorem 14.28
(p. 11), Theorem 14.29 (p. 12) and Lemma 14.33 (p. 14); Lecture 13, Theorem 13.13 (p. 5).
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped Pointwise UpperHalfPlane MatrixGroups

namespace PeriodPair

/-- Uniqueness of the regular part of a solution of the Weierstrass equation: if `φ` and `ψ` are
analytic at `0` and both `z⁻² + φ` and `z⁻² + ψ` satisfy `f'² = 4 f³ - a f - b` near `0`, then
`φ = ψ` near `0`. -/
private theorem eventuallyEq_of_laurent_ode {a b : ℂ} {φ ψ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ 0) (hψ : AnalyticAt ℂ ψ 0)
    (eφ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (deriv φ z - 2 / z ^ 3) ^ 2 =
      4 * (φ z + 1 / z ^ 2) ^ 3 - a * (φ z + 1 / z ^ 2) - b)
    (eψ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (deriv ψ z - 2 / z ^ 3) ^ 2 =
      4 * (ψ z + 1 / z ^ 2) ^ 3 - a * (ψ z + 1 / z ^ 2) - b) :
    φ =ᶠ[𝓝 0] ψ := by
  by_contra hne
  have hd : AnalyticAt ℂ (φ - ψ) 0 := hφ.sub hψ
  have htop : analyticOrderAt (φ - ψ) 0 ≠ ⊤ := by
    intro h
    apply hne
    filter_upwards [analyticOrderAt_eq_top.mp h] with z hz
    simpa [sub_eq_zero] using hz
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp htop
  obtain ⟨u, hu, hu0, hdu⟩ := hd.analyticOrderAt_eq_natCast.mp hm.symm
  set B : ℂ → ℂ := fun z ↦ ((m : ℂ) * u z + z * deriv u z) *
      (z ^ 3 * (deriv φ z + deriv ψ z) - 4) -
    u z * (4 * ((z ^ 2 * φ z + 1) ^ 2 + (z ^ 2 * φ z + 1) * (z ^ 2 * ψ z + 1) +
      (z ^ 2 * ψ z + 1) ^ 2) - a * z ^ 4) with hB
  have hBc : ContinuousAt B 0 := by
    have h1 := hu.continuousAt
    have h2 := hu.deriv.continuousAt
    have h3 := hφ.continuousAt
    have h4 := hψ.continuousAt
    have h5 := hφ.deriv.continuousAt
    have h6 := hψ.deriv.continuousAt
    simp only [hB]
    fun_prop
  have hB0 : B 0 ≠ 0 := by
    have hval : B 0 = -(4 * (m : ℂ) + 12) * u 0 := by simp only [hB]; ring
    have hm0 : ((4 * m + 12 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at hm0
    rw [hval]
    exact mul_ne_zero (neg_ne_zero.mpr hm0) hu0
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B z = 0 := by
    filter_upwards [eφ, eψ, self_mem_nhdsWithin,
      nhdsWithin_le_nhds hφ.eventually_analyticAt, nhdsWithin_le_nhds hψ.eventually_analyticAt,
      nhdsWithin_le_nhds hu.eventually_analyticAt, nhdsWithin_le_nhds hdu.eventually_nhds,
      nhdsWithin_le_nhds hdu] with z e1 e2 hz haφ haψ hau hdz hdz0
    have hz : z ≠ 0 := hz
    have hderiv : deriv φ z - deriv ψ z =
        (m : ℂ) * z ^ (m - 1) * u z + z ^ m * deriv u z := by
      rw [← deriv_sub haφ.differentiableAt haψ.differentiableAt]
      have : (φ - ψ) =ᶠ[𝓝 z] fun w ↦ w ^ m * u w := by
        filter_upwards [hdz] with w hw
        simpa using hw
      rw [this.deriv_eq]
      exact ((hasDerivAt_pow m z).mul hau.differentiableAt.hasDerivAt).deriv
    have hz1 : z * (deriv φ z - deriv ψ z) = z ^ m * ((m : ℂ) * u z + z * deriv u z) := by
      rw [hderiv]
      rcases m with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ]
        push_cast
        ring
    have hz2 : φ z - ψ z = z ^ m * u z := by simpa using hdz0
    have key : z ^ m * B z = z * (deriv φ z - deriv ψ z) *
        (z ^ 3 * (deriv φ z + deriv ψ z) - 4) - (φ z - ψ z) *
        (4 * ((z ^ 2 * φ z + 1) ^ 2 + (z ^ 2 * φ z + 1) * (z ^ 2 * ψ z + 1) +
          (z ^ 2 * ψ z + 1) ^ 2) - a * z ^ 4) := by
      rw [hz1, hz2]
      simp only [hB]
      ring
    have key2 : z * (deriv φ z - deriv ψ z) *
        (z ^ 3 * (deriv φ z + deriv ψ z) - 4) - (φ z - ψ z) *
        (4 * ((z ^ 2 * φ z + 1) ^ 2 + (z ^ 2 * φ z + 1) * (z ^ 2 * ψ z + 1) +
          (z ^ 2 * ψ z + 1) ^ 2) - a * z ^ 4) = 0 := by
      linear_combination (norm := skip) z ^ 4 * (e1 - e2)
      field_simp
      ring
    exact (mul_eq_zero.mp (key.trans key2)).resolve_left (pow_ne_zero _ hz)
  have t1 : Tendsto B (𝓝[≠] 0) (𝓝 (B 0)) := hBc.tendsto.mono_left nhdsWithin_le_nhds
  have t2 : Tendsto B (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun z hz ↦ hz.symm)
  exact hB0 (tendsto_nhds_unique t1 t2)

/-- Near any point `x`, the points other than `x` are off the lattice. -/
private theorem eventually_notMem_lattice (L : PeriodPair) (x : ℂ) :
    ∀ᶠ z in 𝓝[≠] x, z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds x)] with z hz h
  exact fun hz' ↦ h ⟨hz', hz⟩

/-- The regular part of `℘` at `0`. -/
private theorem weierstrassPExcept_zero_apply (L : PeriodPair) (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ z
  simp only [one_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, inv_zero,
    sub_zero, zero_sub] at this
  rw [this, one_div]
  ring

/-- The regular part of `℘` at `0` satisfies the hypothesis of `eventuallyEq_of_laurent_ode`. -/
private theorem weierstrassPExcept_zero_ode (L : PeriodPair) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (deriv (L.weierstrassPExcept 0) z - 2 / z ^ 3) ^ 2 =
      4 * (L.weierstrassPExcept 0 z + 1 / z ^ 2) ^ 3 -
        L.g₂ * (L.weierstrassPExcept 0 z + 1 / z ^ 2) - L.g₃ := by
  filter_upwards [L.eventually_notMem_lattice 0] with z hz
  have h1 : deriv (L.weierstrassPExcept 0) z = L.derivWeierstrassP z + 2 / z ^ 3 := by
    rw [L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 (fun h ↦ hz h.1)]
    simpa using L.derivWeierstrassPExcept_def ⟨0, L.lattice.zero_mem⟩ z
  rw [h1, L.weierstrassPExcept_zero_apply, add_sub_cancel_right, sub_add_cancel]
  exact L.derivWeierstrassP_sq z hz

/-- A lattice is countable. -/
private theorem countable_lattice (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have : Countable L.lattice := Countable.of_equiv _ L.latticeEquivProd.toEquiv.symm
  exact Set.countable_coe_iff.mp this

/-- If `f` is analytic off a countable set `S ⊇ Λ` and agrees with `℘` on a punctured
neighbourhood of `0`, then `f` agrees with `℘` off `S`, so a point near which `S` is discrete and
at which `f` is analytic is not a lattice point. -/
private theorem notMem_lattice_of_eqOn {L : PeriodPair} {S : Set ℂ} {f : ℂ → ℂ}
    (hS : Set.Countable S) (hLS : (L.lattice : Set ℂ) ⊆ S) (hf : AnalyticOnNhd ℂ f Sᶜ)
    (h0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ S ∧ f z = L.weierstrassP z)
    {x : ℂ} (hx : AnalyticAt ℂ f x) (hxS : ∀ᶠ z in 𝓝[≠] x, z ∉ S) : x ∉ L.lattice := by
  intro hxL
  have hpc : IsPreconnected Sᶜ :=
    (hS.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hP : AnalyticOnNhd ℂ L.weierstrassP Sᶜ :=
    L.analyticOnNhd_weierstrassP.mono (Set.compl_subset_compl.mpr hLS)
  obtain ⟨y, ⟨hyS, -⟩, hy0, hyev⟩ :=
    (h0.and (eventually_mem_nhdsWithin.and (eventually_eventually_nhdsWithin.mpr h0))).exists
  have hyev' : ∀ᶠ z in 𝓝 y, z ∉ S ∧ f z = L.weierstrassP z := by
    rwa [isOpen_compl_singleton.nhdsWithin_eq hy0] at hyev
  have heq : Set.EqOn f L.weierstrassP Sᶜ :=
    hf.eqOn_of_preconnected_of_frequently_eq hP hpc hyS
      (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hyev'.mono fun z hz ↦ hz.2)).frequently
  have hord : meromorphicOrderAt L.weierstrassP x = meromorphicOrderAt f x := by
    apply meromorphicOrderAt_congr
    filter_upwards [hxS] with z hz using (heq hz).symm
  have := hx.meromorphicOrderAt_nonneg
  rw [← hord, L.order_weierstrassP x hxL] at this
  exact absurd this (by decide)

/-- One inclusion of `lattice_eq_of_g₂_eq_of_g₃_eq`. -/
private theorem lattice_le_of_g₂_eq_of_g₃_eq {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) : L.lattice ≤ L'.lattice := by
  have hφ := eventuallyEq_of_laurent_ode (L.analyticAt_weierstrassPExcept 0)
    (L'.analyticAt_weierstrassPExcept 0) L.weierstrassPExcept_zero_ode
    (by rw [h₂, h₃]; exact L'.weierstrassPExcept_zero_ode)
  intro x hx
  by_contra hx'
  refine notMem_lattice_of_eqOn (L := L) (S := (L.lattice : Set ℂ) ∪ L'.lattice)
    (f := L'.weierstrassP) ((countable_lattice L).union (countable_lattice L'))
    Set.subset_union_left ?_ ?_ (L'.analyticOnNhd_weierstrassP x hx') ?_ hx
  · exact L'.analyticOnNhd_weierstrassP.mono (Set.compl_subset_compl.mpr Set.subset_union_right)
  · filter_upwards [L.eventually_notMem_lattice 0, L'.eventually_notMem_lattice 0,
      nhdsWithin_le_nhds hφ] with z h1 h2 h3
    refine ⟨fun h ↦ h.elim h1 h2, ?_⟩
    have e1 := L.weierstrassPExcept_zero_apply z
    have e2 := L'.weierstrassPExcept_zero_apply z
    linear_combination e1 - e2 - h3
  · filter_upwards [L.eventually_notMem_lattice x,
      nhdsWithin_le_nhds (L'.isClosed_lattice.isOpen_compl.mem_nhds hx')] with z h1 h2
    exact fun h ↦ h.elim h1 h2

/-- **The invariants $g_2$, $g_3$ determine the lattice.** If two period pairs $L$, $L'$ have
$g_2(L) = g_2(L')$ and $g_3(L) = g_3(L')$, then they have the same lattice.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 15, proof of Theorem 15.5, p. 4 ("$g_2(L)$ and $g_3(L)$ uniquely determine the function
$\wp(z) = \wp(z; L)$ (and therefore the lattice $L$ where $\wp(z)$ has poles)"). The proof here
compares orders of vanishing in $\wp'^2 = 4\wp^3 - g_2\wp - g_3$ instead of the coefficient
recursion from $\wp'' = 6\wp^2 - g_2/2$. -/
theorem lattice_eq_of_g₂_eq_of_g₃_eq {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) : L.lattice = L'.lattice :=
  le_antisymm (lattice_le_of_g₂_eq_of_g₃_eq h₂ h₃) (lattice_le_of_g₂_eq_of_g₃_eq h₂.symm h₃.symm)

/-- `sin (k z) = z S(z)` near `0` with `S` analytic and `S 0 ≠ 0`, for `k ≠ 0`. -/
private theorem sin_mul_eq_mul (k : ℂ) (hk : k ≠ 0) :
    ∃ S : ℂ → ℂ, AnalyticAt ℂ S 0 ∧ S 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), Complex.sin (k * z) = z * S z := by
  have ha : AnalyticAt ℂ (fun z : ℂ ↦ Complex.sin (k * z)) 0 := by fun_prop
  have h1 : ((1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z : ℂ ↦ Complex.sin (k * z)) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    intro i hi
    obtain rfl : i = 0 := by omega
    simp
  have h2 : ¬ ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z : ℂ ↦ Complex.sin (k * z)) 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    intro h
    have := h 1 (by norm_num)
    rw [iteratedDeriv_one, (((hasDerivAt_id' (0 : ℂ)).const_mul k).csin).deriv] at this
    simp only [mul_zero, Complex.cos_zero, mul_one, one_mul] at this
    exact hk this
  have heq : analyticOrderAt (fun z : ℂ ↦ Complex.sin (k * z)) 0 = (1 : ℕ) := by
    have hne : analyticOrderAt (fun z : ℂ ↦ Complex.sin (k * z)) 0 ≠ ⊤ :=
      fun h ↦ h2 (by rw [h]; exact le_top)
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    rw [← hn] at h1 h2 ⊢
    norm_cast at h1 h2 ⊢
    omega
  obtain ⟨S, hS, hS0, hSeq⟩ := ha.analyticOrderAt_eq_natCast.mp heq
  exact ⟨S, hS, hS0, hSeq.mono fun z hz ↦ by simpa using hz⟩

/-- `k² z² - sin² (k z)` vanishes to order at least `4` at `0`. -/
private theorem sq_sub_sin_sq_eq_mul (k : ℂ) :
    ∃ T : ℂ → ℂ, AnalyticAt ℂ T 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), k ^ 2 * z ^ 2 - Complex.sin (k * z) ^ 2 = z ^ 4 * T z := by
  set N : ℂ → ℂ := fun z ↦ k ^ 2 * z ^ 2 - Complex.sin (k * z) ^ 2 with hN
  have ha : AnalyticAt ℂ N 0 := by simp only [hN]; fun_prop
  have d1 : deriv N =
      fun z ↦ 2 * k ^ 2 * z - 2 * k * Complex.sin (k * z) * Complex.cos (k * z) := by
    funext z
    have hs := ((hasDerivAt_id' z).const_mul k).csin
    refine (((hasDerivAt_pow 2 z).const_mul (k ^ 2)).sub (hs.fun_pow 2)).deriv.trans ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have d2 : deriv (fun z ↦ 2 * k ^ 2 * z - 2 * k * Complex.sin (k * z) * Complex.cos (k * z)) =
      fun z ↦ 2 * k ^ 2 - 2 * k ^ 2 * (Complex.cos (k * z) ^ 2 - Complex.sin (k * z) ^ 2) := by
    funext z
    have hs := ((hasDerivAt_id' z).const_mul k).csin
    have hc := ((hasDerivAt_id' z).const_mul k).ccos
    refine (((hasDerivAt_id' z).const_mul (2 * k ^ 2)).sub
      ((hs.const_mul (2 * k)).mul hc)).deriv.trans ?_
    ring
  have d3 : deriv (fun z ↦ 2 * k ^ 2 - 2 * k ^ 2 *
      (Complex.cos (k * z) ^ 2 - Complex.sin (k * z) ^ 2)) =
      fun z ↦ 8 * k ^ 3 * Complex.sin (k * z) * Complex.cos (k * z) := by
    funext z
    have hs := ((hasDerivAt_id' z).const_mul k).csin
    have hc := ((hasDerivAt_id' z).const_mul k).ccos
    refine ((hasDerivAt_const z (2 * k ^ 2)).sub
      (((hc.fun_pow 2).sub (hs.fun_pow 2)).const_mul (2 * k ^ 2))).deriv.trans ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have hT : ((4 : ℕ) : ℕ∞) ≤ analyticOrderAt N 0 := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
    intro i hi
    interval_cases i
    · simp [hN]
    · simp [iteratedDeriv_one, d1]
    · simp [iteratedDeriv_succ, d1, d2]
    · simp [iteratedDeriv_succ, d1, d2, d3]
  obtain ⟨T, hT, hTeq⟩ := (natCast_le_analyticOrderAt ha).mp hT
  exact ⟨T, hT, hTeq.mono fun z hz ↦ by simpa using hz⟩

/-- `k² / sin² (k z) - k² / 3 - z⁻²` extends analytically to `0`. -/
private theorem exists_analyticAt_eq_inv_sin_sq_sub (k : ℂ) (hk : k ≠ 0) :
    ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), Complex.sin (k * z) ≠ 0 ∧
      φ z = k ^ 2 / Complex.sin (k * z) ^ 2 - k ^ 2 / 3 - 1 / z ^ 2 := by
  obtain ⟨S, hS, hS0, hSeq⟩ := sin_mul_eq_mul k hk
  obtain ⟨T, hT, hTeq⟩ := sq_sub_sin_sq_eq_mul k
  refine ⟨fun z ↦ T z / S z ^ 2 - k ^ 2 / 3, by fun_prop (disch := simpa), ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hSeq, nhdsWithin_le_nhds hTeq,
    nhdsWithin_le_nhds (hS.continuousAt.eventually_ne hS0)] with z hz hs ht hSz
  have hz : z ≠ 0 := hz
  have hsin : Complex.sin (k * z) ≠ 0 := by rw [hs]; exact mul_ne_zero hz hSz
  refine ⟨hsin, ?_⟩
  rw [hs] at ht ⊢
  linear_combination (norm := skip) (-1 / (z ^ 4 * S z ^ 2)) * ht
  field_simp
  ring

/-- `k² / sin² (k z) - k² / 3` satisfies `f'² = 4 f³ - (4 k⁴ / 3) f - 8 k⁶ / 27`. -/
private theorem inv_sin_sq_ode (k : ℂ) {φ : ℂ → ℂ}
    (hφ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Complex.sin (k * z) ≠ 0 ∧
      φ z = k ^ 2 / Complex.sin (k * z) ^ 2 - k ^ 2 / 3 - 1 / z ^ 2) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), (deriv φ z - 2 / z ^ 3) ^ 2 =
      4 * (φ z + 1 / z ^ 2) ^ 3 - 4 * k ^ 4 / 3 * (φ z + 1 / z ^ 2) - 8 * k ^ 6 / 27 := by
  filter_upwards [hφ, eventually_mem_nhdsWithin, eventually_eventually_nhdsWithin.mpr hφ]
    with z hzφ hz hev
  obtain ⟨hs, hφz⟩ := hzφ
  have hz : z ≠ 0 := hz
  have hev' : φ =ᶠ[𝓝 z] fun w ↦ k ^ 2 / Complex.sin (k * w) ^ 2 - k ^ 2 / 3 - 1 / w ^ 2 := by
    rw [isOpen_compl_singleton.nhdsWithin_eq hz] at hev
    exact hev.mono fun w hw ↦ hw.2
  have hd : deriv φ z =
      -2 * k ^ 3 * Complex.cos (k * z) / Complex.sin (k * z) ^ 3 + 2 / z ^ 3 := by
    rw [hev'.deriv_eq]
    have hs' := ((hasDerivAt_id' z).const_mul k).csin
    have h1 := (hasDerivAt_const z (k ^ 2)).fun_div (hs'.fun_pow 2) (pow_ne_zero 2 hs)
    have h2 := (hasDerivAt_const z (1 : ℂ)).fun_div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz)
    refine ((h1.sub (hasDerivAt_const z (k ^ 2 / 3))).sub h2).deriv.trans ?_
    field_simp
    ring
  rw [hd, hφz]
  have hsc := Complex.sin_sq_add_cos_sq (k * z)
  linear_combination (norm := skip) (4 * k ^ 6 / Complex.sin (k * z) ^ 6) * hsc
  field_simp
  ring

/-- A function analytic off a countable set `S ⊇ Λ`, of the form `z⁻² + φ` near `0` with `φ`
satisfying the Weierstrass equation of `L`, is analytic at no lattice point near which `S` is
discrete. -/
private theorem false_of_laurent {L : PeriodPair} {S : Set ℂ} {f φ : ℂ → ℂ}
    (hS : Set.Countable S) (hLS : (L.lattice : Set ℂ) ⊆ S) (hf : AnalyticOnNhd ℂ f Sᶜ)
    (hφ : AnalyticAt ℂ φ 0)
    (hode : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (deriv φ z - 2 / z ^ 3) ^ 2 =
      4 * (φ z + 1 / z ^ 2) ^ 3 - L.g₂ * (φ z + 1 / z ^ 2) - L.g₃)
    (h0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ S ∧ f z = φ z + 1 / z ^ 2)
    {x : ℂ} (hxL : x ∈ L.lattice) (hx : AnalyticAt ℂ f x) (hxS : ∀ᶠ z in 𝓝[≠] x, z ∉ S) :
    False := by
  have hφe := eventuallyEq_of_laurent_ode (L.analyticAt_weierstrassPExcept 0) hφ
    L.weierstrassPExcept_zero_ode hode
  refine notMem_lattice_of_eqOn hS hLS hf ?_ hx hxS hxL
  filter_upwards [h0, nhdsWithin_le_nhds hφe] with z hz he
  refine ⟨hz.1, ?_⟩
  rw [hz.2, ← he, L.weierstrassPExcept_zero_apply]
  ring

/-- **The discriminant of a lattice is nonzero.** For every period pair $L$,
$g_2(L)^3 - 27 g_3(L)^2 \ne 0$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 14, Lemma 14.33, p. 14 ("For any lattice L, the discriminant ∆(L) is nonzero."). The
proof here differs from Sutherland's: if the discriminant vanished, $\wp_L$ would agree near $0$
with $z^{-2}$ or with $k^2/\sin^2(kz) - k^2/3$, by the uniqueness argument of
`PeriodPair.lattice_eq_of_g₂_eq_of_g₃_eq`, and neither has a pole at both $\omega_1$ and
$\omega_2$. -/
theorem discriminant_ne_zero (L : PeriodPair) : L.g₂ ^ 3 - 27 * L.g₃ ^ 2 ≠ 0 := by
  intro hΔ
  have hω₁ : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  by_cases h2 : L.g₂ = 0
  · have h3 : L.g₃ = 0 := by
      rw [h2] at hΔ
      exact (pow_eq_zero_iff two_ne_zero).mp (by linear_combination -hΔ / 27)
    refine false_of_laurent (S := L.lattice) (f := fun z ↦ 1 / z ^ 2) (φ := fun _ ↦ 0)
      (countable_lattice L) subset_rfl ?_ analyticAt_const ?_ ?_ L.ω₁_mem_lattice ?_
      (L.eventually_notMem_lattice _)
    · intro z hz
      have : z ≠ 0 := fun h ↦ hz (h ▸ L.lattice.zero_mem)
      fun_prop (disch := simpa)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz : z ≠ 0 := hz
      rw [h2, h3]
      simp only [deriv_const', zero_sub, zero_add, zero_mul, sub_zero]
      field_simp
      ring
    · filter_upwards [L.eventually_notMem_lattice 0] with z hz
      exact ⟨hz, by simp⟩
    · fun_prop (disch := simpa)
  · have h3 : L.g₃ ≠ 0 := by
      intro h3
      rw [h3] at hΔ
      exact h2 ((pow_eq_zero_iff three_ne_zero).mp (by linear_combination hΔ))
    obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (9 * L.g₃ / (2 * L.g₂)) two_pos
    have hk0 : k ≠ 0 := by
      rintro rfl
      have : 9 * L.g₃ / (2 * L.g₂) ≠ 0 :=
        div_ne_zero (mul_ne_zero (by norm_num) h3) (mul_ne_zero two_ne_zero h2)
      exact this (by simpa using hk.symm)
    have hg₂ : L.g₂ = 4 * k ^ 4 / 3 := by
      rw [show k ^ 4 = (k ^ 2) ^ 2 by ring, hk]
      field_simp
      linear_combination 12 * hΔ
    have hg₃ : L.g₃ = 8 * k ^ 6 / 27 := by
      rw [show k ^ 6 = (k ^ 2) ^ 3 by ring, hk]
      field_simp
      linear_combination 216 * hΔ
    obtain ⟨φ, hφ, hφeq⟩ := exists_analyticAt_eq_inv_sin_sq_sub k hk0
    have hZ : Set.Countable {z : ℂ | Complex.sin (k * z) = 0} := by
      refine (Set.countable_range fun n : ℤ ↦ (n : ℂ) * Real.pi / k).mono ?_
      intro z hz
      obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hz
      refine ⟨n, ?_⟩
      simp only
      rw [← hn]
      field_simp
    have key : ∀ x ∈ L.lattice, Complex.sin (k * x) ≠ 0 → False := by
      intro x hxL hsx
      refine false_of_laurent (S := L.lattice ∪ {z : ℂ | Complex.sin (k * z) = 0})
        (f := fun z ↦ k ^ 2 / Complex.sin (k * z) ^ 2 - k ^ 2 / 3) (φ := φ)
        ((countable_lattice L).union hZ) Set.subset_union_left ?_ hφ ?_ ?_ hxL ?_ ?_
      · intro z hz
        have : Complex.sin (k * z) ≠ 0 := fun h ↦ hz (Or.inr h)
        fun_prop (disch := simpa)
      · rw [hg₂, hg₃]
        exact inv_sin_sq_ode k hφeq
      · filter_upwards [L.eventually_notMem_lattice 0, hφeq] with z h1 h2
        exact ⟨fun h ↦ h.elim h1 h2.1, by rw [h2.2]; ring⟩
      · fun_prop (disch := simpa)
      · have hc : Continuous fun z : ℂ ↦ Complex.sin (k * z) := by fun_prop
        filter_upwards [L.eventually_notMem_lattice x,
          nhdsWithin_le_nhds (hc.continuousAt.eventually_ne hsx)] with z h1 h2
        exact fun h ↦ h.elim h1 h2
    by_cases hs1 : Complex.sin (k * L.ω₁) = 0
    · by_cases hs2 : Complex.sin (k * L.ω₂) = 0
      · obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.mp hs1
        obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp hs2
        have hrel : (m : ℝ) • L.ω₁ + (-(n : ℝ)) • L.ω₂ = 0 := by
          simp only [Complex.real_smul]
          apply mul_left_cancel₀ hk0
          push_cast
          linear_combination (m : ℂ) * hn - (n : ℂ) * hm
        have hn0 : (n : ℂ) = 0 := by
          have := ((LinearIndependent.pair_iff.mp L.indep) _ _ hrel).2
          exact_mod_cast neg_eq_zero.mp this
        apply hω₁
        have : k * L.ω₁ = 0 := by rw [hn, hn0, zero_mul]
        exact (mul_eq_zero.mp this).resolve_left hk0
      · exact key L.ω₂ L.ω₂_mem_lattice hs2
    · exact key L.ω₁ L.ω₁_mem_lattice hs1

/-- The algebra of Sutherland's Theorem 13.13, for `(g₂, g₃)` in place of `(-4A, -4B)`. -/
private theorem exists_pow_of_jInvariant_eq {g₂ g₃ g₂' g₃' : ℂ}
    (hΔ : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (hΔ' : g₂' ^ 3 - 27 * g₃' ^ 2 ≠ 0)
    (hj : 1728 * g₂ ^ 3 / (g₂ ^ 3 - 27 * g₃ ^ 2) = 1728 * g₂' ^ 3 / (g₂' ^ 3 - 27 * g₃' ^ 2)) :
    ∃ μ : ℂ, μ ≠ 0 ∧ g₂' = μ ^ 4 * g₂ ∧ g₃' = μ ^ 6 * g₃ := by
  rw [div_eq_div_iff hΔ hΔ'] at hj
  have hc : g₂ ^ 3 * g₃' ^ 2 = g₂' ^ 3 * g₃ ^ 2 := by linear_combination (-1 / 46656) * hj
  by_cases h2 : g₂ = 0
  · subst h2
    have h3 : g₃ ≠ 0 := fun h ↦ hΔ (by rw [h]; ring)
    have h2' : g₂' = 0 :=
      (pow_eq_zero_iff three_ne_zero).mp ((mul_eq_zero.mp (by linear_combination -hc)).resolve_right
        (pow_ne_zero 2 h3))
    have h3' : g₃' ≠ 0 := fun h ↦ hΔ' (by rw [h, h2']; ring)
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (g₃' / g₃) (by norm_num : 0 < 6)
    refine ⟨μ, ?_, by rw [h2']; ring, by rw [hμ]; field_simp⟩
    rintro rfl
    exact div_ne_zero h3' h3 (by simpa using hμ.symm)
  by_cases h3 : g₃ = 0
  · subst h3
    have h3' : g₃' = 0 :=
      (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp (by linear_combination hc)).resolve_left
        (pow_ne_zero 3 h2))
    have h2' : g₂' ≠ 0 := fun h ↦ hΔ' (by rw [h, h3']; ring)
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (g₂' / g₂) (by norm_num : 0 < 4)
    refine ⟨μ, ?_, by rw [hμ]; field_simp, by rw [h3']; ring⟩
    rintro rfl
    exact div_ne_zero h2' h2 (by simpa using hμ.symm)
  have h2' : g₂' ≠ 0 := by
    intro h
    have : g₃' = 0 := (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp
      (by rw [h] at hc; linear_combination hc)).resolve_left (pow_ne_zero 3 h2))
    exact hΔ' (by rw [h, this]; ring)
  have h3' : g₃' ≠ 0 := by
    intro h
    have : g₂' = 0 := (pow_eq_zero_iff three_ne_zero).mp ((mul_eq_zero.mp
      (by rw [h] at hc; linear_combination -hc)).resolve_right (pow_ne_zero 2 h3))
    exact h2' this
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (g₃' * g₂ / (g₃ * g₂')) two_pos
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    have : g₃' * g₂ / (g₃ * g₂') ≠ 0 := div_ne_zero (mul_ne_zero h3' h2) (mul_ne_zero h3 h2')
    exact this (by simpa using hμ.symm)
  refine ⟨μ, hμ0, ?_, ?_⟩
  · rw [show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ]
    field_simp
    linear_combination -hc
  · rw [show μ ^ 6 = (μ ^ 2) ^ 3 by ring, hμ]
    field_simp
    linear_combination -hc

/-- **Equal $j$-invariants give scaled invariants.** If the period pairs $L$, $L'$ have equal
$j$-invariants, then there is $\mu \ne 0$ with $g_2(L') = \mu^4 g_2(L)$ and
$g_3(L') = \mu^6 g_3(L)$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 15, proof of Theorem 15.5, p. 4 ("By Theorem 13.13, there is a µ ∈ C× such that
A′ = µ⁴A and B′ = µ⁶B"), with Lecture 13, Theorem 13.13, p. 5, and Lecture 14, Lemma 14.33,
p. 14. Here the algebra is done directly for $g_2 = -4A$ and $g_3 = -4B$. -/
theorem exists_g₂_eq_g₃_eq_of_jInvariant_eq {L L' : PeriodPair}
    (h : L.jInvariant = L'.jInvariant) :
    ∃ μ : ℂ, μ ≠ 0 ∧ L'.g₂ = μ ^ 4 * L.g₂ ∧ L'.g₃ = μ ^ 6 * L.g₃ :=
  exists_pow_of_jInvariant_eq L.discriminant_ne_zero L'.discriminant_ne_zero h

/-- **The $j$-invariant determines the homothety class.** If the period pairs $L$, $L'$ have
equal $j$-invariants, then their lattices are homothetic: $\Lambda' = c\Lambda$ for some
$c \ne 0$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 15, Theorem 15.5 ("Two lattices L and L′ are homothetic if and only if j(L) = j(L′)"),
the converse direction, p. 4. -/
theorem isHomothetic_of_jInvariant_eq {L L' : PeriodPair} (h : L.jInvariant = L'.jInvariant) :
    L.IsHomothetic L' := by
  obtain ⟨μ, hμ, h₂, h₃⟩ := exists_g₂_eq_g₃_eq_of_jInvariant_eq h
  set α : ℂˣ := Units.mk0 μ⁻¹ (inv_ne_zero hμ) with hα
  have hl := L.lattice_scale α
  have e₂ : (L.scale α).g₂ = L'.g₂ := by
    rw [g₂_eq_of_lattice_eq_smul α.ne_zero hl, h₂, hα, Units.val_mk0, inv_inv]
  have e₃ : (L.scale α).g₃ = L'.g₃ := by
    rw [g₃_eq_of_lattice_eq_smul α.ne_zero hl, h₃, hα, Units.val_mk0, inv_inv]
  refine ⟨α, α.ne_zero, ?_⟩
  rw [← lattice_eq_of_g₂_eq_of_g₃_eq e₂ e₃, hl]

/-- **Equal values of the $j$-function lie in one $\mathrm{SL}_2(\mathbb{Z})$-orbit.** For
$\tau, \tau'$ in the upper half-plane, if the period pairs $(1, \tau)$ and $(1, \tau')$ have equal
$j$-invariants, then $\tau' = \gamma\tau$ for some $\gamma \in \mathrm{SL}_2(\mathbb{Z})$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 15, Lemma 15.9 ("For any τ, τ′ ∈ H we have j(τ) = j(τ′) if and only if τ′ = γτ for
some γ ∈ Γ"), the converse direction, p. 6. -/
theorem exists_eq_smul_of_jInvariant_ofTau_eq (τ τ' : ℍ)
    (h : (ofTau τ τ.im_pos.ne').jInvariant = (ofTau τ' τ'.im_pos.ne').jInvariant) :
    ∃ γ : SL(2, ℤ), τ' = γ • τ :=
  (isHomothetic_ofTau_iff τ τ').mp (isHomothetic_of_jInvariant_eq h)

/-- **Sutherland's Theorem 15.5.** Two period pairs have homothetic lattices if and only if
they have the same $j$-invariant.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 15, Theorem 15.5, p. 4: "Two lattices L and L′ are homothetic if and only if
j(L) = j(L′)". -/
theorem jInvariant_eq_iff_isHomothetic {L L' : PeriodPair} :
    L.jInvariant = L'.jInvariant ↔ L.IsHomothetic L' :=
  ⟨isHomothetic_of_jInvariant_eq, jInvariant_eq_of_isHomothetic⟩

/-- **Sutherland's Lemma 15.9.** For $\tau, \tau'$ in the upper half-plane, the period pairs
$(1, \tau)$ and $(1, \tau')$ have the same $j$-invariant if and only if $\tau' = \gamma\tau$
for some $\gamma \in \mathrm{SL}_2(\mathbb{Z})$.

Source: Andrew V. Sutherland, *18.783 Elliptic Curves*, lecture notes, MIT, Fall 2025,
Lecture 15, Lemma 15.9, p. 6: "For any τ, τ′ ∈ H we have j(τ) = j(τ′) if and only if τ′ = γτ
for some γ ∈ Γ". -/
theorem jInvariant_ofTau_eq_iff (τ τ' : ℍ) :
    (ofTau τ τ.im_pos.ne').jInvariant = (ofTau τ' τ'.im_pos.ne').jInvariant ↔
      ∃ γ : SL(2, ℤ), τ' = γ • τ := by
  refine ⟨exists_eq_smul_of_jInvariant_ofTau_eq τ τ', ?_⟩
  rintro ⟨γ, rfl⟩
  exact (jInvariant_ofTau_smul τ γ).symm

end PeriodPair
