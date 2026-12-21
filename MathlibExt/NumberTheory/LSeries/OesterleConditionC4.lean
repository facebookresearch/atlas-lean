/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Gamma.StripUpperBound
public import MathlibExt.NumberTheory.LSeries.InvRiemannZeta
public import MathlibExt.NumberTheory.LSeries.OesterleFundamentalIdentity

/-!
# Oesterlé's condition (C4) from a symmetric-square continuation

Let `Ψ(s) = Σ ψ_n n^{-s}` be absolutely convergent for `Re s > 1` and agree with `L(s)` for
`Re s > 2`, and let `S` be a function holomorphic near `Re w ≥ 2`, of exponential type less than
`π/2` there, with `S(2) ≠ 0` and `S(w) = L(w/2) ζ(w - 1) ∏_{p ∣ N} (1 - p^{1-w})` for `Re w > 4`,
the product running over the prime factors of `N` (empty for `N = 0`). Then `Ψ` satisfies
Oesterlé's condition (C4) for every
`M > 0`: `Ψ` extends to `Ψ'(s) = S(2s) / (ζ(2s - 1) ∏_{p ∣ N} (1 - p^{1-2s}))`, holomorphic on an
open set containing `Re s ≥ 1`, with a simple zero at `s = 1`, and `M^s Γ(s)² Ψ'(s)` is of rapid
decay in the vertical strips of `Re s ≥ 1`.

## Proof

`1/ζ` is holomorphic near `Re w ≥ 1` with a simple zero at `w = 1`
(`MetaMathlibExt.differentiableOn_invRiemannZeta`, `MetaMathlibExt.hasDerivAt_invRiemannZeta_one`)
and of polynomial growth there (`MetaMathlibExt.exists_norm_invRiemannZeta_le_rpow`), and the
finite product does not vanish for `Re s > 1/2`. `Ψ'` agrees with the Dirichlet series `Ψ` for
`Re s > 2`, hence for `Re s > 1` by analytic continuation. In the strips, `S(2s)` grows at most like
`e^{2c|t|}` with `2c < π`, while `Γ(s)²` decays like `e^{-π|t|}` up to a power of `|t|`
(`Complex.exists_norm_Gamma_le_mul_rpow_mul_exp`).

## Main results

* `MetaMathlibExt.oesterle_conditionC4_of_symSq`.
-/

@[expose] public section

namespace MetaMathlibExt

open Complex Set Filter Topology OesterleFundamentalIdentity

-- The finite product `∏_{p ∣ N} (1 - p^{1-2s})`.
private noncomputable def badProd (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (1 - 2 * s))

-- For a prime `p` and `Re s ≥ σ > 1/2`, `‖1 - p^{1-2s}‖ ≥ 1 - 2^{1-2σ} > 0`.
private theorem norm_one_sub_cpow_ge {p : ℕ} (hp : p.Prime) {σ : ℝ} (hσ : 1 / 2 < σ) {s : ℂ}
    (hs : σ ≤ s.re) : 1 - (2 : ℝ) ^ (1 - 2 * σ) ≤ ‖1 - (p : ℂ) ^ (1 - 2 * s)‖ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hnorm : ‖(p : ℂ) ^ (1 - 2 * s)‖ = (p : ℝ) ^ (1 - 2 * s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos]; simp
  have hle : (p : ℝ) ^ (1 - 2 * s.re) ≤ (2 : ℝ) ^ (1 - 2 * σ) := by
    calc (p : ℝ) ^ (1 - 2 * s.re) ≤ (p : ℝ) ^ (1 - 2 * σ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 : ℝ) ^ (1 - 2 * σ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
  calc 1 - (2 : ℝ) ^ (1 - 2 * σ) ≤ 1 - ‖(p : ℂ) ^ (1 - 2 * s)‖ := by rw [hnorm]; linarith
    _ = ‖(1 : ℂ)‖ - ‖(p : ℂ) ^ (1 - 2 * s)‖ := by simp
    _ ≤ ‖1 - (p : ℂ) ^ (1 - 2 * s)‖ := norm_sub_norm_le _ _

private theorem two_rpow_lt_one {σ : ℝ} (hσ : 1 / 2 < σ) : (2 : ℝ) ^ (1 - 2 * σ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

-- For `Re s ≥ σ > 1/2`, `‖badProd N s‖ ≥ (1 - 2^{1-2σ})^{ω(N)} > 0`.
private theorem norm_badProd_ge (N : ℕ) {σ : ℝ} (hσ : 1 / 2 < σ) {s : ℂ} (hs : σ ≤ s.re) :
    (1 - (2 : ℝ) ^ (1 - 2 * σ)) ^ N.primeFactors.card ≤ ‖badProd N s‖ := by
  rw [badProd, norm_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => (sub_pos.2 (two_rpow_lt_one hσ)).le) fun p hp =>
    norm_one_sub_cpow_ge (Nat.prime_of_mem_primeFactors hp) hσ hs

private theorem badProd_ne_zero (N : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) : badProd N s ≠ 0 := by
  have h := norm_badProd_ge N (σ := (1 / 2 + s.re) / 2) (by linarith) (s := s) (by linarith)
  have hpos : 0 < (1 - (2 : ℝ) ^ (1 - 2 * ((1 / 2 + s.re) / 2))) ^ N.primeFactors.card :=
    pow_pos (sub_pos.2 (two_rpow_lt_one (by linarith))) _
  exact norm_pos_iff.1 (hpos.trans_le h)

private theorem differentiable_badProd (N : ℕ) : Differentiable ℂ (badProd N) := by
  unfold badProd
  refine Differentiable.fun_finsetProd fun p hp => ?_
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  intro s
  exact (differentiableAt_const _).sub
    ((by fun_prop : DifferentiableAt ℂ (fun s : ℂ => 1 - 2 * s) s).const_cpow (Or.inl hp0))

-- `x^B e^{-δx} ≤ 1` for large `x`.
private theorem eventually_rpow_mul_exp_le_one (B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ x : ℝ, T₀ ≤ x → x ^ B * Real.exp (-δ * x) ≤ 1 := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero B δ hδ).eventually
    (gt_mem_nhds one_pos)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 h
  exact ⟨T₀, fun x hx => (hT₀ x hx).le⟩

/-- **Oesterlé's condition (C4) from a symmetric-square continuation.** Let $N$ be a natural
number, $M > 0$, $\psi : \mathbb{N} \to \mathbb{C}$ with $\Psi(s) = \sum_{n \ge 1} \psi_n n^{-s}$
absolutely convergent for $\operatorname{Re} s > 1$, and $L : \mathbb{C} \to \mathbb{C}$ with
$L(s) = \Psi(s)$ for $\operatorname{Re} s > 2$. Let $S$ be holomorphic on an open set
containing $\operatorname{Re} w \ge 2$, with $S(2) \ne 0$, of exponential type less than $\pi/2$
in the strips $2 \le \operatorname{Re} w \le \sigma_1$, $|\operatorname{Im} w| \ge 2$, and with
$S(w) = L(w/2) \zeta(w - 1) \prod_{p \mid N} (1 - p^{1-w})$ for $\operatorname{Re} w > 4$, the
product over the prime factors of $N$ (empty for $N = 0$). Then $\Psi$ satisfies Oesterlé's
condition (C4) with $\gamma(s) = M^s \Gamma(s)^2$: it extends to a function $\tilde\Psi$ (the
`Ψ'` of the statement) holomorphic on an open set containing $\operatorname{Re} s \ge 1$, with a
simple zero at $s = 1$ ($\tilde\Psi(1) = 0$ and the derivative of $\tilde\Psi$ at $1$ is
nonzero), and $\gamma \tilde\Psi$ is of rapid decay in the vertical strips of
$\operatorname{Re} s \ge 1$.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323: condition (C4) of §3 (p. 314); Proposition 2 of
§4.1 (p. 319), which asserts (C4) for $\Psi(s) = L(f, s) L(f \otimes \lambda, s)$, with $f$ a
normalized newform of weight $2$ and level $N$ and $\lambda(n) = (-1)^{\Omega(n)}$; and §2.3
(p. 313), whose (2.3.1) gives
$L(\mathrm{Sym}^2 f, 2s) = \Psi(s) \zeta(2s - 1) \prod_{p \mid N} (1 - p^{1-2s})$. The statement
for a general $S$, with its growth hypothesis, is derived here. -/
theorem oesterle_conditionC4_of_symSq (N : ℕ) {M : ℝ} (hM : 0 < M) {ψ : ℕ → ℂ} {L : ℂ → ℂ}
    (hψsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable ψ s)
    (hL : ∀ s : ℂ, 2 < s.re → L s = LSeries ψ s)
    (hS : ∃ S : ℂ → ℂ, (∃ V : Set ℂ, IsOpen V ∧ {w : ℂ | 2 ≤ w.re} ⊆ V ∧ DifferentiableOn ℂ S V) ∧
      S 2 ≠ 0 ∧
      (∀ σ₁ : ℝ, ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < Real.pi / 2 ∧
        ∀ w : ℂ, 2 ≤ w.re → w.re ≤ σ₁ → 2 ≤ |w.im| → ‖S w‖ ≤ C * Real.exp (c * |w.im|)) ∧
      ∀ w : ℂ, 4 < w.re →
        S w = L (w / 2) * (riemannZeta (w - 1) * ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (1 - w)))) :
    ∃ (V : Set ℂ) (Ψ' : ℂ → ℂ), IsOpen V ∧ {s : ℂ | 1 ≤ s.re} ⊆ V ∧
      DifferentiableOn ℂ Ψ' V ∧ (∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s) ∧
      RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1) ∧
      Ψ' 1 = 0 ∧ deriv Ψ' 1 ≠ 0 := by
  obtain ⟨S, ⟨V, hVo, hVsub, hSd⟩, hS2, hSg, hSeq⟩ := hS
  obtain ⟨W, hWo, hWsub, hZd⟩ := differentiableOn_invRiemannZeta
  set g : ℂ → ℂ := fun s => S (2 * s) * (badProd N s)⁻¹ with hg
  set Ψ' : ℂ → ℂ := fun s => g s * invRiemannZeta (2 * s - 1) with hΨ'
  set U : Set ℂ := {s | 2 * s ∈ V} ∩ {s | 2 * s - 1 ∈ W} ∩ {s | 3 / 4 < s.re} with hU
  have hUo : IsOpen U :=
    ((hVo.preimage (by fun_prop)).inter (hWo.preimage (by fun_prop))).inter
      (isOpen_lt continuous_const Complex.continuous_re)
  have hUsub : {s : ℂ | 1 ≤ s.re} ⊆ U := by
    intro s hs
    have hs' : (1 : ℝ) ≤ s.re := hs
    refine ⟨⟨hVsub ?_, hWsub ?_⟩, ?_⟩
    · change 2 ≤ (2 * s).re; simp; linarith
    · change 1 ≤ (2 * s - 1).re; simp; linarith
    · change 3 / 4 < s.re; linarith
  have hgd : DifferentiableOn ℂ g U := by
    intro s hs
    refine DifferentiableWithinAt.mul ?_ ?_
    · exact (hSd.comp (by fun_prop : DifferentiableOn ℂ (fun s : ℂ => 2 * s) U)
        (fun s hs => hs.1.1)) s hs
    · have h34 : 3 / 4 < s.re := hs.2
      exact ((differentiable_badProd N s).inv
        (badProd_ne_zero N (by linarith))).differentiableWithinAt
  have hΨd : DifferentiableOn ℂ Ψ' U :=
    hgd.mul ((hZd.comp (by fun_prop : DifferentiableOn ℂ (fun s : ℂ => 2 * s - 1) U)
      (fun s hs => hs.1.2)))
  -- `Ψ'` agrees with the Dirichlet series for `Re s > 2`.
  have heq2 : ∀ s : ℂ, 2 < s.re → Ψ' s = LSeries ψ s := by
    intro s hs
    have h2s : 4 < (2 * s).re := by simp; linarith
    have hz : riemannZeta (2 * s - 1) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    have hz1 : 2 * s - 1 ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hP : badProd N s ≠ 0 := badProd_ne_zero N (by linarith)
    have hSs := hSeq (2 * s) h2s
    rw [show 2 * s / 2 = s by ring, show (1 : ℂ) - 2 * s = 1 - 2 * s from rfl] at hSs
    simp only [hΨ', hg, invRiemannZeta, hz1, ite_false]
    rw [hSs, ← hL s hs]
    change L s * (riemannZeta (2 * s - 1) * badProd N s) * (badProd N s)⁻¹ *
      (riemannZeta (2 * s - 1))⁻¹ = L s
    field_simp
  -- and hence for `Re s > 1`, by analytic continuation.
  have heq1 : ∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s := by
    have habs : LSeries.abscissaOfAbsConv ψ ≤ (1 : ℝ) :=
      LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
        hψsum y (by simpa using hy)
    have hAΨ : AnalyticOnNhd ℂ Ψ' {s : ℂ | 1 < s.re} :=
      (hΨd.mono fun s hs => hUsub (show (1 : ℝ) ≤ s.re from le_of_lt hs)).analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re)
    have hAL : AnalyticOnNhd ℂ (LSeries ψ) {s : ℂ | 1 < s.re} :=
      (LSeries_analyticOnNhd ψ).mono fun s hs =>
        lt_of_le_of_lt habs (by exact_mod_cast (show (1 : ℝ) < s.re from hs))
    have hev : Ψ' =ᶠ[𝓝 (3 : ℂ)] LSeries ψ := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (2 : ℝ) < (3 : ℂ).re by norm_num)] with s hs using heq2 s hs
    intro s hs
    exact hAΨ.eqOn_of_preconnected_of_eventuallyEq hAL (convex_halfSpace_re_gt 1).isPreconnected
      (show (1 : ℝ) < (3 : ℂ).re by norm_num) hev hs
  -- The zero at `s = 1`.
  have h1U : (1 : ℂ) ∈ U := hUsub (by simp)
  have h21 : (2 : ℂ) * 1 - 1 = 1 := by norm_num
  have hΨ1 : Ψ' 1 = 0 := by simp only [hΨ']; rw [h21]; simp [invRiemannZeta]
  have hg1 : g 1 ≠ 0 := by
    simp only [hg]
    refine mul_ne_zero (by simpa using hS2) (inv_ne_zero (badProd_ne_zero N (by simp; norm_num)))
  have hderiv : HasDerivAt Ψ' (g 1 * 2) 1 := by
    have hgD : HasDerivAt g (deriv g 1) 1 :=
      ((hgd 1 h1U).differentiableAt (hUo.mem_nhds h1U)).hasDerivAt
    have hinner : HasDerivAt (fun s : ℂ => 2 * s - 1) 2 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).const_mul 2).sub_const 1
    have hZ : HasDerivAt (fun s : ℂ => invRiemannZeta (2 * s - 1)) (1 * 2) 1 := by
      have hZ1 : HasDerivAt invRiemannZeta 1 (2 * 1 - 1) := by
        rw [h21]; exact hasDerivAt_invRiemannZeta_one
      exact HasDerivAt.comp (h := fun s : ℂ => 2 * s - 1) (1 : ℂ) hZ1 hinner
    have hz0 : invRiemannZeta (2 * 1 - 1) = 0 := by rw [h21]; simp [invRiemannZeta]
    convert hgD.mul hZ using 1
    rw [hz0]; ring
  have hΨ'1 : deriv Ψ' 1 ≠ 0 := by
    rw [hderiv.deriv]; exact mul_ne_zero hg1 two_ne_zero
  refine ⟨U, Ψ', hUo, hUsub, hΨd, heq1, ?_, hΨ1, hΨ'1⟩
  -- Rapid decay in the vertical strips of `Re s ≥ 1`.
  intro k σ₁ σ₂ hI
  rcases lt_or_ge σ₂ σ₁ with hlt | hle
  · exact ⟨0, 0, fun σ hσ => absurd (hσ.1.trans hσ.2) (not_le.2 hlt)⟩
  have hσ₁ : (1 : ℝ) ≤ σ₁ := hI ⟨le_rfl, hle⟩
  obtain ⟨CΓ, A, hCΓ, hA, hΓ⟩ := Complex.exists_norm_Gamma_le_mul_rpow_mul_exp σ₁ σ₂ (by linarith)
  obtain ⟨CS, c, hCS, hc, hcπ, hSb⟩ := hSg (2 * σ₂)
  obtain ⟨CZ, AZ, hCZ, hAZ, hZb⟩ := exists_norm_invRiemannZeta_le_rpow (2 * σ₂ - 1)
  set q : ℝ := 1 - (2 : ℝ) ^ (1 - 2 * (1 : ℝ)) with hq
  have hq0 : 0 < q := sub_pos.2 (two_rpow_lt_one (by norm_num))
  set Q : ℝ := (q ^ N.primeFactors.card)⁻¹ with hQ
  set B : ℝ := 2 * A + AZ + k with hB
  set δ : ℝ := Real.pi - 2 * c with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  obtain ⟨T₀, hT₀⟩ := eventually_rpow_mul_exp_le_one B hδ0
  set KM : ℝ := M ^ σ₁ + M ^ σ₂ with hKM
  refine ⟨KM * CΓ ^ 2 * CS * Q * (CZ * 2 ^ AZ), max T₀ 1, fun σ hσ t ht => ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_right _ _).trans ht
  have htT : T₀ ≤ |t| := (le_max_left _ _).trans ht
  have ht0 : 0 < |t| := by linarith
  set s : ℂ := σ + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have hsim : s.im = t := by simp [hs]
  -- the four factors
  have hMb : ‖(M : ℂ) ^ s‖ ≤ KM := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hM, hsre, hKM]
    rcases le_or_gt 1 M with hM1 | hM1
    · have := Real.rpow_le_rpow_of_exponent_le hM1 hσ.2
      linarith [Real.rpow_pos_of_pos hM σ₁]
    · have := Real.rpow_le_rpow_of_exponent_ge hM hM1.le hσ.1
      linarith [Real.rpow_pos_of_pos hM σ₂]
  have hGb : ‖Gamma s‖ ≤ CΓ * |t| ^ A * Real.exp (-(Real.pi / 2) * |t|) := by
    have := hΓ s (by rw [hsre]; exact hσ.1) (by rw [hsre]; exact hσ.2) (by rw [hsim]; exact ht1)
    rwa [hsim] at this
  have hSb' : ‖S (2 * s)‖ ≤ CS * Real.exp (c * (2 * |t|)) := by
    have := hSb (2 * s) (by simp [hsre]; linarith [hσ.1]) (by simp [hsre]; linarith [hσ.2])
      (by simp [hsim, abs_mul]; linarith)
    simpa [hsim, abs_mul] using this
  have hPb : ‖(badProd N s)⁻¹‖ ≤ Q := by
    rw [norm_inv, hQ]
    exact inv_anti₀ (pow_pos hq0 _) (norm_badProd_ge N (σ := 1) (by norm_num)
      (by rw [hsre]; linarith [hσ.1]))
  have hZb' : ‖invRiemannZeta (2 * s - 1)‖ ≤ CZ * 2 ^ AZ * |t| ^ AZ := by
    have := hZb (2 * s - 1) (by simp [hsre]; linarith [hσ.1]) (by simp [hsre]; linarith [hσ.2])
      (by simp [hsim, abs_mul]; linarith)
    have h2 : |(2 * s - 1).im| = 2 * |t| := by simp [hsim, abs_mul]
    rw [h2, Real.mul_rpow (by norm_num) ht0.le] at this
    linarith
  -- combine
  have hexp : Real.exp (-(Real.pi / 2) * |t|) ^ 2 * Real.exp (c * (2 * |t|)) =
      Real.exp (-δ * |t|) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, hδ]; congr 1; push_cast; ring
  have hpow : (|t| ^ A) ^ 2 * |t| ^ AZ * |t| ^ (k : ℝ) = |t| ^ B := by
    rw [← Real.rpow_natCast (|t| ^ A) 2, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0,
      ← Real.rpow_add ht0, hB]
    congr 1; push_cast; ring
  have hkey := hT₀ |t| htT
  have hnorm : ‖(M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s‖ ≤
      KM * (CΓ * |t| ^ A * Real.exp (-(Real.pi / 2) * |t|)) ^ 2 *
        (CS * Real.exp (c * (2 * |t|)) * Q * (CZ * 2 ^ AZ * |t| ^ AZ)) := by
    simp only [hΨ', hg, norm_mul, norm_pow]
    gcongr
  have hk : ‖(M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s‖ * |t| ^ k ≤
      KM * CΓ ^ 2 * CS * Q * (CZ * 2 ^ AZ) * (|t| ^ B * Real.exp (-δ * |t|)) := by
    calc ‖(M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s‖ * |t| ^ k
        ≤ KM * (CΓ * |t| ^ A * Real.exp (-(Real.pi / 2) * |t|)) ^ 2 *
            (CS * Real.exp (c * (2 * |t|)) * Q * (CZ * 2 ^ AZ * |t| ^ AZ)) * |t| ^ k :=
          mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = KM * CΓ ^ 2 * CS * Q * (CZ * 2 ^ AZ) *
            ((|t| ^ A) ^ 2 * |t| ^ AZ * |t| ^ (k : ℝ) *
              (Real.exp (-(Real.pi / 2) * |t|) ^ 2 * Real.exp (c * (2 * |t|)))) := by
          rw [Real.rpow_natCast]; ring
      _ = _ := by rw [hpow, hexp]
  have hconst : 0 ≤ KM * CΓ ^ 2 * CS * Q * (CZ * 2 ^ AZ) := by
    have : 0 ≤ KM := by rw [hKM]; positivity
    positivity
  calc ‖(M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s‖ * |t| ^ k
      ≤ KM * CΓ ^ 2 * CS * Q * (CZ * 2 ^ AZ) * (|t| ^ B * Real.exp (-δ * |t|)) := hk
    _ ≤ KM * CΓ ^ 2 * CS * Q * (CZ * 2 ^ AZ) * 1 := mul_le_mul_of_nonneg_left hkey hconst
    _ = _ := mul_one _

end MetaMathlibExt
