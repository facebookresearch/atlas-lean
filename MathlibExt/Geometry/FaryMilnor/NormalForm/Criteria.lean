/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Isotopy

/-!
# Criteria for `C¹` isotopies of closed curves of the form `cos t • a + g t`

A curve `t ↦ cos t • a + g t` with `g t ⊥ a` meets each level of the height `⟪a, ·⟫` only at
`t` and `-t`, so it is injective on `[0, 2π)` once `g t ≠ g (-t)` for `t ∉ πℤ`, and regular once
`g' t ≠ 0` for `t ∈ πℤ`. These criteria give `C¹` isotopies of closed curves, in particular the
isotopies between ellipses `cos t • a + sin t • b` with `a ⊥ b`, and an isotopy from every circle
`cos t • (-e) + sin t • f` with suitable `f ⊥ e` to the standard circle.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor.NormalForm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ### Periodicity and parity -/

/-- The period `2π` is positive. -/
theorem period_pos : 0 < period := by
  unfold period
  positivity

/-- A vector equal to its negative is zero. -/
theorem eq_zero_of_eq_neg {v : F} (h : v = -v) : v = 0 := by
  have h2 : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    nth_rw 2 [h]
    exact add_neg_cancel v
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- If `sin t = 0`, then `-t` differs from `t` by an integer multiple of the period. -/
theorem exists_int_neg_eq_of_sin_eq_zero {t : ℝ} (h : Real.sin t = 0) :
    ∃ k : ℤ, -t = t + k * period := by
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 h
  exact ⟨-n, by simp only [period, Int.cast_neg]; ring⟩

/-- A `2π`-periodic function takes the same value at `t` and `-t` when `sin t = 0`. -/
theorem periodic_eq_neg_of_sin_eq_zero {α : Type*} {f : ℝ → α} (hf : Periodic f period) {t : ℝ}
    (h : Real.sin t = 0) : f (-t) = f t := by
  obtain ⟨k, hk⟩ := exists_int_neg_eq_of_sin_eq_zero h
  rw [hk]
  exact hf.int_mul k t

/-- An odd `2π`-periodic function vanishes where `sin` does. -/
theorem eq_zero_of_odd_of_periodic {f : ℝ → F} (hodd : ∀ t, f (-t) = -f t)
    (hf : Periodic f period) {t : ℝ} (h : Real.sin t = 0) : f t = 0 := by
  have h1 := periodic_eq_neg_of_sin_eq_zero hf h
  rw [hodd] at h1
  exact eq_zero_of_eq_neg h1.symm

/-- The derivative of a `2π`-periodic function is `2π`-periodic. -/
theorem periodic_deriv {f : ℝ → F} (hf : Periodic f period) : Periodic (deriv f) period := by
  intro t
  have h : (fun x => f (x + period)) = f := funext hf
  rw [← deriv_comp_add_const, h]

/-- The derivative of an even function is odd. -/
theorem deriv_neg_of_even {f : ℝ → F} (heven : ∀ t, f (-t) = f t) (t : ℝ) :
    deriv f (-t) = -deriv f t := by
  have h : (fun x => f (-x)) = f := funext heven
  have h2 := deriv_comp_neg (f := f) (x := -t)
  rw [h, neg_neg] at h2
  exact h2

/-- The derivative of an odd function is even. -/
theorem deriv_neg_of_odd {f : ℝ → F} (hodd : ∀ t, f (-t) = -f t) (t : ℝ) :
    deriv f (-t) = deriv f t := by
  have h : (fun x => f (-x)) = fun x => -f x := funext hodd
  have h2 := deriv_comp_neg (f := f) (x := t)
  rw [h, deriv.fun_neg] at h2
  exact neg_injective h2.symm

/-- The derivative of an even `2π`-periodic function vanishes where `sin` does. -/
theorem deriv_eq_zero_of_even_of_periodic {f : ℝ → F} (heven : ∀ t, f (-t) = f t)
    (hf : Periodic f period) {t : ℝ} (h : Real.sin t = 0) : deriv f t = 0 := by
  have h1 := deriv_neg_of_even heven t
  rw [periodic_eq_neg_of_sin_eq_zero (periodic_deriv hf) h] at h1
  exact eq_zero_of_eq_neg h1

/-- `cos t ≠ 0` where `sin t = 0`. -/
theorem cos_ne_zero_of_sin_eq_zero {t : ℝ} (h : Real.sin t = 0) : Real.cos t ≠ 0 := by
  intro hc
  have := Real.sin_sq_add_cos_sq t
  rw [h, hc] at this
  norm_num at this

/-- The only zeros of `sin` in `[0, 2π)` are `0` and `π`. -/
theorem eq_zero_or_eq_pi_of_sin_eq_zero {x : ℝ} (hx : x ∈ Ico 0 period)
    (h : Real.sin x = 0) : x = 0 ∨ x = π := by
  obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 h
  simp only [period, mem_Ico] at hx
  have h0 : (0 : ℝ) ≤ n := by
    by_contra h'
    push Not at h'
    nlinarith [Real.pi_pos]
  have h2 : (n : ℝ) < 2 := by
    by_contra h'
    push Not at h'
    nlinarith [Real.pi_pos]
  have h0' : (0 : ℤ) ≤ n := by exact_mod_cast h0
  have h2' : n < 2 := by exact_mod_cast h2
  interval_cases n <;> simp

/-- Two points of `[0, 2π)` that differ by an integer multiple of the period are equal. -/
theorem eq_of_mem_Ico_of_eq_add {x y : ℝ} (hx : x ∈ Ico 0 period) (hy : y ∈ Ico 0 period)
    (k : ℤ) (h : y = x + k * period) : y = x := by
  have e1 : toIcoMod period_pos 0 y = y := (toIcoMod_eq_self period_pos).2 (by simpa using hy)
  have e2 : toIcoMod period_pos 0 x = x := (toIcoMod_eq_self period_pos).2 (by simpa using hx)
  rw [← e1, ← e2, h, ← zsmul_eq_mul, toIcoMod_add_zsmul]

/-- For a `2π`-periodic map injective on `[0, 2π)`, two times with the same value differ by an
integer multiple of the period. -/
theorem exists_int_of_injOn {α : Type*} {r : ℝ → α} (hp : Periodic r period)
    (hinj : InjOn r (Ico 0 period)) {x y : ℝ} (h : r x = r y) :
    ∃ k : ℤ, y = x + k * period := by
  have hmod : ∀ z, r (toIcoMod period_pos 0 z) = r z := fun z => by
    rw [← self_sub_toIcoDiv_zsmul]
    exact hp.sub_zsmul_eq _
  have hmem : ∀ z, toIcoMod period_pos 0 z ∈ Ico 0 period := fun z => by
    simpa using toIcoMod_mem_Ico period_pos 0 z
  have := hinj (hmem x) (hmem y) (by rw [hmod, hmod, h])
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod period_pos).1 this
  exact ⟨n, by rw [← zsmul_eq_mul, ← hn]; ring⟩

/-! ### Curves `cos t • a + g t` -/

/-- A curve `cos t • a + g t` with `a ≠ 0`, `g t ⊥ a`, `g` `2π`-periodic and `g t ≠ g (-t)`
whenever `sin t ≠ 0` is injective on `[0, 2π)`. -/
theorem injOn_cos_smul_add {a : Space} (ha : a ≠ 0) {g : ℝ → Space}
    (horth : ∀ t, inner ℝ a (g t) = 0) (hper : Periodic g period)
    (hodd : ∀ t, Real.sin t ≠ 0 → g t ≠ g (-t)) :
    InjOn (fun t => Real.cos t • a + g t) (Ico 0 period) := by
  intro x hx y hy hxy
  simp only at hxy
  have hcos : Real.cos x = Real.cos y := by
    have h := congrArg (inner ℝ a) hxy
    simp only [inner_add_right, inner_smul_right, horth, add_zero] at h
    exact mul_right_cancel₀ (inner_self_ne_zero.2 ha) h
  have hg : g x = g y := by
    rw [hcos] at hxy
    exact add_left_cancel hxy
  by_cases hs : Real.sin x = 0
  · have hsy : Real.sin y = 0 := by
      have h1 := Real.sin_sq_add_cos_sq x
      have h2 := Real.sin_sq_add_cos_sq y
      rw [hs, hcos] at h1
      nlinarith
    rcases eq_zero_or_eq_pi_of_sin_eq_zero hx hs with rfl | rfl <;>
      rcases eq_zero_or_eq_pi_of_sin_eq_zero hy hsy with rfl | rfl <;>
      first | rfl | norm_num at hcos
  · obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.1 hcos
    · exact (eq_of_mem_Ico_of_eq_add hx hy k (by rw [hk]; simp only [period]; ring)).symm
    · exfalso
      apply hodd x hs
      rw [hg, hk, ← hper.int_mul k (-x)]
      congr 1
      simp only [period]
      ring

/-- A derivative of a curve orthogonal to a fixed vector is orthogonal to it. -/
theorem inner_deriv_eq_zero {a : Space} {g : ℝ → Space} (hg : Differentiable ℝ g)
    (horth : ∀ t, inner ℝ a (g t) = 0) (t : ℝ) : inner ℝ a (deriv g t) = 0 := by
  have h1 := (innerSL ℝ a).hasFDerivAt.comp_hasDerivAt t (hg t).hasDerivAt
  have h2 : (innerSL ℝ a) ∘ g = fun _ => (0 : ℝ) := funext fun t => by simpa using horth t
  rw [h2] at h1
  simpa using h1.unique (hasDerivAt_const t 0)

/-- The derivative of `cos t • a + g t`. -/
theorem deriv_cos_smul_add {a : F} {g : ℝ → F} {t : ℝ} (hg : DifferentiableAt ℝ g t) :
    deriv (fun t => Real.cos t • a + g t) t = -Real.sin t • a + deriv g t :=
  (((Real.hasDerivAt_cos t).smul_const a).add hg.hasDerivAt).deriv

/-- The derivative of `sin t • v t`. -/
theorem deriv_sin_smul {v : ℝ → F} {t : ℝ} (hv : DifferentiableAt ℝ v t) :
    deriv (fun t => Real.sin t • v t) t = Real.sin t • deriv v t + Real.cos t • v t :=
  ((Real.hasDerivAt_sin t).smul hv.hasDerivAt).deriv

/-- A curve `cos t • a + g t` with `a ≠ 0`, `g` differentiable, `g t ⊥ a` and `g' t ≠ 0` whenever
`sin t = 0` is regular. -/
theorem deriv_cos_smul_add_ne_zero {a : Space} (ha : a ≠ 0) {g : ℝ → Space}
    (hg : Differentiable ℝ g) (horth : ∀ t, inner ℝ a (g t) = 0)
    (hreg : ∀ t, Real.sin t = 0 → deriv g t ≠ 0) (t : ℝ) :
    deriv (fun t => Real.cos t • a + g t) t ≠ 0 := by
  rw [deriv_cos_smul_add (hg t)]
  by_cases hs : Real.sin t = 0
  · simpa [hs] using hreg t hs
  · intro h
    have := congrArg (inner ℝ a) h
    rw [inner_add_right, inner_smul_right, inner_deriv_eq_zero hg horth, inner_zero_right,
      add_zero] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hs (neg_eq_zero.1 h1)
    · exact ha (inner_self_eq_zero.1 h1)

/-! ### Building isotopies -/

/-- The partial derivative in the first variable of a jointly `C¹` map of two real variables is
continuous. -/
theorem continuous_deriv_fst {G : ℝ → ℝ → F} (hG : ContDiff ℝ 1 fun p : ℝ × ℝ => G p.1 p.2) :
    Continuous fun p : ℝ × ℝ => deriv (fun t => G t p.2) p.1 := by
  have key : ∀ p : ℝ × ℝ, deriv (fun t => G t p.2) p.1 =
      fderiv ℝ (fun p : ℝ × ℝ => G p.1 p.2) p (1, 0) := by
    intro p
    have h1 : HasDerivAt (fun t : ℝ => ((t, p.2) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => G p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => G p.1 p.2) p) (p.1, p.2) :=
      ((hG.differentiable one_ne_zero) p).hasFDerivAt
    exact (h2.comp_hasDerivAt p.1 h1).deriv
  simp_rw [key]
  exact (hG.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- A jointly `C¹` family of `2π`-periodic regular curves injective on `[0, 2π)` is a `C¹` isotopy
of closed curves. -/
theorem isC1KnotIsotopy_of_contDiff {H : ℝ → ℝ → Space}
    (hC : ContDiff ℝ 1 fun p : ℝ × ℝ => H p.1 p.2)
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, Periodic (fun t => H t s) period)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, deriv (fun t => H t s) t ≠ 0)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun t => H t s) (Ico 0 period)) :
    IsC1KnotIsotopy H where
  contDiff _ _ := hC.comp (contDiff_id.prodMk contDiff_const)
  continuousOn := hC.continuous.continuousOn
  continuousOn_deriv := (continuous_deriv_fst hC).continuousOn
  periodic := hper
  regular := hreg
  injOn := hinj

/-- **Isotopy criterion.** A jointly `C¹` family `cos t • a s + g t s`, with `a s ≠ 0`,
`g t s ⊥ a s`, `g · s` `2π`-periodic, `g t s ≠ g (-t) s` whenever `sin t ≠ 0` and
`∂ₜ g t s ≠ 0` whenever `sin t = 0`, for `s ∈ [0, 1]`, joins its stage `s = 0` to its stage `s = 1`
by a `C¹` isotopy. -/
theorem c1Isotopic_of_cos_smul_add {a : ℝ → Space} {g : ℝ → ℝ → Space} {r₀ r₁ : ℝ → Space}
    (hC : ContDiff ℝ 1 fun p : ℝ × ℝ => Real.cos p.1 • a p.2 + g p.1 p.2)
    (ha : ∀ s ∈ Icc (0 : ℝ) 1, a s ≠ 0)
    (horth : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, inner ℝ (a s) (g t s) = 0)
    (hper : ∀ s ∈ Icc (0 : ℝ) 1, Periodic (fun t => g t s) period)
    (hodd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, Real.sin t ≠ 0 → g t s ≠ g (-t) s)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, Real.sin t = 0 → deriv (fun t => g t s) t ≠ 0)
    (h₀ : ∀ t, Real.cos t • a 0 + g t 0 = r₀ t) (h₁ : ∀ t, Real.cos t • a 1 + g t 1 = r₁ t) :
    C1Isotopic r₀ r₁ := by
  have hdiff : ∀ s, Differentiable ℝ fun t => g t s := by
    intro s
    have h1 : Differentiable ℝ fun t => Real.cos t • a s + g t s :=
      (hC.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero
    have h2 : Differentiable ℝ fun t => Real.cos t • a s :=
      Real.differentiable_cos.smul_const _
    simpa using h1.sub h2
  refine ⟨fun t s => Real.cos t • a s + g t s, isC1KnotIsotopy_of_contDiff hC ?_ ?_ ?_,
    h₀, h₁⟩
  · intro s hs t
    have h := hper s hs t
    simp only at h ⊢
    rw [h, show period = 2 * π from rfl, Real.cos_add_two_pi]
  · intro s hs t
    exact deriv_cos_smul_add_ne_zero (ha s hs) (hdiff s) (horth s hs) (hreg s hs) t
  · intro s hs
    exact injOn_cos_smul_add (ha s hs) (horth s hs) (hper s hs) (hodd s hs)

/-- **Isotopy of ellipses.** For `C¹` families `a, b` of nonzero orthogonal vectors on `[0, 1]`,
the ellipses `cos t • a s + sin t • b s` form a `C¹` isotopy. -/
theorem c1Isotopic_ellipse {a b r₀ r₁ : ℝ → Space} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (ha0 : ∀ s ∈ Icc (0 : ℝ) 1, a s ≠ 0) (hb0 : ∀ s ∈ Icc (0 : ℝ) 1, b s ≠ 0)
    (hab : ∀ s ∈ Icc (0 : ℝ) 1, inner ℝ (a s) (b s) = 0)
    (h₀ : ∀ t, Real.cos t • a 0 + Real.sin t • b 0 = r₀ t)
    (h₁ : ∀ t, Real.cos t • a 1 + Real.sin t • b 1 = r₁ t) : C1Isotopic r₀ r₁ := by
  refine c1Isotopic_of_cos_smul_add (g := fun t s => Real.sin t • b s) ?_ ha0 ?_ ?_ ?_ ?_ h₀ h₁
  · exact ((Real.contDiff_cos.comp contDiff_fst).smul (ha.comp contDiff_snd)).add
      ((Real.contDiff_sin.comp contDiff_fst).smul (hb.comp contDiff_snd))
  · intro s hs t
    simp [inner_smul_right, hab s hs]
  · intro s _ t
    simp only
    rw [show period = 2 * π from rfl, Real.sin_add_two_pi]
  · intro s hs t ht h
    simp only [Real.sin_neg, neg_smul] at h
    rcases smul_eq_zero.1 (eq_zero_of_eq_neg h) with h1 | h1
    · exact ht h1
    · exact hb0 s hs h1
  · intro s hs t ht
    rw [deriv_sin_smul (v := fun _ => b s) (differentiableAt_const _)]
    simp [ht, cos_ne_zero_of_sin_eq_zero ht, hb0 s hs]

/-- A segment between two unit vectors that are not antipodal avoids `0`. -/
theorem segment_ne_zero {u v : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v) (s : ℝ) :
    (1 - s) • u + s • v ≠ 0 := by
  intro h
  have h1 : (1 - s) • u = -(s • v) := eq_neg_of_add_eq_zero_left h
  have h2 := congrArg norm h1
  rw [norm_neg, norm_smul, norm_smul, hu, hv, mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs] at h2
  have hs : s = 1 / 2 := by
    rcases abs_eq_abs.1 h2 with h | h <;> linarith
  subst hs
  apply huv
  have h3 := congrArg (fun w => (2 : ℝ) • w) h1
  simp only [smul_neg, smul_smul] at h3
  norm_num at h3
  exact h3

/-- Moving the first axis of an ellipse with orthogonal axes along a segment of unit vectors
orthogonal to the second axis is a `C¹` isotopy. -/
theorem c1Isotopic_moveFst {u v b : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ -v)
    (hb : b ≠ 0) (hub : inner ℝ u b = 0) (hvb : inner ℝ v b = 0) :
    C1Isotopic (fun t => Real.cos t • u + Real.sin t • b)
      (fun t => Real.cos t • v + Real.sin t • b) :=
  c1Isotopic_ellipse (a := fun s => (1 - s) • u + s • v) (b := fun _ => b) (by fun_prop)
    contDiff_const (fun s _ => segment_ne_zero hu hv huv s) (fun _ _ => hb)
    (fun s _ => by simp [inner_add_left, inner_smul_left, hub, hvb]) (fun t => by simp)
    (fun t => by simp)

/-- Moving the second axis of an ellipse with orthogonal axes along a segment of unit vectors
orthogonal to the first axis is a `C¹` isotopy. -/
theorem c1Isotopic_moveSnd {a u v : Space} (ha : a ≠ 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u ≠ -v) (hau : inner ℝ a u = 0) (hav : inner ℝ a v = 0) :
    C1Isotopic (fun t => Real.cos t • a + Real.sin t • u)
      (fun t => Real.cos t • a + Real.sin t • v) :=
  c1Isotopic_ellipse (a := fun _ => a) (b := fun s => (1 - s) • u + s • v) contDiff_const
    (by fun_prop) (fun _ _ => ha) (fun s _ => segment_ne_zero hu hv huv s)
    (fun s _ => by simp [inner_add_right, inner_smul_right, hau, hav]) (fun t => by simp)
    (fun t => by simp)

/-! ### The standard circle -/

/-- The `i`-th standard basis vector of `ℝ³`. -/
abbrev stdVec (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- The standard basis vectors of `ℝ³` are unit vectors. -/
theorem norm_stdVec (i : Fin 3) : ‖stdVec i‖ = 1 := by simp

/-- The inner product of two standard basis vectors of `ℝ³`. -/
theorem inner_stdVec (i j : Fin 3) : inner ℝ (stdVec i) (stdVec j) = if i = j then 1 else 0 := by
  simp [EuclideanSpace.inner_single_left, PiLp.single_apply]

/-- The standard circle is `cos t • e₀ + sin t • e₁`. -/
theorem standardCircle_eq (t : ℝ) :
    standardCircle t = Real.cos t • stdVec 0 + Real.sin t • stdVec 1 := by
  ext i
  fin_cases i <;> simp [standardCircle]

/-- Two vectors of `ℝ³` have a common orthogonal unit vector. -/
theorem exists_unit_orthogonal (x y : Space) :
    ∃ w : Space, ‖w‖ = 1 ∧ inner ℝ x w = 0 ∧ inner ℝ y w = 0 := by
  set K := Submodule.span ℝ (Set.range ![x, y])
  have hK : Kᗮ ≠ ⊥ := by
    intro hbot
    have htop : K = ⊤ := Submodule.orthogonal_eq_bot_iff.1 hbot
    have h1 : Module.finrank ℝ K ≤ 2 := by
      have := finrank_range_le_card (R := ℝ) ![x, y]
      rw [Fintype.card_fin] at this
      exact this
    rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
    norm_num at h1
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  refine ⟨(‖w‖⁻¹ : ℝ) • w, norm_smul_inv_norm hw0, ?_, ?_⟩
  · rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (by simp : x ∈ Set.range ![x, y])) hw, mul_zero]
  · rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (by simp : y ∈ Set.range ![x, y])) hw, mul_zero]

/-- **From a circle to the standard circle.** For every unit vector `e` of `ℝ³` there is a unit
vector `f ⊥ e` such that the circle `cos t • (-e) + sin t • f` is `C¹`-isotopic to the standard
circle. -/
theorem exists_c1Isotopic_standardCircle {e : Space} (he : ‖e‖ = 1) :
    ∃ f : Space, ‖f‖ = 1 ∧ inner ℝ e f = 0 ∧
      C1Isotopic (fun t => Real.cos t • (-e) + Real.sin t • f) standardCircle := by
  have hstd : (fun t => Real.cos t • stdVec 0 + Real.sin t • stdVec 1) = standardCircle :=
    funext fun t => (standardCircle_eq t).symm
  have hne : ∀ i j : Fin 3, stdVec i ≠ -stdVec j := by
    intro i j h
    have := congrArg (inner ℝ (stdVec i)) h
    rw [inner_neg_right, inner_stdVec, inner_stdVec, ite_eq_left rfl] at this
    split_ifs at this <;> norm_num at this
  have hnn : ∀ i j : Fin 3, i ≠ j → -stdVec i ≠ -stdVec j := by
    intro i j hij h
    have := congrArg (inner ℝ (stdVec i)) (neg_injective h)
    rw [inner_stdVec, inner_stdVec, ite_eq_left rfl, ite_eq_right hij] at this
    norm_num at this
  have hinn : ∀ i j : Fin 3, i ≠ j → inner ℝ (stdVec i) (stdVec j) = 0 := fun i j hij => by
    rw [inner_stdVec, ite_eq_right hij]
  by_cases h : e = stdVec 0
  · subst h
    refine ⟨stdVec 1, norm_stdVec 1, hinn 0 1 (by decide), ?_⟩
    have h1 := c1Isotopic_moveFst (u := -stdVec 0) (v := stdVec 2) (b := stdVec 1)
      (by rw [norm_neg, norm_stdVec]) (norm_stdVec 2) (hnn 0 2 (by decide))
      (by rw [← norm_ne_zero_iff, norm_stdVec]; norm_num)
      (by rw [inner_neg_left, hinn 0 1 (by decide), neg_zero]) (hinn 2 1 (by decide))
    have h2 := c1Isotopic_moveFst (u := stdVec 2) (v := stdVec 0) (b := stdVec 1)
      (norm_stdVec 2) (norm_stdVec 0) (hne 2 0)
      (by rw [← norm_ne_zero_iff, norm_stdVec]; norm_num)
      (hinn 2 1 (by decide)) (hinn 0 1 (by decide))
    rw [← hstd]
    exact h1.trans h2
  · obtain ⟨w, hw1, hew, h0w⟩ := exists_unit_orthogonal e (stdVec 0)
    set f : Space := if w = -stdVec 1 then stdVec 1 else w with hf
    have hf1 : ‖f‖ = 1 := by rw [hf]; split_ifs <;> simp [hw1]
    have hef : inner ℝ e f = 0 := by
      rw [hf]; split_ifs with hw
      · rw [show stdVec 1 = -w by rw [hw, neg_neg], inner_neg_right, hew, neg_zero]
      · exact hew
    have h0f : inner ℝ (stdVec 0) f = 0 := by
      rw [hf]; split_ifs with hw
      · exact hinn 0 1 (by decide)
      · exact h0w
    have hf2 : f ≠ -stdVec 1 := by
      rw [hf]; split_ifs with hw
      · exact hne 1 1
      · exact hw
    refine ⟨f, hf1, hef, ?_⟩
    have h1 := c1Isotopic_moveFst (u := -e) (v := stdVec 0) (b := f)
      (by rw [norm_neg, he]) (norm_stdVec 0) (fun h' => h (neg_injective h'))
      (by rw [← norm_ne_zero_iff, hf1]; norm_num)
      (by rw [inner_neg_left, hef, neg_zero]) h0f
    have h2 := c1Isotopic_moveSnd (a := stdVec 0) (u := f) (v := stdVec 1)
      (by rw [← norm_ne_zero_iff, norm_stdVec]; norm_num) hf1 (norm_stdVec 1) hf2 h0f
      (hinn 0 1 (by decide))
    rw [← hstd]
    exact h1.trans h2

end MathlibExt.Geometry.FaryMilnor.NormalForm
