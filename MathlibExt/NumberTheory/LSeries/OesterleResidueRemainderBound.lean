/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterlePartialEulerHolomorphic
public import MathlibExt.Analysis.Complex.IndentedPathShift
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Oesterlé's bound for the remainder `J₁(U)`

Let `d ≥ 1` and `M > 0`, let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2), let
`0 < η ≤ 1/4` and `η' > 0`, and let `Ψ` be complex differentiable on a set `V` containing the
half-plane `Re s ≥ 1` and the indented path `Δ` with apex `1`
(`RectilinearRectangle.indentedPathIntegral`), with `γΨ` of rapid decay in the vertical strips of
`Re s ≥ 1` (`γ(s) = M^s Γ(s)²`). With
`J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi` and
`c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π`, Oesterlé's (3.2.2) is `|J₁(U)| ≤ c₃ sup_Δ |G(U, s)|`
(`MetaMathlibExt.OesterleFundamentalIdentity.norm_residueRemainder_le`, for every bound of
`|G(U, s)|` on `Δ`, and with the supremum and the convergence of all five pieces of `c₃` in
`MetaMathlibExt.OesterleFundamentalIdentity.norm_residueRemainder_le_sSup`). The bound uses
`d ≥ 1`: on `Δ`, `Re s ≤ 1`, so `|d^{s-1}| ≤ 1`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex Set MeasureTheory intervalIntegral
open scoped Interval

variable {α β α' β' : ℕ → ℂ}

/-- The integrand `d^{s-1} γ(s) Ψ(s) H(s) (s - 1)^{-3}` of Oesterlé's §3, with `γ(s) = M^s Γ(s)²`,
as a function on the plane. At `s = 1` the factor `((s - 1)^3)⁻¹` is `0`, so the integrand is `0`
there. -/
noncomputable def residueIntegrand (d M : ℝ) (Ψ' H : ℂ → ℂ) (s : ℂ) : ℂ :=
  (d : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2) * Ψ' s * H s * ((s - 1) ^ 3)⁻¹

/-- The points of the indented path `Δ` with apex `1`: the half-lines `{1 + it : |t| ≥ η'}` and
the segments `[1 - η, 1] ± iη'` and `1 - η + i[-η', η']`. This is the path of Oesterlé's §3.2 for
`η, η' > 0`; for other values the sets are still defined, and a segment with reversed endpoints is
empty. -/
def indentedPath (η η' : ℝ) : Set ℂ :=
  {s | s.re = 1 ∧ η' ≤ |s.im|} ∪ (Icc (1 - η) 1 ×ℂ {-η', η'}) ∪ ({1 - η} ×ℂ Icc (-η') η')

/-- `(2πi)⁻¹` times the integral of `d^{s-1} γ(s) Ψ(s) H(s) (s - 1)^{-3}` over the indented path
(`RectilinearRectangle.indentedPathIntegral`). For `η, η' > 0` and `H = G(U, ·)` this is Oesterlé's
`J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi`. A half-line piece whose integrand is
not integrable contributes `0`, by the convention of the Bochner integral. -/
noncomputable def residueRemainder (d M : ℝ) (Ψ' H : ℂ → ℂ) (η η' : ℝ) : ℂ :=
  (2 * Real.pi * I)⁻¹ *
    RectilinearRectangle.indentedPathIntegral (residueIntegrand d M Ψ' H) 1 η η'

/-- `(2π)⁻¹` times the sum of five integrals of `|γ(s) Ψ(s) (s - 1)^{-3}|`, with `γ(s) = M^s Γ(s)²`:
over `t ≤ -η'` and `t ≥ η'` at `s = 1 + it`, over `x` from `1 - η` to `1` at `s = x ∓ iη'`, and
over `y` from `-η'` to `η'` at `s = 1 - η + iy`. The three segment terms are interval integrals,
signed by the order of their endpoints. For `η, η' > 0` every term is nonnegative and the sum is
Oesterlé's `c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π`; otherwise it need not be. A half-line
integral of a non-integrable function is `0`, by the convention of the Bochner integral. -/
noncomputable def residueRemainderConst (M : ℝ) (Ψ' : ℂ → ℂ) (η η' : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ((∫ t in Iic (-η'), ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) +
      (∫ t in Ici η', ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) +
      (∫ x in (1 - η)..1, ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (x + ((-η' : ℝ) : ℂ) * I)‖) +
      (∫ y in (-η')..η', ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 - η : ℝ) : ℂ) + y * I)‖) +
      ∫ x in (1 - η)..1, ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (x + η' * I)‖)

-- A segment integral bounded through a pointwise bound by `‖v‖ B`.
private lemma norm_intervalIntegral_le_mul {u v : ℝ → ℂ} {a b B : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hb : ∀ x ∈ Icc a b, ‖u x‖ ≤ ‖v x‖ * B) :
    ‖∫ x in a..b, u x‖ ≤ (∫ x in a..b, ‖v x‖) * B := by
  rw [← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    (integral_mono_on hab ?_ ?_ hb)
  · exact (hu.norm).intervalIntegrable_of_Icc hab
  · exact (hv.norm.mul continuousOn_const).intervalIntegrable_of_Icc hab

-- A half-line integral bounded through a pointwise bound by `‖v‖ B`.
private lemma norm_setIntegral_le_mul {u v : ℝ → ℂ} {S : Set ℝ} {B : ℝ} (hS : MeasurableSet S)
    (hv : IntegrableOn (fun t => ‖v t‖) S) (hb : ∀ t ∈ S, ‖u t‖ ≤ ‖v t‖ * B) :
    ‖∫ t in S, u t‖ ≤ (∫ t in S, ‖v t‖) * B := by
  rw [← MeasureTheory.integral_mul_const]
  exact MeasureTheory.norm_integral_le_of_norm_le (hv.mul_const B)
    ((ae_restrict_iff' hS).2 (ae_of_all _ hb))

-- The points of `Δ` are not `1` and have real part in `[1 - η, 1]`.
private lemma indentedPath_facts {η η' : ℝ} (hη : 0 < η) (hη' : 0 < η') :
    ∀ s ∈ indentedPath η η', s ≠ 1 ∧ 1 - η ≤ s.re ∧ s.re ≤ 1 := by
  rintro s ((⟨hre, him⟩ | hs) | hs)
  · refine ⟨fun h => ?_, by linarith, hre.le⟩
    rw [h] at him; simp at him; linarith
  · rw [Complex.mem_reProdIm] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    refine ⟨fun h => ?_, h1, h2⟩
    rw [h, one_im, mem_insert_iff, mem_singleton_iff] at h3
    rcases h3 with h3 | h3 <;> linarith
  · rw [Complex.mem_reProdIm] at hs
    obtain ⟨h1, -⟩ := hs
    rw [mem_singleton_iff] at h1
    refine ⟨fun h => ?_, h1.ge, by linarith⟩
    rw [h] at h1; simp at h1; linarith

-- `Γ` is continuous on the right half-plane.
private lemma continuousAt_Gamma_of_re_pos {s : ℂ} (hs : 0 < s.re) : ContinuousAt Gamma s :=
  (differentiableAt_Gamma s fun m h => by
    have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    ).continuousAt

-- The kernel `γ(s) Ψ(s) (s - 1)^{-3}` of `c₃` is continuous on `Δ`.
private lemma continuousOn_residueKernel {M : ℝ} (hM : 0 < M) {η η' : ℝ} (hη : 0 < η)
    (hη4 : η ≤ 1 / 4) (hη' : 0 < η') {V : Set ℂ} {Ψ' : ℂ → ℂ} (hΔ : indentedPath η η' ⊆ V)
    (hΨ' : DifferentiableOn ℂ Ψ' V) :
    ContinuousOn (fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
      (indentedPath η η') := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hΔpt := indentedPath_facts hη hη'
  refine (((continuous_id.const_cpow (Or.inl hM0)).continuousOn.mul
    (fun s hs => ((continuousAt_Gamma_of_re_pos
      (by linarith [(hΔpt s hs).2.1])).pow 2).continuousWithinAt)).mul
    (hΨ'.continuousOn.mono hΔ)).mul ?_
  exact ((continuous_id.sub continuous_const).pow 3).continuousOn.inv₀ fun s hs =>
    pow_ne_zero 3 (sub_ne_zero.2 (hΔpt s hs).1)

/-- **Oesterlé's bound for `J₁(U)`.** Let `d ≥ 1` and `M > 0`, let `α_p, β_p, α'_p, β'_p` be complex
numbers with `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` for every prime `p` (Oesterlé's condition (C2)),
let `G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` and, for a
real number `U`, `G(U, s) = ∏_{p<U} G_p(s)`. Let `0 < η ≤ 1/4` and `η' > 0`, and let `Ψ` be complex
differentiable on a set `V` containing the half-plane `Re s ≥ 1` and the indented path `Δ` with
apex `1`, with `γΨ` of rapid decay in the vertical strips of `Re s ≥ 1` (`γ(s) = M^s Γ(s)²`). Then
the integrand `|γ(s) Ψ(s) (s - 1)^{-3}|` of `c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π` is
integrable on the two half-lines of `Δ`, and (3.2.2) `|J₁(U)| ≤ c₃ B` holds for every bound `B` of
`|G(U, s)|` on `Δ`, where `J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (`c₃` and (3.2.2)). -/
theorem norm_residueRemainder_le
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) {d M : ℝ} (hd : 1 ≤ d) (hM : 0 < M) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hη' : 0 < η') {V : Set ℂ} {Ψ' : ℂ → ℂ} (hsub : {s : ℂ | 1 ≤ s.re} ⊆ V)
    (hΔ : indentedPath η η' ⊆ V) (hΨ' : DifferentiableOn ℂ Ψ' V)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1)) :
    IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) (Iic (-η')) ∧
      IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 : ℝ) : ℂ) + t * I)‖) (Ici η') ∧
      ∀ B : ℝ, (∀ s ∈ indentedPath η η', ‖partialEuler α β α' β' U s‖ ≤ B) →
        ‖residueRemainder d M Ψ' (partialEuler α β α' β' U) η η'‖ ≤
          residueRemainderConst M Ψ' η η' * B := by
  set g : ℂ → ℂ := fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹ with hg
  set G := partialEuler α β α' β' U
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  -- points of `Δ`
  have hΔpt : ∀ s ∈ indentedPath η η', s ≠ 1 ∧ 1 / 2 < s.re ∧ s.re ≤ 1 := fun s hs =>
    have h := indentedPath_facts hη hη' s hs
    ⟨h.1, by linarith [h.2.1], h.2.2⟩
  have hGamma : ∀ s : ℂ, 0 < s.re → ContinuousAt Gamma s := fun _ hs =>
    continuousAt_Gamma_of_re_pos hs
  have hgc : ContinuousOn g (indentedPath η η') :=
    continuousOn_residueKernel hM hη hη4 hη' hΔ hΨ'
  have hGc : ContinuousOn G (indentedPath η η') :=
    (partialEuler_holomorphic hC2 U).1.continuousOn.mono fun s hs => (hΔpt s hs).2.1
  have hfc : ContinuousOn (residueIntegrand d M Ψ' G) (indentedPath η η') := by
    have h1 : ContinuousOn (fun s : ℂ => (d : ℂ) ^ (s - 1)) (indentedPath η η') :=
      ((continuous_id.sub continuous_const).const_cpow
        (Or.inl (by exact_mod_cast (by linarith : (0 : ℝ) < d).ne'))).continuousOn
    have e : residueIntegrand d M Ψ' G = fun s => (d : ℂ) ^ (s - 1) * G s * g s := by
      funext s; simp only [residueIntegrand, hg]; ring
    rw [e]
    exact (h1.mul hGc).mul hgc
  -- the pointwise bound on `Δ`
  have hpt : ∀ B : ℝ, (∀ s ∈ indentedPath η η', ‖G s‖ ≤ B) → ∀ s ∈ indentedPath η η',
      ‖residueIntegrand d M Ψ' G s‖ ≤ ‖g s‖ * B := by
    intro B hB s hs
    have hdpow : ‖(d : ℂ) ^ (s - 1)‖ ≤ 1 := by
      rw [norm_cpow_eq_rpow_re_of_pos (by linarith)]
      exact Real.rpow_le_one_of_one_le_of_nonpos hd (by simp; linarith [(hΔpt s hs).2.2])
    have e : residueIntegrand d M Ψ' G s = (d : ℂ) ^ (s - 1) * G s * g s := by
      simp only [residueIntegrand, hg]; ring
    rw [e, norm_mul, norm_mul]
    have := hB s hs
    calc ‖(d : ℂ) ^ (s - 1)‖ * ‖G s‖ * ‖g s‖ ≤ 1 * B * ‖g s‖ := by gcongr
      _ = ‖g s‖ * B := by ring
  -- integrability of `‖g‖` on the half-lines
  have hline : Continuous fun t : ℝ => (M : ℂ) ^ (((1 : ℝ) : ℂ) + t * I) *
      Gamma (((1 : ℝ) : ℂ) + t * I) ^ 2 * Ψ' (((1 : ℝ) : ℂ) + t * I) := by
    refine ((continuous_line 1).const_cpow (Or.inl hM0)).mul ?_ |>.mul ?_
    · exact continuous_iff_continuousAt.2 fun t =>
        ((hGamma _ (by simp)).comp (continuous_line 1).continuousAt).pow 2
    · exact hΨ'.continuousOn.comp_continuous (continuous_line 1) fun t => hsub (by simp)
  obtain ⟨C, T, hCT⟩ := hdec 2 1 1 (by simp)
  have hint := integrable_of_decay hline fun t ht => hCT 1 ⟨le_rfl, le_rfl⟩ t ht
  have hhalf : ∀ S : Set ℝ, MeasurableSet S → (∀ t ∈ S, η' ≤ |t|) →
      IntegrableOn (fun t : ℝ => ‖g (((1 : ℝ) : ℂ) + t * I)‖) S := by
    intro S hS hSt
    refine (hint.norm.const_mul (η' ^ 3)⁻¹).integrableOn.mono' ?_
      ((ae_restrict_iff' hS).2 (ae_of_all _ fun t ht => ?_))
    · refine ContinuousOn.aestronglyMeasurable ?_ hS
      refine ContinuousOn.norm (hgc.comp (continuous_line 1).continuousOn fun t ht => ?_)
      left; left
      exact ⟨by simp, by simpa using hSt t ht⟩
    · have ht' := hSt t ht
      have hpos : 0 < |t| := lt_of_lt_of_le hη' ht'
      simp only [norm_norm, hg, norm_mul, norm_inv, norm_pow]
      have hn : ‖((1 : ℝ) : ℂ) + t * I - 1‖ = |t| := by
        simp [Complex.norm_I]
      rw [hn]
      have h3 : (|t| ^ 3)⁻¹ ≤ (η' ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hη'.le ht' 3)
      rw [mul_comm ((η' ^ 3)⁻¹)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hIic := hhalf (Iic (-η')) measurableSet_Iic fun t ht => by
    rw [abs_of_neg (by linarith [mem_Iic.1 ht])]; linarith [mem_Iic.1 ht]
  have hIci := hhalf (Ici η') measurableSet_Ici fun t ht => (mem_Ici.1 ht).trans (le_abs_self t)
  refine ⟨hIic, hIci, fun B hB => ?_⟩
  have hp := hpt B hB
  -- membership of the parametrized pieces in `Δ`
  have m1 : ∀ t ∈ Iic (-η'), ((1 : ℝ) : ℂ) + t * I ∈ indentedPath η η' := fun t ht => by
    left; left
    refine ⟨by simp, ?_⟩
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, zero_add,
      add_zero]
    rw [abs_of_neg (by linarith [mem_Iic.1 ht])]; linarith [mem_Iic.1 ht]
  have m2 : ∀ t ∈ Ici η', ((1 : ℝ) : ℂ) + t * I ∈ indentedPath η η' := fun t ht => by
    left; left
    refine ⟨by simp, ?_⟩
    simpa using (mem_Ici.1 ht).trans (le_abs_self t)
  have m3 : ∀ y ∈ ({-η', η'} : Set ℝ), ∀ x ∈ Icc (1 - η) 1, (x : ℂ) + y * I ∈ indentedPath η η' :=
    fun y hy x hx => by
      left; right
      rw [Complex.mem_reProdIm]
      exact ⟨by simpa using hx, by simpa using hy⟩
  have m4 : ∀ y ∈ Icc (-η') η', ((1 - η : ℝ) : ℂ) + y * I ∈ indentedPath η η' := fun y hy => by
    right
    rw [Complex.mem_reProdIm]
    simpa using hy
  have hseg : ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → Continuous p →
      (∀ x ∈ Icc a b, p x ∈ indentedPath η η') →
      ‖∫ x in a..b, residueIntegrand d M Ψ' G (p x)‖ ≤ (∫ x in a..b, ‖g (p x)‖) * B :=
    fun p a b hab hpc hpm => norm_intervalIntegral_le_mul hab
      (hfc.comp hpc.continuousOn hpm) (hgc.comp hpc.continuousOn hpm) fun x hx => hp _ (hpm x hx)
  have e1 := norm_setIntegral_le_mul (u := fun t : ℝ => residueIntegrand d M Ψ' G
    (((1 : ℝ) : ℂ) + t * I)) measurableSet_Iic hIic fun t ht => hp _ (m1 t ht)
  have e2 := norm_setIntegral_le_mul (u := fun t : ℝ => residueIntegrand d M Ψ' G
    (((1 : ℝ) : ℂ) + t * I)) measurableSet_Ici hIci fun t ht => hp _ (m2 t ht)
  have e3 := hseg (fun x : ℝ => (x : ℂ) + ((-η' : ℝ) : ℂ) * I) (1 - η) 1 (by linarith)
    (by fun_prop) fun x hx => m3 (-η') (by simp) x hx
  have e4 := hseg (fun y : ℝ => ((1 - η : ℝ) : ℂ) + y * I) (-η') η' (by linarith)
    (by fun_prop) m4
  have e5 := hseg (fun x : ℝ => (x : ℂ) + η' * I) (1 - η) 1 (by linarith)
    (by fun_prop) fun x hx => m3 η' (by simp) x hx
  simp only [residueRemainder, residueRemainderConst, RectilinearRectangle.indentedPathIntegral]
  rw [norm_mul, norm_inv, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Complex.norm_two]
  have hpos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hpos.le
  have hsum := norm_add_le (I * ((∫ t in Iic (-η'), residueIntegrand d M Ψ' G
      (((1 : ℝ) : ℂ) + t * I)) + ∫ t in Ici η', residueIntegrand d M Ψ' G
      (((1 : ℝ) : ℂ) + t * I)))
    (-(∫ x in (1 - η)..1, residueIntegrand d M Ψ' G (x + ((-η' : ℝ) : ℂ) * I)) +
      I * (∫ y in (-η')..η', residueIntegrand d M Ψ' G (((1 - η : ℝ) : ℂ) + y * I)) +
      ∫ x in (1 - η)..1, residueIntegrand d M Ψ' G (x + η' * I))
  have h1 := norm_add_le (∫ t in Iic (-η'), residueIntegrand d M Ψ' G (((1 : ℝ) : ℂ) + t * I))
    (∫ t in Ici η', residueIntegrand d M Ψ' G (((1 : ℝ) : ℂ) + t * I))
  have h2 := norm_add₃_le (a := -(∫ x in (1 - η)..1, residueIntegrand d M Ψ' G
      (x + ((-η' : ℝ) : ℂ) * I)))
    (b := I * (∫ y in (-η')..η', residueIntegrand d M Ψ' G (((1 - η : ℝ) : ℂ) + y * I)))
    (c := ∫ x in (1 - η)..1, residueIntegrand d M Ψ' G (x + η' * I))
  rw [norm_mul, norm_I, one_mul] at hsum
  rw [norm_neg, norm_mul, norm_I, one_mul] at h2
  simp only [hg] at e1 e2 e3 e4 e5 ⊢
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB _ (m2 η' (mem_Ici.2 le_rfl)))
  nlinarith [e1, e2, e3, e4, e5, hsum, h1, h2]

/-- **Oesterlé's bound for `J₁(U)`, supremum form.** Let `d ≥ 1` and `M > 0`, let
`α_p, β_p, α'_p, β'_p` be complex numbers with `|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p` for every prime
`p` (Oesterlé's condition (C2)), let
`G_p(s) = (1 + α_p p^{-s})(1 + β_p p^{-s}) / ((1 + α'_p p^{-s})(1 + β'_p p^{-s}))` and, for a
real number `U`, `G(U, s) = ∏_{p<U} G_p(s)`. Let `0 < η ≤ 1/4` and `η' > 0`, and let `Ψ` be complex
differentiable on a set `V` containing the half-plane `Re s ≥ 1` and the indented path `Δ` with
apex `1`, with `γΨ` of rapid decay in the vertical strips of `Re s ≥ 1` (`γ(s) = M^s Γ(s)²`). Then
each of the five integrals defining `c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π` converges (on the
two half-lines and the three segments of `Δ`), `|G(U, ·)|` is bounded on `Δ`, and (3.2.2)
$$|J_1(U)| \le c_3 \sup_{s \in \Delta} |G(U, s)|,$$
where `J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (`c₃` and (3.2.2)). -/
theorem norm_residueRemainder_le_sSup
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    (U : ℝ) {d M : ℝ} (hd : 1 ≤ d) (hM : 0 < M) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hη' : 0 < η') {V : Set ℂ} {Ψ' : ℂ → ℂ} (hsub : {s : ℂ | 1 ≤ s.re} ⊆ V)
    (hΔ : indentedPath η η' ⊆ V) (hΨ' : DifferentiableOn ℂ Ψ' V)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1)) :
    IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) (Iic (-η')) ∧
      IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 : ℝ) : ℂ) + t * I)‖) (Ici η') ∧
      IntervalIntegrable (fun x : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (x + ((-η' : ℝ) : ℂ) * I)‖) volume (1 - η) 1 ∧
      IntervalIntegrable (fun y : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 - η : ℝ) : ℂ) + y * I)‖) volume (-η') η' ∧
      IntervalIntegrable (fun x : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (x + η' * I)‖) volume (1 - η) 1 ∧
      BddAbove ((fun s => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') ∧
      ‖residueRemainder d M Ψ' (partialEuler α β α' β' U) η η'‖ ≤
        residueRemainderConst M Ψ' η η' *
          sSup ((fun s => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') := by
  obtain ⟨hIic, hIci, hle⟩ := norm_residueRemainder_le hC2 U hd hM hη hη4 hη' hsub hΔ hΨ' hdec
  have hΔpt := indentedPath_facts hη hη'
  have hgc := continuousOn_residueKernel hM hη hη4 hη' hΔ hΨ'
  have hseg : ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → Continuous p →
      (∀ x ∈ Icc a b, p x ∈ indentedPath η η') →
      IntervalIntegrable (fun x => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (p x)‖) volume a b :=
    fun p a b hab hpc hpm => (hgc.comp hpc.continuousOn hpm).norm.intervalIntegrable_of_Icc hab
  have m3 : ∀ y ∈ ({-η', η'} : Set ℝ), ∀ x ∈ Icc (1 - η) 1, (x : ℂ) + y * I ∈ indentedPath η η' :=
    fun y hy x hx => by
      left; right
      rw [Complex.mem_reProdIm]
      exact ⟨by simpa using hx, by simpa using hy⟩
  have m4 : ∀ y ∈ Icc (-η') η', ((1 - η : ℝ) : ℂ) + y * I ∈ indentedPath η η' := fun y hy => by
    right
    rw [Complex.mem_reProdIm]
    simpa using hy
  obtain ⟨B, hB⟩ := (partialEuler_holomorphic hC2 U).2.2 (3 / 4) (by norm_num)
  have hbdd : BddAbove ((fun s => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') := by
    refine ⟨B, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hB s (by linarith [(hΔpt s hs).2.1])
  refine ⟨hIic, hIci,
    hseg (fun x : ℝ => (x : ℂ) + ((-η' : ℝ) : ℂ) * I) (1 - η) 1 (by linarith) (by fun_prop)
      fun x hx => m3 (-η') (by simp) x hx,
    hseg (fun y : ℝ => ((1 - η : ℝ) : ℂ) + y * I) (-η') η' (by linarith) (by fun_prop) m4,
    hseg (fun x : ℝ => (x : ℂ) + η' * I) (1 - η) 1 (by linarith) (by fun_prop)
      fun x hx => m3 η' (by simp) x hx,
    hbdd, hle _ fun s hs => le_csSup hbdd ⟨s, hs, rfl⟩⟩

/-- **The bound for `J₁(U)`.** Let `-d` be a fundamental discriminant with `d > 4`, let `M > 0`,
`γ(s) = M^s Γ(s)²`, let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2),
`|α_p|, |β_p|, |α'_p|, |β'_p| ≤ √p`, and for real `U` let `G(U, s) = ∏_{p<U} G_p(s)`. Let
`0 < η ≤ 1/4` and `η' > 0`, let `Δ` be the indented path with apex `1`, oriented upwards, made of
the
half-lines `{1 + it : t ≤ -η'}` and `{1 + it : t ≥ η'}` and the segments
`[1 - iη', 1 - η - iη']`, `[1 - η - iη', 1 - η + iη']` and `[1 - η + iη', 1 + iη']`, and let `Ψ` be
holomorphic on a set `V` containing the half-plane `Re s ≥ 1` and `Δ`, with `γΨ` of rapid decay in
the vertical strips of `Re s ≥ 1` (Oesterlé's condition (C4)). Put
`J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi` and
`c₃ = ∫_Δ |γ(s) Ψ(s) (s - 1)^{-3}| |ds| / 2π`. Then the integral defining `c₃` is finite (each of
its
five integrals, on the two half-lines and the three segments, converges), and for every real
`U ≥ 1` (Oesterlé's (3.2.2)) `|J₁(U)| ≤ c₃ sup_{s ∈ Δ} |G(U, s)|`.

This is `norm_residueRemainder_le_sSup` at a fundamental discriminant and `U ≥ 1`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3.2, p. 315 (`c₃` and (3.2.2)). -/
theorem norm_residueRemainder_le_sSup_of_fundamental (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧
    ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {d : ℤ} (_hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    (hd : 4 < d)
    {M : ℝ} (hM : 0 < M) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hη' : 0 < η') {V : Set ℂ} {Ψ' : ℂ → ℂ} (hsub : {s : ℂ | 1 ≤ s.re} ⊆ V)
    (hΔ : indentedPath η η' ⊆ V) (hΨ' : DifferentiableOn ℂ Ψ' V)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1)) :
    IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s * ((s - 1) ^ 3)⁻¹)
        (((1 : ℝ) : ℂ) + t * I)‖) (Iic (-η')) ∧
      IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 : ℝ) : ℂ) + t * I)‖) (Ici η') ∧
      IntervalIntegrable (fun x : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (x + ((-η' : ℝ) : ℂ) * I)‖) volume (1 - η) 1 ∧
      IntervalIntegrable (fun y : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (((1 - η : ℝ) : ℂ) + y * I)‖) volume (-η') η' ∧
      IntervalIntegrable (fun x : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
        ((s - 1) ^ 3)⁻¹) (x + η' * I)‖) volume (1 - η) 1 ∧
      ∀ U : ℝ, 1 ≤ U →
        ‖residueRemainder (d : ℝ) M Ψ' (partialEuler α β α' β' U) η η'‖ ≤
        residueRemainderConst M Ψ' η η' *
          sSup ((fun s => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') := by
  have hd1 : (1 : ℝ) ≤ d := by
    have : (4 : ℝ) < d := by exact_mod_cast hd
    linarith
  obtain ⟨h1, h2, h3, h4, h5, -⟩ :=
    norm_residueRemainder_le_sSup hC2 1 hd1 hM hη hη4 hη' hsub hΔ hΨ' hdec
  exact ⟨h1, h2, h3, h4, h5, fun U _ =>
    (norm_residueRemainder_le_sSup hC2 U hd1 hM hη hη4 hη' hsub hΔ hΨ' hdec).2.2.2.2.2.2⟩

end OesterleFundamentalIdentity
end MetaMathlibExt
