/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LSeries.OesterleResidueRemainderBound
public import MathlibExt.NumberTheory.LSeries.OesterleResidueNumeratorDeriv
public import MathlibExt.Analysis.Complex.RectangleIntegralMulInvSubSq
public import MathlibExt.NumberTheory.ImaginaryQuadraticDiscriminant
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Evaluation of `J(U)` by the residue theorem

Oesterlé's (3.2.1)–(3.2.2), under the hypotheses of
`MetaMathlibExt.OesterleFundamentalIdentity.oesterleIntegral_partialEuler_eq`: `d ≥ 1`, `M > 0`,
(C2), a holomorphic extension `Ψ'` of `Ψ = L(ψ, ·)` to an open set `V ⊇ {Re s ≥ 1}` with `γΨ'`
of rapid decay in the vertical strips of `Re s ≥ 1` (C4), `Ψ' = (s - 1) Ψ₁` on `V` with `Ψ₁`
holomorphic on `V` and `Ψ₁(1) ≠ 0`, `σ > 3/2`, `0 < η ≤ 1/4`, `η' > 0` and
`[1 - η, σ] × [-η', η'] ⊆ V`. Then for every real `U`,
`J(U) = c₁ G(U, 1) (log d + G'(U, 1)/G(U, 1) + c₂) + J₁(U)`, and `|J₁(U)| ≤ c₃ B` for every
bound `B` of `|G(U, s)|` on `Δ`.
-/

@[expose] public section

namespace MetaMathlibExt
namespace OesterleFundamentalIdentity

open Complex Set MeasureTheory Filter
open scoped Interval

variable {α β α' β' : ℕ → ℂ} {d M : ℝ} {ψ : ℕ → ℂ}

/-- **Evaluation of `J(U)` by the residue theorem.** Let `d ≥ 1` and `M > 0`, `γ(s) = M^s Γ(s)²`,
let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2), `G(U, s) = ∏_{p<U} G_p(s)`, and
`J(U) = ∫_{(σ)} d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi` with `Ψ = L(ψ, ·)`. Suppose that
`Ψ` extends holomorphically (as `Ψ'`) to an open set `V` containing the half-plane `Re s ≥ 1`,
with `γΨ'` of rapid decay in the vertical strips of `Re s ≥ 1` (Oesterlé's (C4)), and that `Ψ'`
has a simple zero at `1`: `Ψ'(s) = (s - 1) Ψ₁(s)` on `V` with `Ψ₁` holomorphic on `V` and
`Ψ₁(1) ≠ 0`. Let `σ > 3/2`, `0 < η ≤ 1/4`, `η' > 0` with `[1 - η, σ] × [-η', η'] ⊆ V`, let `Δ` be
the indented path with apex `1`, `φ(s) = γ(s) Ψ₁(s)`, `c₁ = φ(1) = M Ψ₁(1)` and
`c₂ = φ'(1)/φ(1)`. Then for every `U`
1. `G(U, 1) ≠ 0`;
2. (3.2.1) `J(U) = c₁ G(U, 1) (log d + G'(U, 1)/G(U, 1) + c₂) + J₁(U)`, where
   `J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ'(s) G(U, s) (s - 1)^{-3} ds / 2πi`;
3. (3.2.2) `c₃ = ∫_Δ |γ(s) Ψ'(s) (s - 1)^{-3}| |ds| / 2π` is finite, and `|J₁(U)| ≤ c₃ B` for
   every bound `B` of `|G(U, s)|` on `Δ`.
On `Δ` and in the rectangle `[1 - η, σ] × [-η', η']`, `Ψ` denotes its holomorphic extension `Ψ'`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, condition (C4) (p. 314), and §3.2, the path
`Δ`, (3.2.1), `c₁`, `c₂`, `c₃` and (3.2.2) (p. 315). -/
theorem oesterleIntegral_partialEuler_eq (hd : 1 ≤ d) (hM : 0 < M)
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {V : Set ℂ} {Ψ' Ψ₁ : ℂ → ℂ} (hVo : IsOpen V) (hsub : {s : ℂ | 1 ≤ s.re} ⊆ V)
    (hΨ'eq : ∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1))
    (hΨ₁ : DifferentiableOn ℂ Ψ₁ V) (hΨfac : ∀ s ∈ V, Ψ' s = (s - 1) * Ψ₁ s) (hΨ₁1 : Ψ₁ 1 ≠ 0)
    {σ : ℝ} (hσ : 3 / 2 < σ) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hη' : 0 < η')
    (hR : Icc (1 - η) σ ×ℂ Icc (-η') η' ⊆ V) (U : ℝ) :
    partialEuler α β α' β' U 1 ≠ 0 ∧
      oesterleIntegral d M ψ (partialEuler α β α' β' U) σ =
        (M * Ψ₁ 1) * partialEuler α β α' β' U 1 *
            (Real.log d + deriv (partialEuler α β α' β' U) 1 / partialEuler α β α' β' U 1 +
              deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1)) +
          residueRemainder d M Ψ' (partialEuler α β α' β' U) η η' ∧
      IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
          ((s - 1) ^ 3)⁻¹) (((1 : ℝ) : ℂ) + t * I)‖) (Iic (-η')) ∧
      IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
          ((s - 1) ^ 3)⁻¹) (((1 : ℝ) : ℂ) + t * I)‖) (Ici η') ∧
      ∀ B : ℝ, (∀ s ∈ indentedPath η η', ‖partialEuler α β α' β' U s‖ ≤ B) →
        ‖residueRemainder d M Ψ' (partialEuler α β α' β' U) η η'‖ ≤
          residueRemainderConst M Ψ' η η' * B := by
  set G := partialEuler α β α' β' U with hGdef
  set f := residueIntegrand d M Ψ' G with hfdef
  have hd0 : 0 < d := by linarith
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hσ1 : 1 < σ := by linarith
  have hΨ' : DifferentiableOn ℂ Ψ' V :=
    ((differentiableOn_id.sub_const 1).mul hΨ₁).congr fun s hs => hΨfac s hs
  obtain ⟨hGd, hG1, hGb⟩ := partialEuler_holomorphic hC2 U
  have hGat : ∀ s : ℂ, 1 / 2 < s.re → DifferentiableAt ℂ G s := fun s hs =>
    (hGd s hs).differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
  have hGammaAt : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ Gamma s := fun s hs =>
    differentiableAt_Gamma s fun m h => by
      have := congrArg re h; simp at this; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  -- `f` is holomorphic at every point of `V` other than `1` with `Re s > 1/2`
  have hfAt : ∀ s ∈ V, s ≠ 1 → 1 / 2 < s.re → DifferentiableAt ℂ f s := by
    intro s hsV hs1 hsre
    have hΨs : DifferentiableAt ℂ Ψ' s := hΨ'.differentiableAt (hVo.mem_nhds hsV)
    have hinv : DifferentiableAt ℂ (fun z : ℂ => ((z - 1) ^ 3)⁻¹) s :=
      ((differentiableAt_id.sub_const 1).pow 3).inv (pow_ne_zero 3 (sub_ne_zero.2 hs1))
    exact (((((differentiableAt_id.sub_const 1).const_cpow (Or.inl hdC)).mul
      ((differentiableAt_id.const_cpow (Or.inl hMC)).mul
        ((hGammaAt s (by linarith)).pow 2))).mul hΨs).mul (hGat s hsre)).mul hinv
  -- the indented path lies in `V`
  have hΔ : indentedPath η η' ⊆ V := by
    rintro s ((⟨hre, -⟩ | hs) | hs)
    · exact hsub (by rw [mem_ofPred_eq, hre])
    · apply hR
      rw [Complex.mem_reProdIm] at hs ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hs
      refine ⟨⟨h1, by linarith⟩, ?_⟩
      simp only [mem_insert_iff, mem_singleton_iff] at h3
      rcases h3 with h3 | h3 <;> rw [h3] <;> constructor <;> linarith
    · apply hR
      rw [Complex.mem_reProdIm] at hs ⊢
      obtain ⟨h1, h2⟩ := hs
      rw [mem_singleton_iff] at h1
      exact ⟨⟨by linarith, by linarith⟩, h2⟩
  have P5 := norm_residueRemainder_le hC2 U hd hM hη hη4 hη' hsub hΔ hΨ' hdec
  refine ⟨hG1, ?_, P5⟩
  -- Step A: rewrite `J(U)` with the extension `Ψ'` on the line `Re s = σ`
  have hline : ∀ t : ℝ, oesterleIntegrand d M ψ G σ t = f (σ + t * I) := by
    intro t
    have hre : 1 < ((σ : ℂ) + t * I).re := by simpa using hσ1
    simp only [oesterleIntegrand, hfdef, residueIntegrand, hΨ'eq _ hre]
  have hA : oesterleIntegral d M ψ G σ = (2 * Real.pi * I)⁻¹ * (I * ∫ t : ℝ, f (σ + t * I)) := by
    unfold oesterleIntegral
    rw [show (fun t => oesterleIntegrand d M ψ G σ t) = fun t : ℝ => f (σ + t * I) from
      funext hline, Complex.real_smul]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    generalize ∫ t : ℝ, f (σ + t * I) = X
    push_cast
    field_simp
  -- Step B: shift the line to `Δ` and the rectangle `R₀`
  have hσint : Integrable fun t : ℝ => f (σ + t * I) := by
    have := integrable_oesterleIntegrand_partialEuler (α := α) (β := β) (α' := α') (β' := β')
      hd0 hM hC2 ⟨V, Ψ', hVo, hsub, hΨ', hΨ'eq, hdec⟩ hσ U
    rwa [show oesterleIntegrand d M ψ G σ = fun t : ℝ => f (σ + t * I) from funext hline] at this
  obtain ⟨B₀, hB₀⟩ := hGb (3 / 4) (by norm_num)
  have hhalf : ∀ S : Set ℝ, MeasurableSet S → (∀ t ∈ S, η' ≤ |t|) →
      IntegrableOn (fun t : ℝ => ‖(fun s : ℂ => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s *
          ((s - 1) ^ 3)⁻¹) (((1 : ℝ) : ℂ) + t * I)‖) S →
      IntegrableOn (fun t : ℝ => f (((1 : ℝ) : ℂ) + t * I)) S := by
    intro S hS hSt hg
    refine (hg.mul_const B₀).mono' ?_ ((ae_restrict_iff' hS).2 (ae_of_all _ fun t ht => ?_))
    · refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) hS
      have hne : ((1 : ℝ) : ℂ) + t * I ≠ 1 := by
        intro h
        have := congrArg im h
        simp at this
        have := hSt t ht
        rw [‹t = 0›] at this; simp at this; linarith
      exact (ContinuousAt.comp (f := fun t : ℝ => ((1 : ℝ) : ℂ) + t * I)
        (hfAt _ (hsub (by simp)) hne (by simp; norm_num)).continuousAt
        (continuous_line 1).continuousAt).continuousWithinAt
    · have hre : (((1 : ℝ) : ℂ) + t * I).re = 1 := by simp
      have hdp : ‖(d : ℂ) ^ (((1 : ℝ) : ℂ) + t * I - 1)‖ = 1 := by
        rw [norm_cpow_eq_rpow_re_of_pos hd0]; simp
      have hGt := hB₀ (((1 : ℝ) : ℂ) + t * I) (by rw [hre]; norm_num)
      simp only [hfdef, residueIntegrand]
      rw [show ∀ z : ℂ, (d : ℂ) ^ (z - 1) * ((M : ℂ) ^ z * Gamma z ^ 2) * Ψ' z * G z *
          ((z - 1) ^ 3)⁻¹ = (d : ℂ) ^ (z - 1) * G z *
            ((M : ℂ) ^ z * Gamma z ^ 2 * Ψ' z * ((z - 1) ^ 3)⁻¹) from fun z => by ring,
        norm_mul, norm_mul, hdp, one_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hGt (norm_nonneg _)
  have hc₁ := hhalf (Iic (-η')) measurableSet_Iic (fun t ht => by
    rw [abs_of_neg (by linarith [mem_Iic.1 ht])]; linarith [mem_Iic.1 ht]) P5.1
  have hc₂ := hhalf (Ici η') measurableSet_Ici
    (fun t ht => (mem_Ici.1 ht).trans (le_abs_self t)) P5.2.1
  have hdecay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ x ∈ Icc (1 : ℝ) σ,
      ‖f (x + T * I)‖ ≤ ε ∧ ‖f (x + ((-T : ℝ) : ℂ) * I)‖ ≤ ε := by
    intro ε hε
    obtain ⟨C, T₁, hCT⟩ := hdec 1 1 σ (fun x hx => hx.1)
    obtain ⟨B₁, hB₁⟩ := hGb 1 (by norm_num)
    set D : ℝ := d ^ (σ - 1)
    set K : ℝ := D * max B₁ 0 * max C 0 + 1
    have hD : 0 ≤ D := by positivity
    have hK : 0 < K := by positivity
    refine ⟨max (max T₁ 1) (K / ε), fun T hT x hx => ?_⟩
    have hT1 : 1 ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
    have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
    have hTK : K / ε ≤ T := (le_max_right _ _).trans hT
    have hTpos : 0 < T := by linarith
    have bound : ∀ t : ℝ, |t| = T → ‖f (x + t * I)‖ ≤ ε := by
      intro t ht
      have hre : ((x : ℂ) + t * I).re = x := by simp
      have h1 := hCT x hx t (by rw [ht]; exact hTT₁)
      rw [ht, pow_one] at h1
      have hγ : ‖(M : ℂ) ^ ((x : ℂ) + t * I) * Gamma ((x : ℂ) + t * I) ^ 2 *
          Ψ' ((x : ℂ) + t * I)‖ ≤ max C 0 / T := by
        rw [le_div_iff₀ hTpos]; exact h1.trans (le_max_left _ _)
      have hinv := norm_inv_cube_le_one x (t := t) (by rw [ht]; exact hT1)
      have hdp : ‖(d : ℂ) ^ ((x : ℂ) + t * I - 1)‖ ≤ D := by
        rw [norm_cpow_eq_rpow_re_of_pos hd0]
        exact Real.rpow_le_rpow_of_exponent_le hd (by simp; linarith [hx.2])
      have hGx : ‖G ((x : ℂ) + t * I)‖ ≤ max B₁ 0 :=
        (hB₁ _ (by rw [hre]; exact hx.1)).trans (le_max_left _ _)
      simp only [hfdef, residueIntegrand]
      rw [show (d : ℂ) ^ ((x : ℂ) + t * I - 1) * ((M : ℂ) ^ ((x : ℂ) + t * I) *
          Gamma ((x : ℂ) + t * I) ^ 2) * Ψ' ((x : ℂ) + t * I) * G ((x : ℂ) + t * I) *
          (((x : ℂ) + t * I - 1) ^ 3)⁻¹ = (d : ℂ) ^ ((x : ℂ) + t * I - 1) * G ((x : ℂ) + t * I) *
          ((M : ℂ) ^ ((x : ℂ) + t * I) * Gamma ((x : ℂ) + t * I) ^ 2 * Ψ' ((x : ℂ) + t * I)) *
          (((x : ℂ) + t * I - 1) ^ 3)⁻¹ by ring, norm_mul, norm_mul, norm_mul]
      have hB0 : 0 ≤ max B₁ 0 := le_max_right _ _
      have hC0 : 0 ≤ max C 0 := le_max_right _ _
      calc _ ≤ D * max B₁ 0 * (max C 0 / T) * 1 := by gcongr
        _ = D * max B₁ 0 * max C 0 / T := by ring
        _ ≤ K / T := by gcongr; linarith
        _ ≤ ε := by rw [div_le_iff₀ hTpos]; rw [div_le_iff₀ hε] at hTK; linarith
    exact ⟨bound T (abs_of_pos hTpos), bound (-T) (by rw [abs_neg, abs_of_pos hTpos])⟩
  have hfR : DifferentiableOn ℂ f {s : ℂ | 1 ≤ s.re ∧ s.re ≤ σ ∧ η' ≤ |s.im|} := by
    intro s ⟨h1, h2, h3⟩
    refine (hfAt s (hsub h1) (fun h => ?_) (by linarith)).differentiableWithinAt
    rw [h] at h3; simp at h3; linarith
  have hfcont : ContinuousOn f ((Icc (1 - η) σ ×ℂ {-η', η'}) ∪ ({1 - η, σ} ×ℂ Icc (-η') η')) := by
    intro s hs
    have hsV : s ∈ V ∧ s ≠ 1 ∧ 1 / 2 < s.re := by
      rcases hs with hs | hs <;> rw [Complex.mem_reProdIm] at hs
      · obtain ⟨⟨h1, h2⟩, h3⟩ := hs
        simp only [mem_insert_iff, mem_singleton_iff] at h3
        refine ⟨hR ?_, fun h => ?_, by linarith⟩
        · rw [Complex.mem_reProdIm]
          refine ⟨⟨h1, h2⟩, ?_⟩
          rcases h3 with h3 | h3 <;> rw [h3] <;> constructor <;> linarith
        · rw [h, one_im] at h3
          rcases h3 with h3 | h3 <;> linarith [h3.symm]
      · obtain ⟨h1, h2⟩ := hs
        simp only [mem_insert_iff, mem_singleton_iff] at h1
        refine ⟨hR ?_, fun h => ?_, ?_⟩
        · rw [Complex.mem_reProdIm]
          refine ⟨?_, h2⟩
          rcases h1 with h1 | h1 <;> rw [h1] <;> constructor <;> linarith
        · rw [h, one_re] at h1
          rcases h1 with h1 | h1 <;> linarith
        · rcases h1 with h1 | h1 <;> rw [h1] <;> linarith
    exact (hfAt s hsV.1 hsV.2.1 hsV.2.2).continuousAt.continuousWithinAt
  have hshift := RectilinearRectangle.integral_vertical_eq_indentedPathIntegral_add_boundaryIntegral
    hσ1 hη hη' hfR hfcont hσint hc₁ hc₂ hdecay
  -- Step C: the rectangle `R₀` contributes `ψ_U'(1)`
  set ψU : ℂ → ℂ := fun s => (d : ℂ) ^ (s - 1) * ((M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) * G s
    with hψU
  have hR0 : (RectilinearRectangle.ofBounds (1 - η) σ (-η') η').carrier ⊆ Icc (1 - η) σ ×ℂ
      Icc (-η') η' := by
    intro z hz
    rw [RectilinearRectangle.carrier, Complex.Rectangle] at hz
    simpa [uIcc_of_le (by linarith : 1 - η ≤ σ), uIcc_of_le (by linarith : -η' ≤ η')] using hz
  have hcongr : EqOn f (fun s => ψU s * ((s - 1) ^ 2)⁻¹)
      (RectilinearRectangle.ofBounds (1 - η) σ (-η') η').carrier := by
    intro s hs
    have hsV := hR (hR0 hs)
    simp only [hfdef, residueIntegrand, hψU, hΨfac s hsV]
    by_cases h1 : s = 1
    · subst h1; simp
    · have : s - 1 ≠ 0 := sub_ne_zero.2 h1
      field_simp
  have hΩ : IsOpen (V ∩ {s : ℂ | 1 / 2 < s.re}) := hVo.inter (isOpen_lt continuous_const
    continuous_re)
  have hψUd : DifferentiableOn ℂ ψU (V ∩ {s : ℂ | 1 / 2 < s.re}) := by
    intro s ⟨hsV, hsre⟩
    exact ((((differentiableAt_id.sub_const 1).const_cpow (Or.inl hdC)).mul
      (((differentiableAt_id.const_cpow (Or.inl hMC)).mul
        ((hGammaAt s (by simp at hsre; linarith)).pow 2)).mul
        (hΨ₁.differentiableAt (hVo.mem_nhds hsV)))).mul
      (hGat s hsre)).differentiableWithinAt
  have hrect := RectilinearRectangle.boundaryIntegral_ofBounds_mul_inv_sub_sq (c := 1)
    (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith) hΩ
    (fun z hz => ⟨hR (hR0 hz), by
      have := (hR0 hz); rw [Complex.mem_reProdIm] at this; simp only [mem_ofPred_eq]
      linarith [this.1.1]⟩) hψUd
  rw [← RectilinearRectangle.boundaryIntegral_congr_of_eqOn_carrier _ hcongr] at hrect
  -- Step D: the derivative of `ψ_U` at `1`
  obtain ⟨-, hc₁0, -, hderiv⟩ := hasDerivAt_residueNumerator hC2 U hd0 hM
    (hΨ₁.differentiableAt (hVo.mem_nhds (hsub (by simp)))) hΨ₁1
  rw [← hGdef] at hderiv
  rw [hA, hshift, hrect, hderiv]
  unfold residueRemainder
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hG1' : G 1 ≠ 0 := hG1
  field_simp
  ring

/-- **Evaluation of `J(U)` by the residue theorem.** Let `-d` be a fundamental discriminant with
`d > 4`, `M > 0`, `γ(s) = M^s Γ(s)²`, let `α_p, β_p, α'_p, β'_p` satisfy Oesterlé's condition (C2),
`G(U, s) = ∏_{p<U} G_p(s)`, and `J(U) = ∫_{(σ)} d^{s-1} γ(s) Ψ(s) G(U, s) (s - 1)^{-3} ds / 2πi`
with
`Ψ = L(ψ, ·)`, and fix `σ > 3/2`. Suppose that `Ψ` extends holomorphically (as `Ψ'`) to an open set
`V` containing the half-plane `Re s ≥ 1`, with `γΨ'` of rapid decay in the vertical strips of
`Re s ≥ 1`, and, completing Oesterlé's condition (C4), that `Ψ'` has a simple zero at `s = 1`:
`Ψ'(s) = (s - 1) Ψ₁(s)` on `V` with `Ψ₁` holomorphic there and `Ψ₁(1) ≠ 0`. Choose `0 < η ≤ 1/4` and
`η' > 0` with `[1 - η, σ] × [-η', η'] ⊆ V`, let `Δ` be the indented path with apex `1`,
`φ(s) = γ(s) Ψ₁(s)`, `c₁ = φ(1) = M Ψ₁(1)` and `c₂ = φ'(1)/φ(1)`. Then for every real `U ≥ 1`,
`G(U, 1) ≠ 0` and (Oesterlé's (3.2.1))
`J(U) = c₁ G(U, 1) (log d + G'(U, 1)/G(U, 1) + c₂) + J₁(U)`, where
`J₁(U) = ∫_Δ d^{s-1} γ(s) Ψ'(s) G(U, s) (s - 1)^{-3} ds / 2πi` and `G'(U, s)` is the derivative in
`s`. Moreover (3.2.2), with `c₃ = ∫_Δ |γ(s) Ψ'(s) (s - 1)^{-3}| |ds| / 2π`, which depends only on
`Ψ`, `M` and `Δ`, `|J₁(U)| ≤ c₃ sup_{s ∈ Δ} |G(U, s)|`.

On `Δ` and in the rectangle `[1 - η, σ] × [-η', η']`, `Ψ` denotes its holomorphic extension `Ψ'`.
This combines `oesterleIntegral_partialEuler_eq` with `norm_residueRemainder_le_sSup`.

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §3, condition (C4) (p. 314), and §3.2, the path
`Δ`, (3.2.1), `c₁`, `c₂`, `c₃` and
(3.2.2) (p. 315). -/
theorem oesterleIntegral_partialEuler_eq_of_fundamental {d : ℤ}
    (_hD : ImaginaryQuadraticDiscriminant.IsFundamentalImaginaryQuadraticDiscriminant (-d))
    (hd : 4 < d)
    (hM : 0 < M)
    (hC2 : ∀ p : ℕ, p.Prime → ‖α p‖ ≤ √p ∧ ‖β p‖ ≤ √p ∧ ‖α' p‖ ≤ √p ∧ ‖β' p‖ ≤ √p)
    {V : Set ℂ} {Ψ' Ψ₁ : ℂ → ℂ} (hVo : IsOpen V) (hsub : {s : ℂ | 1 ≤ s.re} ⊆ V)
    (hΨ'eq : ∀ s : ℂ, 1 < s.re → Ψ' s = LSeries ψ s)
    (hdec : RapidDecayInStrips (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ' s) (Ici 1))
    (hΨ₁ : DifferentiableOn ℂ Ψ₁ V) (hΨfac : ∀ s ∈ V, Ψ' s = (s - 1) * Ψ₁ s) (hΨ₁1 : Ψ₁ 1 ≠ 0)
    {σ : ℝ} (hσ : 3 / 2 < σ) {η η' : ℝ} (hη : 0 < η) (hη4 : η ≤ 1 / 4) (hη' : 0 < η')
    (hR : Icc (1 - η) σ ×ℂ Icc (-η') η' ⊆ V) (U : ℝ) (_hU : 1 ≤ U) :
    partialEuler α β α' β' U 1 ≠ 0 ∧
      oesterleIntegral (d : ℝ) M ψ (partialEuler α β α' β' U) σ =
        (M * Ψ₁ 1) * partialEuler α β α' β' U 1 *
            (Real.log d + deriv (partialEuler α β α' β' U) 1 / partialEuler α β α' β' U 1 +
              deriv (fun s => (M : ℂ) ^ s * Gamma s ^ 2 * Ψ₁ s) 1 / (M * Ψ₁ 1)) +
          residueRemainder (d : ℝ) M Ψ' (partialEuler α β α' β' U) η η' ∧
      ‖residueRemainder (d : ℝ) M Ψ' (partialEuler α β α' β' U) η η'‖ ≤
        residueRemainderConst M Ψ' η η' *
          sSup ((fun s => ‖partialEuler α β α' β' U s‖) '' indentedPath η η') := by
  have hd1 : (1 : ℝ) ≤ d := by
    have : (4 : ℝ) < d := by exact_mod_cast hd
    linarith
  obtain ⟨h1, h2, -⟩ := oesterleIntegral_partialEuler_eq hd1 hM hC2 hVo hsub hΨ'eq hdec hΨ₁
    hΨfac hΨ₁1 hσ hη hη4 hη' hR U
  have hΔ : indentedPath η η' ⊆ V := by
    intro s hs
    rcases hs with (⟨hre, -⟩ | hseg) | hvert
    · exact hsub (show (1 : ℝ) ≤ s.re by rw [hre])
    · rw [Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff] at hseg
      apply hR
      rw [Complex.mem_reProdIm]
      refine ⟨⟨hseg.1.1, by linarith [hseg.1.2]⟩, ?_⟩
      rcases hseg.2 with h | h <;> rw [h] <;> constructor <;> linarith
    · rw [Complex.mem_reProdIm, Set.mem_singleton_iff] at hvert
      apply hR
      rw [Complex.mem_reProdIm, hvert.1]
      exact ⟨⟨le_rfl, by linarith⟩, hvert.2⟩
  have hΨ' : DifferentiableOn ℂ Ψ' V := by
    have : DifferentiableOn ℂ (fun s : ℂ => (s - 1) * Ψ₁ s) V :=
      (differentiableOn_id.sub (differentiableOn_const 1)).mul hΨ₁
    exact this.congr hΨfac
  exact ⟨h1, h2,
    (norm_residueRemainder_le_sSup hC2 U hd1 hM hη hη4 hη' hsub hΔ hΨ' hdec).2.2.2.2.2.2⟩

end OesterleFundamentalIdentity
end MetaMathlibExt
