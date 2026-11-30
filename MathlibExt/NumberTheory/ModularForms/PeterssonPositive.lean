/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.PeterssonSesquilinear

/-!
# Positivity of the Petersson pairing

For a nonzero cusp form `f` on `Γ₀(N)`, `⟨f, f⟩` is a positive real number
(`CuspForm.petersson_self_pos`).
-/

@[expose] public section

open MeasureTheory UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise

namespace CuspForm

variable {N : ℕ} {k : ℤ}

-- A nonempty open subset of the upper half-plane has positive hyperbolic volume.
lemma volume_pos_of_isOpen {U : Set ℍ} (hU : IsOpen U) (hne : U.Nonempty) : 0 < volume U := by
  rw [UpperHalfPlane.volume_eq_lintegral, setLIntegral_pos_iff (by fun_prop)]
  have hU' : IsOpen (UpperHalfPlane.coe '' U) := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  have hsub : UpperHalfPlane.coe '' U ⊆
      Function.support (fun z : ℂ => (((1 / ‖z.im‖₊) ^ 2 : NNReal) : ENNReal)) ∩
        UpperHalfPlane.coe '' U := by
    rintro _ ⟨τ, hτ, rfl⟩
    refine ⟨?_, ⟨τ, hτ, rfl⟩⟩
    simp [τ.im_pos.ne']
  exact lt_of_lt_of_le (hU'.measure_pos volume (hne.image _)) (measure_mono hsub)

-- `‖f‖² y^k` as the pointwise Petersson product of `f` with itself.
lemma petersson_self_eq (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) (τ : ℍ) :
    UpperHalfPlane.petersson k f f τ = ((‖f τ‖ ^ 2 * τ.im ^ k : ℝ) : ℂ) := by
  rw [UpperHalfPlane.petersson, mul_comm (starRingEnd ℂ (f τ)), Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  ring

-- A nonzero cusp form does not vanish identically on the interior of the fundamental domain.
lemma exists_mem_fdo_ne_zero {f : CuspForm (CongruenceSubgroup.Gamma0 N) k} (hf : f ≠ 0) :
    ∃ τ ∈ ModularGroup.fdo, f τ ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  set U : Set ℂ := {z | 0 < z.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hF : AnalyticOnNhd ℂ (f ∘ UpperHalfPlane.ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.1 f.holo').analyticOnNhd hUo
  set V : Set ℂ := UpperHalfPlane.coe '' ModularGroup.fdo with hV
  have hVo : IsOpen V := by
    rw [hV, ModularGroup.coe_fdo, Set.ofPred_and, Set.ofPred_and]
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const))
  set z₀ : ℍ := ⟨2 * Complex.I, by simp⟩ with hz₀
  have hz₀V : (z₀ : ℂ) ∈ V := by
    rw [hV, ModularGroup.coe_fdo]
    refine ⟨z₀.im_pos, ?_, ?_⟩
    · simp [hz₀]
    · simp [hz₀]
  have hev : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds (z₀ : ℂ)] 0 := by
    filter_upwards [hVo.mem_nhds hz₀V] with w hw
    obtain ⟨τ, hτ, rfl⟩ := hw
    simp [UpperHalfPlane.ofComplex_apply, h τ hτ]
  have hzero := hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected (show (z₀ : ℂ) ∈ U from z₀.im_pos) hev
  ext τ
  have := hzero (show (τ : ℂ) ∈ U from τ.im_pos)
  simpa [UpperHalfPlane.ofComplex_apply] using this

/-- **Positivity of the Petersson pairing.** For a nonzero cusp form `f` of weight `k` on `Γ₀(N)`,
`N ≥ 1`, the Petersson norm `⟨f, f⟩` (`CuspForm.petersson f f`) is a positive real number:
its imaginary part is `0` and its real part is positive.

`⟨f, f⟩` is the integral of `|f|² yᵏ ≥ 0` over the fundamental set `D` of `Γ₀(N)`
(`petersson_eq_integral_gammaFundamentalSet`). Since `f ≠ 0` is holomorphic on the connected
upper half-plane, it does not vanish identically on the open interior of `𝒟`, so `|f|² yᵏ > 0` on a
nonempty open subset of `D`, which has positive hyperbolic volume.

Source: worked out here from the definitions. -/
theorem petersson_self_pos [NeZero N] {f : CuspForm (CongruenceSubgroup.Gamma0 N) k}
    (hf : f ≠ 0) : (petersson f f).im = 0 ∧ 0 < (petersson f f).re := by
  set h : ℍ → ℝ := fun τ => ‖f τ‖ ^ 2 * τ.im ^ k with hh
  have hc : Continuous h :=
    ((f.holo'.continuous).norm.pow 2).mul
      (UpperHalfPlane.continuous_im.zpow₀ k fun τ => Or.inl τ.im_pos.ne')
  set D := gammaFundamentalSet (CongruenceSubgroup.Gamma0 N) with hD
  have hint : IntegrableOn h D := by
    obtain ⟨C, hC⟩ := exists_norm_petersson_le f f
    refine Measure.integrableOn_of_bounded (volume_gammaFundamentalSet_ne_top (N := N))
      hc.aestronglyMeasurable (M := C) (Filter.Eventually.of_forall fun τ => ?_)
    have := hC τ
    rwa [petersson_self_eq, Complex.norm_real] at this
  have heq : petersson f f = ((∫ τ in D, h τ : ℝ) : ℂ) := by
    rw [petersson_eq_integral]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun τ => petersson_self_eq f τ)).trans
      integral_ofReal
  rw [heq, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have hnn : 0 ≤ᵐ[volume.restrict D] h :=
    Filter.Eventually.of_forall fun τ => by positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  -- an open set inside the support and the fundamental set
  have := Fintype.ofFinite (SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N)
  set γ : SL(2, ℤ) := Quotient.out (QuotientGroup.mk (1 : SL(2, ℤ)) :
    SL(2, ℤ) ⧸ CongruenceSubgroup.Gamma0 N) with hγ
  have hγmem : γ ∈ CongruenceSubgroup.Gamma0 N := by
    have := QuotientGroup.mk_out_eq_mul (CongruenceSubgroup.Gamma0 N) (1 : SL(2, ℤ))
    obtain ⟨g, hg⟩ := this
    rw [hγ, hg, one_mul]; exact g.2
  set W : Set ℍ := ModularGroup.fdo ∩ {τ | f τ ≠ 0} with hW
  have hWo : IsOpen W := ModularGroup.isOpen_fdo.inter
    (isOpen_ne_fun f.holo'.continuous continuous_const)
  obtain ⟨τ₀, hτ₀, hfτ₀⟩ := exists_mem_fdo_ne_zero hf
  have hsub : γ⁻¹ • W ⊆ Function.support h ∩ D := by
    rintro _ ⟨τ, ⟨hτfd, hτf⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · have hfe := SlashInvariantForm.slash_action_eqn_SL'' f (inv_mem hγmem) τ
      have hd := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.toGL
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ⁻¹)) τ
      simp only [Function.mem_support, hh]
      have hfγ : f (γ⁻¹ • τ) ≠ 0 := by rw [hfe]; exact mul_ne_zero (zpow_ne_zero _ hd) hτf
      positivity
    · rw [hD, gammaFundamentalSet]
      exact Set.mem_iUnion.2 ⟨QuotientGroup.mk 1, Set.smul_mem_smul_set
        (ModularGroup.fdo_subset_fd hτfd)⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  exact volume_pos_of_isOpen (hWo.smul _) ⟨_, Set.smul_mem_smul_set ⟨hτ₀, hfτ₀⟩⟩

end CuspForm
