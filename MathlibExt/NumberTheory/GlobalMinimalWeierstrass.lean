/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.MinimalDiscriminant

/-!
# Global minimal Weierstrass models over ℚ

Every elliptic Weierstrass curve over `ℚ` admits an integral equation attaining the minimal
order at every finite place. Any two such equations are related by an integral variable change
with scaling `±1` and have equal signed discriminants.

The existence proof minimizes the absolute discriminant among integral equations. Local
approximation and a generator of a prime ideal give an integral equation of smaller absolute
discriminant whenever the chosen equation fails to be minimal at that place. For uniqueness,
equal discriminant valuations give a unit scaling at every place, and local descent gives
integer translations.

Source: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer,
2009, Chapter VIII, §8, Proposition VIII.8.2 and Corollary VIII.8.3, pp. 244–245 (existence),
and Chapter VII, Proposition VII.1.3(b), p. 186 (local uniqueness),
doi:10.1007/978-0-387-09494-6.
-/

namespace MetaMathlibExt

@[expose] public section

open IsDedekindDomain NumberField WithZero
open WeierstrassCurve

private theorem integer_of_valuation_le_one (x : ℚ)
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.valuation ℚ x ≤ 1) :
    ∃ n : ℤ, (n : ℚ) = x := by
  obtain ⟨n, hn⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one ℚ x h
  exact ⟨Rat.ringOfIntegersEquiv n, by simpa using hn⟩

private theorem integer_valuation_le_one (n : ℤ) (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  rw [← Rat.ringOfIntegersEquiv_symm_apply_coe n,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one _

private theorem integralAt_baseChange (M : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum (𝓞 ℚ)) : (M.baseChange ℚ).IsIntegralAt v :=
  ⟨integer_valuation_le_one M.a₁ v, integer_valuation_le_one M.a₂ v,
    integer_valuation_le_one M.a₃ v, integer_valuation_le_one M.a₄ v,
    integer_valuation_le_one M.a₆ v⟩

private theorem local_translations_integral (M : WeierstrassCurve ℤ) (D : VariableChange ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hD : (D • M.baseChange ℚ).IsIntegralAt v)
    (hu : v.valuation ℚ (D.u : ℚ) ≤ 1) :
    v.valuation ℚ D.r ≤ 1 ∧ v.valuation ℚ D.s ≤ 1 ∧ v.valuation ℚ D.t ≤ 1 := by
  let A : VariableChange ℚ := ⟨D.u⁻¹, 0, 0, 0⟩
  let T : VariableChange ℚ := ⟨1, D.r, D.s, D.t⟩
  have hAT : A * D = T := by ext <;> simp [A, T, VariableChange.mul_def]
  have hT : (T • M.baseChange ℚ).IsIntegralAt v := by
    rw [← hAT, mul_smul]
    simp only [IsIntegralAt]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [variableChange_a₁]
      simpa [A] using mul_le_one' hu hD.1
    · rw [variableChange_a₂]
      simpa [A] using mul_le_one' (pow_le_one' hu 2) hD.2.1
    · rw [variableChange_a₃]
      simpa [A] using mul_le_one' (pow_le_one' hu 3) hD.2.2.1
    · rw [variableChange_a₄]
      simpa [A] using mul_le_one' (pow_le_one' hu 4) hD.2.2.2.1
    · rw [variableChange_a₆]
      simpa [A] using mul_le_one' (pow_le_one' hu 6) hD.2.2.2.2
  let R := (v.valuation ℚ).integer
  let : IsDiscreteValuationRing R := by
    change IsDiscreteValuationRing (v.valuation ℚ).valuationSubring
    rw [← v.valuationSubringAtPrime_eq_valuationSubring]
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 ℚ) v.ne_bot _
  let : IsIntegral R (M.baseChange ℚ) :=
    (isIntegralAt_iff_isIntegral _ v).mp (integralAt_baseChange M v)
  let : IsIntegral R (T • M.baseChange ℚ) := (isIntegralAt_iff_isIntegral _ v).mp hT
  obtain ⟨C, hC⟩ := variableChange_integral_of_u_integral
    (rfl : T • M.baseChange ℚ = T • M.baseChange ℚ) (u := (1 : Rˣ)) (by simp [T])
  have hr := congrArg VariableChange.r hC
  have hs := congrArg VariableChange.s hC
  have ht := congrArg VariableChange.t hC
  exact ⟨hr ▸ C.r.2, hs ▸ C.s.2, ht ▸ C.t.2⟩

private theorem integral_change_at (M₁ M₂ : WeierstrassCurve ℤ)
    (D : VariableChange ℚ) (hD : D • M₁.baseChange ℚ = M₂.baseChange ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hu : v.valuation ℚ (D.u : ℚ) = 1) :
    v.valuation ℚ D.r ≤ 1 ∧ v.valuation ℚ D.s ≤ 1 ∧ v.valuation ℚ D.t ≤ 1 := by
  apply local_translations_integral M₁ D v _ hu.le
  rw [hD]
  exact integralAt_baseChange M₂ v

private theorem integral_change (M₁ M₂ : WeierstrassCurve ℤ) (D : VariableChange ℚ)
    (hD : D • M₁.baseChange ℚ = M₂.baseChange ℚ)
    (hu : ∀ v : HeightOneSpectrum (𝓞 ℚ), v.valuation ℚ (D.u : ℚ) = 1) :
    ∃ C : VariableChange ℤ, C • M₁ = M₂ ∧
      ((C.u : ℤ) = 1 ∨ (C.u : ℤ) = -1) ∧ M₁.Δ = M₂.Δ := by
  obtain ⟨a, ha⟩ := integer_of_valuation_le_one (D.u : ℚ) (fun v ↦ (hu v).le)
  obtain ⟨b, hb⟩ := integer_of_valuation_le_one (D.u⁻¹ : ℚˣ)
    (fun v ↦ by simp [hu v])
  let u : ℤˣ := ⟨a, b, by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ha, hb]
    exact D.u.val_inv, by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ha, hb]
    exact D.u.inv_val⟩
  obtain ⟨r, hr⟩ := integer_of_valuation_le_one D.r
    (fun v ↦ (integral_change_at M₁ M₂ D hD v (hu v)).1)
  obtain ⟨s, hs⟩ := integer_of_valuation_le_one D.s
    (fun v ↦ (integral_change_at M₁ M₂ D hD v (hu v)).2.1)
  obtain ⟨t, ht⟩ := integer_of_valuation_le_one D.t
    (fun v ↦ (integral_change_at M₁ M₂ D hD v (hu v)).2.2)
  let C : VariableChange ℤ := ⟨u, r, s, t⟩
  have hC : C.baseChange ℚ = D := by
    ext
    · exact ha
    · exact hr
    · exact hs
    · exact ht
  have hCM : C • M₁ = M₂ := by
    apply map_injective (f := Int.castRingHom ℚ) Int.cast_injective
    change (C • M₁).map (algebraMap ℤ ℚ) = M₂.map (algebraMap ℤ ℚ)
    rw [← map_variableChange]
    change C.baseChange ℚ • M₁.baseChange ℚ = M₂.baseChange ℚ
    rw [hC]
    exact hD
  refine ⟨C, hCM, ?_, ?_⟩
  · rcases Int.units_eq_one_or C.u with h | h <;> simp [h]
  · rw [← hCM, variableChange_Δ]
    rcases Int.units_eq_one_or C.u with h | h <;> simp [h]

private theorem minimal_models_unique (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (M₁ M₂ : WeierstrassCurve ℤ) (C₁ C₂ : VariableChange ℚ)
    (h₁ : M₁.baseChange ℚ = C₁ • E) (h₂ : M₂.baseChange ℚ = C₂ • E)
    (hm₁ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      v.valuation ℚ (M₁.Δ : ℚ) = exp (-(E.minimalDiscriminantOrd v : ℤ)))
    (hm₂ : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      v.valuation ℚ (M₂.Δ : ℚ) = exp (-(E.minimalDiscriminantOrd v : ℤ))) :
    ∃ C : VariableChange ℤ, C • M₁ = M₂ ∧
      ((C.u : ℤ) = 1 ∨ (C.u : ℤ) = -1) ∧ M₁.Δ = M₂.Δ := by
  let D := C₂ * C₁⁻¹
  have hD : D • M₁.baseChange ℚ = M₂.baseChange ℚ := by
    rw [h₁, h₂]
    simp [D, mul_smul]
  apply integral_change M₁ M₂ D hD
  intro v
  have hΔ : v.valuation ℚ (D • M₁.baseChange ℚ).Δ =
      v.valuation ℚ (M₁.baseChange ℚ).Δ := by
    rw [hD]
    simpa [baseChange] using (hm₂ v).trans (hm₁ v).symm
  have h0 : v.valuation ℚ (M₁.baseChange ℚ).Δ ≠ 0 := by
    rw [baseChange, map_Δ]
    change v.valuation ℚ (M₁.Δ : ℚ) ≠ 0
    rw [hm₁ v]
    exact exp_ne_zero
  rw [variableChange_Δ, map_mul, map_pow] at hΔ
  have hp : (v.valuation ℚ (D.u⁻¹ : ℚˣ)) ^ 12 = 1 := by
    apply mul_right_cancel₀ h0
    simpa only [one_mul] using hΔ
  have hi : v.valuation ℚ (D.u⁻¹ : ℚˣ) = 1 :=
    IsMulTorsionFree.eq_of_pow_eq_pow_of_commute (by decide : 12 ≠ 0) (Commute.one_right _)
      (by simpa only [one_pow] using hp)
  simpa only [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] using hi

private def congruenceSubring (v : Valuation ℚ ℤᵐ⁰) (γ : ℤᵐ⁰) : Subring (ℚ × ℚ) where
  carrier := {a | v a.1 ≤ 1 ∧ v a.2 ≤ 1 ∧ v (a.1 - a.2) ≤ γ}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    refine ⟨(v.map_add _ _).trans (max_le ha.1 hb.1),
      (v.map_add _ _).trans (max_le ha.2.1 hb.2.1), ?_⟩
    change v (a.1 + b.1 - (a.2 + b.2)) ≤ γ
    rw [show a.1 + b.1 - (a.2 + b.2) = (a.1 - a.2) + (b.1 - b.2) by ring]
    exact (v.map_add _ _).trans (max_le ha.2.2 hb.2.2)
  neg_mem' {a} ha := by
    refine ⟨?_, ?_, ?_⟩
    · simpa using ha.1
    · simpa using ha.2.1
    · change v (-a.1 - -a.2) ≤ γ
      simpa only [neg_sub_neg, Valuation.map_sub_swap] using ha.2.2
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Prod.fst_mul, map_mul] using mul_le_one' ha.1 hb.1
    · simpa only [Prod.snd_mul, map_mul] using mul_le_one' ha.2.1 hb.2.1
    · change v (a.1 * b.1 - a.2 * b.2) ≤ γ
      rw [show a.1 * b.1 - a.2 * b.2 = a.1 * (b.1 - b.2) + (a.1 - a.2) * b.2 by ring]
      apply (v.map_add _ _).trans
      apply max_le
      · simpa only [map_mul, one_mul] using mul_le_mul' ha.1 hb.2.2
      · simpa only [map_mul, mul_one] using mul_le_mul' ha.2.2 hb.2.1

private theorem translation_close (M : WeierstrassCurve ℤ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (γ : ℤᵐ⁰) (D : VariableChange ℚ)
    (hD : v.valuation ℚ D.r ≤ 1 ∧ v.valuation ℚ D.s ≤ 1 ∧ v.valuation ℚ D.t ≤ 1)
    (r s t : ℤ) (hr : v.valuation ℚ ((r : ℚ) - D.r) ≤ γ)
    (hs : v.valuation ℚ ((s : ℚ) - D.s) ≤ γ) (ht : v.valuation ℚ ((t : ℚ) - D.t) ≤ γ)
    (hz : ∀ n : ℤ, v.valuation ℚ (n : ℚ) ≤ 1) :
    let T : VariableChange ℚ := ⟨1, D.r, D.s, D.t⟩
    let T' : VariableChange ℚ := ⟨1, r, s, t⟩
    let W := M.baseChange ℚ
    v.valuation ℚ ((T' • W).a₁ - (T • W).a₁) ≤ γ ∧
      v.valuation ℚ ((T' • W).a₂ - (T • W).a₂) ≤ γ ∧
      v.valuation ℚ ((T' • W).a₃ - (T • W).a₃) ≤ γ ∧
      v.valuation ℚ ((T' • W).a₄ - (T • W).a₄) ≤ γ ∧
      v.valuation ℚ ((T' • W).a₆ - (T • W).a₆) ≤ γ := by
  let S := congruenceSubring (v.valuation ℚ) γ
  let z (n : ℤ) : S := ⟨((n : ℚ), (n : ℚ)), hz n, hz n, by simp⟩
  let rr : S := ⟨((r : ℚ), D.r), hz r, hD.1, hr⟩
  let ss : S := ⟨((s : ℚ), D.s), hz s, hD.2.1, hs⟩
  let tt : S := ⟨((t : ℚ), D.t), hz t, hD.2.2, ht⟩
  let WS : WeierstrassCurve S := ⟨z M.a₁, z M.a₂, z M.a₃, z M.a₄, z M.a₆⟩
  let TS : VariableChange S := ⟨1, rr, ss, tt⟩
  let f : S →+* ℚ := (RingHom.fst ℚ ℚ).comp S.subtype
  let g : S →+* ℚ := (RingHom.snd ℚ ℚ).comp S.subtype
  have hWf : WS.map f = M.baseChange ℚ := by ext <;> rfl
  have hWg : WS.map g = M.baseChange ℚ := by ext <;> rfl
  have hTf : TS.map f = (⟨1, r, s, t⟩ : VariableChange ℚ) := by ext <;> rfl
  have hTg : TS.map g = (⟨1, D.r, D.s, D.t⟩ : VariableChange ℚ) := by ext <;> rfl
  have hf : (TS • WS).map f = (⟨1, r, s, t⟩ : VariableChange ℚ) • M.baseChange ℚ := by
    rw [← map_variableChange, hWf, hTf]
  have hg : (TS • WS).map g = (⟨1, D.r, D.s, D.t⟩ : VariableChange ℚ) • M.baseChange ℚ := by
    rw [← map_variableChange, hWg, hTg]
  dsimp only
  rw [← hf, ← hg]
  exact ⟨(TS • WS).a₁.2.2.2, (TS • WS).a₂.2.2.2, (TS • WS).a₃.2.2.2,
    (TS • WS).a₄.2.2.2, (TS • WS).a₆.2.2.2⟩

private theorem prime_generator (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ p : ℤ, p ≠ 0 ∧ 2 ≤ p.natAbs ∧ v.valuation ℚ (p : ℚ) = exp (-1 : ℤ) ∧
      ∀ w : HeightOneSpectrum (𝓞 ℚ), w ≠ v → w.valuation ℚ (p : ℚ) = 1 := by
  let : IsPrincipalIdealRing (𝓞 ℚ) := IsPrincipalIdealRing.of_surjective
    Rat.ringOfIntegersEquiv.symm.toRingHom Rat.ringOfIntegersEquiv.symm.surjective
  let a := Submodule.IsPrincipal.generator v.asIdeal
  have ha : v.asIdeal = Ideal.span {a} := (Ideal.span_singleton_generator _).symm
  have ha0 : a ≠ 0 := by
    intro h
    apply v.ne_bot
    rw [ha, h, Ideal.span_singleton_zero]
  let p := Rat.ringOfIntegersEquiv a
  have hp : (p : ℚ) = algebraMap (𝓞 ℚ) ℚ a := Rat.ringOfIntegersEquiv_apply_coe _
  have hp0 : p ≠ 0 := by simpa [p] using ha0
  have hvp : v.valuation ℚ (p : ℚ) = exp (-1 : ℤ) := by
    rw [hp, HeightOneSpectrum.valuation_of_algebraMap]
    exact v.intValuation_singleton ha0 ha
  refine ⟨p, hp0, ?_, hvp, ?_⟩
  · have h1 : p.natAbs ≠ 1 := by
      intro h
      rcases Int.natAbs_eq_iff.mp h with h | h
      · have hvp1 : 1 = exp (-1 : ℤ) := by
          simpa only [h, Int.cast_natCast, Nat.cast_one, Int.cast_one, map_one] using hvp
        have he : (0 : ℤ) = -1 := exp_injective (by simpa only [exp_zero] using hvp1)
        omega
      · have hvp1 : 1 = exp (-1 : ℤ) := by
          simpa only [h, Int.cast_neg, Int.cast_natCast, Nat.cast_one, Int.cast_one,
            Valuation.map_neg, map_one] using hvp
        have he : (0 : ℤ) = -1 := exp_injective (by simpa only [exp_zero] using hvp1)
        omega
    have h0 : p.natAbs ≠ 0 := by simpa using hp0
    omega
  · intro w hw
    rw [hp, HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro h
    have hle : v.asIdeal ≤ w.asIdeal := by rw [ha]; exact Ideal.span_le.mpr (by simpa using h)
    apply hw
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle).symm

private theorem model_of_integralAt (W : WeierstrassCurve ℚ)
    (h : ∀ v : HeightOneSpectrum (𝓞 ℚ), W.IsIntegralAt v) :
    ∃ M : WeierstrassCurve ℤ, M.baseChange ℚ = W := by
  have hi : ∀ x : ℚ, (∀ v : HeightOneSpectrum (𝓞 ℚ), v.valuation ℚ x ≤ 1) →
      ∃ n : ℤ, algebraMap ℤ ℚ n = x := by
    intro x hx
    simpa using integer_of_valuation_le_one x hx
  let : IsIntegral ℤ W := isIntegral_of_exists_lift ℤ
    (hi _ (fun v ↦ (h v).1)) (hi _ (fun v ↦ (h v).2.1))
    (hi _ (fun v ↦ (h v).2.2.1)) (hi _ (fun v ↦ (h v).2.2.2.1))
    (hi _ (fun v ↦ (h v).2.2.2.2))
  exact ⟨integralModel ℤ W, baseChange_integralModel_eq _ _⟩

private theorem integral_model_exists (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (M : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      M.baseChange ℚ = C • E ∧ M.Δ ≠ 0 := by
  obtain ⟨c, hc, hC⟩ := E.exists_variableChange_isIntegralAt_forall
  let C : VariableChange ℚ := ⟨(Units.mk0 (c : ℚ) hc)⁻¹, 0, 0, 0⟩
  obtain ⟨M, hM⟩ := model_of_integralAt (C • E) hC
  refine ⟨M, C, hM, ?_⟩
  intro h
  have hz := E.Δ_variableChange_ne_zero C
  rw [← hM, baseChange, map_Δ, h, map_zero] at hz
  exact hz rfl

private theorem coefficient_bound (v : Valuation ℚ ℤᵐ⁰) (q : ℤᵐ⁰) (hq : q ≤ 1)
    (a b : ℚ) (k : ℕ) (hk : k ≤ 6) (hd : v (a - b) ≤ q ^ 6) (hb : v b ≤ q ^ k) :
    v a ≤ q ^ k := by
  have hpow : q ^ 6 ≤ q ^ k := pow_le_pow_of_le_one zero_le hq hk
  rw [← sub_add_cancel a b]
  exact (v.map_add _ _).trans (max_le (hd.trans hpow) hb)

private theorem integralAt_of_unit_scale (M : WeierstrassCurve ℤ) (C : VariableChange ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hu : v.valuation ℚ (C.u : ℚ) = 1)
    (hr : v.valuation ℚ C.r ≤ 1) (hs : v.valuation ℚ C.s ≤ 1) (ht : v.valuation ℚ C.t ≤ 1) :
    (C • M.baseChange ℚ).IsIntegralAt v := by
  let R := (v.valuation ℚ).integer
  let : IsIntegral R (M.baseChange ℚ) :=
    (isIntegralAt_iff_isIntegral _ v).mp (integralAt_baseChange M v)
  let u : Rˣ := ⟨⟨C.u, hu.le⟩,
    ⟨(C.u : ℚ)⁻¹, by change v.valuation ℚ (C.u : ℚ)⁻¹ ≤ 1; simp [hu]⟩,
    Subtype.ext (mul_inv_cancel₀ C.u.ne_zero), Subtype.ext (inv_mul_cancel₀ C.u.ne_zero)⟩
  let CR : VariableChange R := ⟨u, ⟨C.r, hr⟩, ⟨C.s, hs⟩, ⟨C.t, ht⟩⟩
  have hCR : CR.baseChange ℚ = C := by ext <;> rfl
  have hmodel : (CR • integralModel R (M.baseChange ℚ)).baseChange ℚ = C • M.baseChange ℚ := by
    change (CR • integralModel R (M.baseChange ℚ)).map (algebraMap R ℚ) = _
    rw [← map_variableChange]
    change CR.baseChange ℚ • (integralModel R (M.baseChange ℚ)).baseChange ℚ = _
    rw [hCR, baseChange_integralModel_eq]
  exact (isIntegralAt_iff_isIntegral _ v).mpr ⟨_, hmodel.symm⟩

private theorem patch_integralAt (M : WeierstrassCurve ℤ) (D : VariableChange ℚ)
    (v : HeightOneSpectrum (𝓞 ℚ)) (hD : (D • M.baseChange ℚ).IsIntegralAt v)
    (hu : v.valuation ℚ (D.u : ℚ) ≤ 1) (u : ℚˣ)
    (hvu : v.valuation ℚ (u : ℚ) = v.valuation ℚ (D.u : ℚ)) (r s t : ℤ)
    (hr : v.valuation ℚ ((r : ℚ) - D.r) ≤ (v.valuation ℚ (D.u : ℚ)) ^ 6)
    (hs : v.valuation ℚ ((s : ℚ) - D.s) ≤ (v.valuation ℚ (D.u : ℚ)) ^ 6)
    (ht : v.valuation ℚ ((t : ℚ) - D.t) ≤ (v.valuation ℚ (D.u : ℚ)) ^ 6) :
    ((⟨u, r, s, t⟩ : VariableChange ℚ) • M.baseChange ℚ).IsIntegralAt v := by
  let T : VariableChange ℚ := ⟨1, D.r, D.s, D.t⟩
  let T' : VariableChange ℚ := ⟨1, r, s, t⟩
  let A : VariableChange ℚ := ⟨D.u⁻¹, 0, 0, 0⟩
  have hAT : A * D = T := by ext <;> simp [A, T, VariableChange.mul_def]
  have hclose := translation_close M v ((v.valuation ℚ (D.u : ℚ)) ^ 6) D
    (local_translations_integral M D v hD hu) r s t hr hs ht (fun n ↦ integer_valuation_le_one n v)
  change v.valuation ℚ ((T' • M.baseChange ℚ).a₁ - (T • M.baseChange ℚ).a₁) ≤ _ ∧
    v.valuation ℚ ((T' • M.baseChange ℚ).a₂ - (T • M.baseChange ℚ).a₂) ≤ _ ∧
    v.valuation ℚ ((T' • M.baseChange ℚ).a₃ - (T • M.baseChange ℚ).a₃) ≤ _ ∧
    v.valuation ℚ ((T' • M.baseChange ℚ).a₄ - (T • M.baseChange ℚ).a₄) ≤ _ ∧
    v.valuation ℚ ((T' • M.baseChange ℚ).a₆ - (T • M.baseChange ℚ).a₆) ≤ _ at hclose
  have h0 : v.valuation ℚ (T' • M.baseChange ℚ).a₁ ≤ (v.valuation ℚ (D.u : ℚ)) ^ 1 := by
    apply coefficient_bound (v.valuation ℚ) _ hu _ _ 1 (by decide) hclose.1
    rw [← hAT, mul_smul, variableChange_a₁]
    simpa [A] using mul_le_mul' (le_refl (v.valuation ℚ (D.u : ℚ))) hD.1
  have h1 : v.valuation ℚ (T' • M.baseChange ℚ).a₂ ≤ (v.valuation ℚ (D.u : ℚ)) ^ 2 := by
    apply coefficient_bound (v.valuation ℚ) _ hu _ _ 2 (by decide) hclose.2.1
    rw [← hAT, mul_smul, variableChange_a₂]
    simpa [A] using mul_le_mul' (le_refl ((v.valuation ℚ (D.u : ℚ)) ^ 2)) hD.2.1
  have h2 : v.valuation ℚ (T' • M.baseChange ℚ).a₃ ≤ (v.valuation ℚ (D.u : ℚ)) ^ 3 := by
    apply coefficient_bound (v.valuation ℚ) _ hu _ _ 3 (by decide) hclose.2.2.1
    rw [← hAT, mul_smul, variableChange_a₃]
    simpa [A] using mul_le_mul' (le_refl ((v.valuation ℚ (D.u : ℚ)) ^ 3)) hD.2.2.1
  have h3 : v.valuation ℚ (T' • M.baseChange ℚ).a₄ ≤ (v.valuation ℚ (D.u : ℚ)) ^ 4 := by
    apply coefficient_bound (v.valuation ℚ) _ hu _ _ 4 (by decide) hclose.2.2.2.1
    rw [← hAT, mul_smul, variableChange_a₄]
    simpa [A] using mul_le_mul' (le_refl ((v.valuation ℚ (D.u : ℚ)) ^ 4)) hD.2.2.2.1
  have h4 : v.valuation ℚ (T' • M.baseChange ℚ).a₆ ≤ (v.valuation ℚ (D.u : ℚ)) ^ 6 := by
    apply coefficient_bound (v.valuation ℚ) _ hu _ _ 6 (by decide) hclose.2.2.2.2
    rw [← hAT, mul_smul, variableChange_a₆]
    simpa [A] using mul_le_mul' (le_refl ((v.valuation ℚ (D.u : ℚ)) ^ 6)) hD.2.2.2.2
  let S : VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hST : S * T' = (⟨u, r, s, t⟩ : VariableChange ℚ) := by
    ext <;> simp [S, T', VariableChange.mul_def]
  rw [← hST, mul_smul]
  simp only [IsIntegralAt]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [variableChange_a₁]
    simpa [S, hvu] using inv_mul_le_one_of_le₀ h0 zero_le
  · rw [variableChange_a₂]
    simpa [S, hvu] using inv_mul_le_one_of_le₀ h1 zero_le
  · rw [variableChange_a₃]
    simpa [S, hvu] using inv_mul_le_one_of_le₀ h2 zero_le
  · rw [variableChange_a₄]
    simpa [S, hvu] using inv_mul_le_one_of_le₀ h3 zero_le
  · rw [variableChange_a₆]
    simpa [S, hvu] using inv_mul_le_one_of_le₀ h4 zero_le

private theorem minimal_or_improvement (M : WeierstrassCurve ℤ) [(M.baseChange ℚ).IsElliptic]
    (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.valuation ℚ (M.Δ : ℚ) = exp (-((M.baseChange ℚ).minimalDiscriminantOrd v : ℤ)) ∨
      ∃ (N : WeierstrassCurve ℤ) (C : VariableChange ℚ),
        N.baseChange ℚ = C • M.baseChange ℚ ∧ N.Δ ≠ 0 ∧ N.Δ.natAbs < M.Δ.natAbs := by
  obtain ⟨D, hD, hDv⟩ := (M.baseChange ℚ).exists_minimalDiscriminantOrd v
  have h0 : v.valuation ℚ (M.baseChange ℚ).Δ ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (M.baseChange ℚ).isUnit_Δ.ne_zero
  have hD0 : v.valuation ℚ (D • M.baseChange ℚ).Δ ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((M.baseChange ℚ).Δ_variableChange_ne_zero D)
  have hu0 : v.valuation ℚ (D.u : ℚ) ≠ 0 := (Valuation.ne_zero_iff _).mpr D.u.ne_zero
  have hle : v.valuation ℚ (M.baseChange ℚ).Δ ≤ v.valuation ℚ (D • M.baseChange ℚ).Δ := by
    rw [hDv]
    simpa using (M.baseChange ℚ).minimalDiscriminantOrd_le v 1
      (by simpa using integralAt_baseChange M v)
  have hlog := (log_le_log h0 hD0).mpr hle
  rw [variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀,
    log_mul (pow_ne_zero 12 (inv_ne_zero hu0)) h0, log_pow, log_inv] at hlog
  simp only [nsmul_eq_mul] at hlog
  have hlogu : (v.valuation ℚ (D.u : ℚ)).log ≤ 0 := by omega
  have hu : v.valuation ℚ (D.u : ℚ) ≤ 1 := by
    rw [← log_le_log hu0 one_ne_zero, log_one]
    exact hlogu
  let n := (-(v.valuation ℚ (D.u : ℚ)).log).toNat
  have hn : -(n : ℤ) = (v.valuation ℚ (D.u : ℚ)).log := by
    dsimp [n]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have hDu : v.valuation ℚ (D.u : ℚ) = exp (-(n : ℤ)) := by
    rw [hn, exp_log hu0]
  by_cases hn0 : n = 0
  · left
    have hDu1 : v.valuation ℚ (D.u : ℚ) = 1 := by simpa [hn0] using hDu
    rw [← hDv, variableChange_Δ, map_mul, map_pow, Units.val_inv_eq_inv_val, map_inv₀, hDu1]
    simp [baseChange]
  · right
    obtain ⟨p, hp0, hp2, hvp, hwp⟩ := prime_generator v
    have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
    let u : ℚˣ := (Units.mk0 (p : ℚ) hpQ) ^ n
    have hvu : v.valuation ℚ (u : ℚ) = v.valuation ℚ (D.u : ℚ) := by
      rw [hDu]
      simp only [u, Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hvp, ← exp_nsmul]
      congr 1
      simp
    have htrans := local_translations_integral M D v hD hu
    let γ : (ℤᵐ⁰)ˣ := Units.mk0 ((v.valuation ℚ (D.u : ℚ)) ^ 6) (pow_ne_zero 6 hu0)
    obtain ⟨rr, hrr⟩ := v.exists_valuation_sub_lt_of_integer htrans.1 γ
    obtain ⟨ss, hss⟩ := v.exists_valuation_sub_lt_of_integer htrans.2.1 γ
    obtain ⟨tt, htt⟩ := v.exists_valuation_sub_lt_of_integer htrans.2.2 γ
    let r := Rat.ringOfIntegersEquiv rr
    let s := Rat.ringOfIntegersEquiv ss
    let t := Rat.ringOfIntegersEquiv tt
    let C : VariableChange ℚ := ⟨u, r, s, t⟩
    have hCv : (C • M.baseChange ℚ).IsIntegralAt v := by
      apply patch_integralAt M D v hD hu u hvu r s t
      · simpa [r, γ] using hrr.le
      · simpa [s, γ] using hss.le
      · simpa [t, γ] using htt.le
    have hC : ∀ w : HeightOneSpectrum (𝓞 ℚ), (C • M.baseChange ℚ).IsIntegralAt w := by
      intro w
      by_cases hw : w = v
      · simpa [hw] using hCv
      · apply integralAt_of_unit_scale M C w
        · simp [C, u, hwp w hw]
        · exact integer_valuation_le_one r w
        · exact integer_valuation_le_one s w
        · exact integer_valuation_le_one t w
    obtain ⟨N, hN⟩ := model_of_integralAt (C • M.baseChange ℚ) hC
    have hN0 : N.Δ ≠ 0 := by
      intro hz
      have hd := (M.baseChange ℚ).Δ_variableChange_ne_zero C
      rw [← hN, baseChange, map_Δ, hz, map_zero] at hd
      exact hd rfl
    have hδ : (N.Δ : ℚ) = (((p : ℚ) ^ n)⁻¹) ^ 12 * (M.Δ : ℚ) := by
      have he := congrArg WeierstrassCurve.Δ hN
      simpa [baseChange, variableChange_Δ, C, u] using he
    have he : M.Δ = p ^ (12 * n) * N.Δ := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      rw [hδ]
      have hpow : (p : ℚ) ^ (12 * n) = ((p : ℚ) ^ n) ^ 12 := by rw [← pow_mul, Nat.mul_comm]
      rw [hpow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero n hpQ), one_pow, one_mul]
    refine ⟨N, C, hN, hN0, ?_⟩
    have hnpos : 1 ≤ 12 * n := by omega
    have hfactor : 2 ≤ p.natAbs ^ (12 * n) :=
      hp2.trans (le_self_pow (by omega) (by omega))
    have hNpos : 0 < N.Δ.natAbs := by omega
    rw [he, Int.natAbs_mul, Int.natAbs_pow]
    nlinarith

private theorem global_model_exists (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (M : WeierstrassCurve ℤ) (C : VariableChange ℚ),
      M.baseChange ℚ = C • E ∧ M.Δ ≠ 0 ∧
        ∀ v : HeightOneSpectrum (𝓞 ℚ),
          v.valuation ℚ (M.Δ : ℚ) = exp (-(E.minimalDiscriminantOrd v : ℤ)) := by
  classical
  let P (n : ℕ) := ∃ (M : WeierstrassCurve ℤ) (C : VariableChange ℚ),
    M.baseChange ℚ = C • E ∧ M.Δ ≠ 0 ∧ M.Δ.natAbs = n
  have hP : ∃ n, P n := by
    obtain ⟨M, C, hM, h0⟩ := integral_model_exists E
    exact ⟨M.Δ.natAbs, M, C, hM, h0, rfl⟩
  obtain ⟨M, C, hM, h0, hn⟩ := Nat.find_spec hP
  let : (M.baseChange ℚ).IsElliptic := by rw [hM]; infer_instance
  refine ⟨M, C, hM, h0, fun v ↦ ?_⟩
  rcases minimal_or_improvement M v with h | ⟨N, D, hN, hN0, hlt⟩
  · simpa only [hM, minimalDiscriminantOrd_variableChange] using h
  · have hNE : N.baseChange ℚ = (D * C) • E := by rw [hN, hM, mul_smul]
    have hmin := Nat.find_min' hP (show P N.Δ.natAbs from ⟨N, D * C, hNE, hN0, rfl⟩)
    omega

/-- **Global minimal Weierstrass models over ℚ.** Every elliptic curve over `ℚ` has a
Weierstrass model over `ℤ` with nonzero integer discriminant attaining the minimal discriminant
order at every rational prime simultaneously. Any two such models of the same curve are
related by an integral change of variables
`x = u² x' + r`, `y = u³ y' + u² s x' + t`, with `u = ±1` and `r, s, t ∈ ℤ`, and have equal
signed discriminants. Finite places are indexed by the height-one primes of `𝓞 ℚ ≃ ℤ`.

Source: J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer,
2009, Chapter VIII, §8, Proposition VIII.8.2 and Corollary VIII.8.3, pp. 244–245 (existence),
and Chapter VII, Proposition VII.1.3(b), p. 186 (local uniqueness),
doi:10.1007/978-0-387-09494-6. -/
public theorem exists_globalMinimalModel_unique (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    (∃ (M : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
      M.baseChange ℚ = C • E ∧ M.Δ ≠ 0 ∧
        ∀ v : HeightOneSpectrum (𝓞 ℚ),
          v.valuation ℚ (M.Δ : ℚ) = exp (-(E.minimalDiscriminantOrd v : ℤ))) ∧
    ∀ (M₁ M₂ : WeierstrassCurve ℤ) (C₁ C₂ : WeierstrassCurve.VariableChange ℚ),
      M₁.baseChange ℚ = C₁ • E → M₂.baseChange ℚ = C₂ • E →
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        v.valuation ℚ (M₁.Δ : ℚ) = exp (-(E.minimalDiscriminantOrd v : ℤ))) →
      (∀ v : HeightOneSpectrum (𝓞 ℚ),
        v.valuation ℚ (M₂.Δ : ℚ) = exp (-(E.minimalDiscriminantOrd v : ℤ))) →
      ∃ C : WeierstrassCurve.VariableChange ℤ,
        C • M₁ = M₂ ∧ ((C.u : ℤ) = 1 ∨ (C.u : ℤ) = -1) ∧ M₁.Δ = M₂.Δ := by
  exact ⟨global_model_exists E, minimal_models_unique E⟩

end

end MetaMathlibExt
