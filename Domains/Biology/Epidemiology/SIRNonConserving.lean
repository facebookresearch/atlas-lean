/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Domains.Biology.Epidemiology.SIRExistence
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Closed-form solution of the non-population-conserving SIR model

In the non-population-conserving SIR model (SIR-NC) of Borkar and Manjunath, removed individuals
leave the mixing population, so new infections are normalised by the current number `S + I` of
susceptible and infectious individuals rather than by a conserved total:

  `S' = -λ I S / (S + I)`,   `I' = λ I S / (S + I) - γ I`.

While `S, I > 0`, the ratio `x = S / I` solves the linear equation `x' = -(λ - γ) x`, so
`x(t) = C e^{-∫₀ᵗ (λ - γ)}` with `C = S(0) / I(0)`, and `I' = (λ x / (1 + x) - γ) I` is an explicit
linear equation for `I`. A removed sub-compartment `R' = β I` is recovered from `I` by quadrature.
With infections imported at a constant rate `ν` from outside the community, the ratio `r = I / S`
solves `r' = (λ - γ + ν) r + ν`, and `I` is explicit up to one convolution integral against `S`.

## Main definitions

* `IsSolution`: the SIR-NC model, with rates that may depend on time, for `t ≥ 0`.
* `IsImportSolution`: the SIR-NC model with constant rates and imported infections.

## Main results

* `closed_form_solution`: for positive initial values, solutions exist and are given by the
  explicit formulas. For constant rates with `γ > 0`, they stay positive, the removed
  sub-compartment is a quadrature of `I`, an outbreak occurs iff `λ / γ > 1 + I(0) / S(0)`, `S`
  and `I` have closed forms when `λ ≠ γ`, the infectives peak at
  `T_max = (log (C (λ - γ) / γ))⁺ / (λ - γ)` when `λ > γ` and decrease from the start when
  `λ < γ`. For continuous time-dependent rates, `I` is an explicit quadrature, and every time at
  which `I` is largest solves the peak equation. With imported infections, `S` has a closed form
  and `I` is explicit up to one convolution integral.

Uniqueness is proved without a Lipschitz estimate: along any solution the linear equations above
keep `S` and `I` equal to the explicit, positive solution on every interval `[0, T]` on which they
are positive, and a continuation argument shows that they stay positive.

## References

* V. S. Borkar and D. Manjunath, *Revisiting SIR in the age of COVID-19: explicit solutions and
  control problems*, SIAM J. Control Optim. 60 (2022) S370–S395; preprint arXiv:2010.06445,
  §2 (the model, the outbreak condition and Theorem 1) and §3.1 (Theorem 2).
-/

@[expose] public section

open Real Set

namespace Domains.Biology.Epidemiology.SIRNonConserving

/-- **SIR-NC model.** `(S, I)` solves the non-population-conserving SIR model of Borkar and
Manjunath with infection rate `lam` (written `λ` in the source) and removal rate `γ`, both
possibly depending on time, for all times `t ≥ 0`:
`S'(t) = -λ(t) I(t) S(t) / (S(t) + I(t))` and `I'(t) = λ(t) I(t) S(t) / (S(t) + I(t)) - γ(t) I(t)`,
with two-sided derivatives (`HasDerivAt`). The incidence is normalised by the current number
`S + I` of susceptible and infectious individuals; with Lean's convention `a / 0 = 0` it is `0`
when `S + I = 0`. -/
structure IsSolution (lam γ : ℝ → ℝ) (S I : ℝ → ℝ) : Prop where
  /-- Susceptibles are infected at rate `λ(t) I S / (S + I)`. -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t → HasDerivAt S (-(lam t * I t * S t / (S t + I t))) t
  /-- Infectives gain the new infections and are removed at rate `γ(t) I`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I (lam t * I t * S t / (S t + I t) - γ t * I t) t

/-! ### The explicit solution for continuous rates -/

-- The ratio `x(t) = C e^{-∫₀ᵗ (λ - γ)}` of susceptibles to infectives.
private noncomputable def ratioF (lam γ : ℝ → ℝ) (C t : ℝ) : ℝ :=
  C * exp (-∫ s in (0 : ℝ)..t, (lam s - γ s))

-- The per-capita growth rate `λ x / (1 + x) - γ` of the infectives.
private noncomputable def growthF (lam γ : ℝ → ℝ) (C t : ℝ) : ℝ :=
  lam t * ratioF lam γ C t / (1 + ratioF lam γ C t) - γ t

-- The infectives `I(t) = I₀ e^{∫₀ᵗ (λ x / (1 + x) - γ)}`.
private noncomputable def infectedF (lam γ : ℝ → ℝ) (S₀ I₀ t : ℝ) : ℝ :=
  I₀ * exp (∫ s in (0 : ℝ)..t, growthF lam γ (S₀ / I₀) s)

-- The susceptibles `S(t) = x(t) I(t)`.
private noncomputable def susceptibleF (lam γ : ℝ → ℝ) (S₀ I₀ t : ℝ) : ℝ :=
  ratioF lam γ (S₀ / I₀) t * infectedF lam γ S₀ I₀ t

variable {lam γ : ℝ → ℝ} {S I : ℝ → ℝ}

private lemma hasDerivAt_ratioF (hlam : Continuous lam) (hγ : Continuous γ) (C t : ℝ) :
    HasDerivAt (ratioF lam γ C) (-(lam t - γ t) * ratioF lam γ C t) t := by
  have hF : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, (lam s - γ s)) (lam t - γ t) t :=
    ((hlam.sub hγ).integral_hasStrictDerivAt 0 t).hasDerivAt
  have h : HasDerivAt (fun u => C * exp (-∫ s in (0 : ℝ)..u, (lam s - γ s)))
      (C * (exp (-∫ s in (0 : ℝ)..t, (lam s - γ s)) * -(lam t - γ t))) t :=
    hF.neg.exp.const_mul C
  change HasDerivAt (fun u => C * exp (-∫ s in (0 : ℝ)..u, (lam s - γ s))) _ t
  convert h using 1
  simp only [ratioF]
  ring

private lemma ratioF_pos {C : ℝ} (hC : 0 < C) (t : ℝ) : 0 < ratioF lam γ C t :=
  mul_pos hC (exp_pos _)

private lemma continuous_ratioF (hlam : Continuous lam) (hγ : Continuous γ) (C : ℝ) :
    Continuous (ratioF lam γ C) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_ratioF hlam hγ C t).continuousAt

private lemma continuous_growthF (hlam : Continuous lam) (hγ : Continuous γ) {C : ℝ}
    (hC : 0 < C) : Continuous (growthF lam γ C) := by
  have hr := continuous_ratioF hlam hγ C
  exact ((hlam.mul hr).div (continuous_const.add hr)
    fun t => (add_pos one_pos (ratioF_pos hC t)).ne').sub hγ

private lemma hasDerivAt_infectedF (hlam : Continuous lam) (hγ : Continuous γ) {S₀ I₀ : ℝ}
    (hC : 0 < S₀ / I₀) (t : ℝ) :
    HasDerivAt (infectedF lam γ S₀ I₀) (growthF lam γ (S₀ / I₀) t * infectedF lam γ S₀ I₀ t)
      t := by
  have hF : HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, growthF lam γ (S₀ / I₀) s)
      (growthF lam γ (S₀ / I₀) t) t :=
    ((continuous_growthF hlam hγ hC).integral_hasStrictDerivAt 0 t).hasDerivAt
  have h : HasDerivAt (fun u => I₀ * exp (∫ s in (0 : ℝ)..u, growthF lam γ (S₀ / I₀) s))
      (I₀ * (exp (∫ s in (0 : ℝ)..t, growthF lam γ (S₀ / I₀) s) * growthF lam γ (S₀ / I₀) t))
      t :=
    hF.exp.const_mul I₀
  change HasDerivAt (fun u => I₀ * exp (∫ s in (0 : ℝ)..u, growthF lam γ (S₀ / I₀) s)) _ t
  convert h using 1
  simp only [infectedF]
  ring

private lemma infectedF_pos {S₀ I₀ : ℝ} (hI₀ : 0 < I₀) (t : ℝ) :
    0 < infectedF lam γ S₀ I₀ t :=
  mul_pos hI₀ (exp_pos _)

-- The explicit pair solves the model.
private lemma isSolution_explicit (hlam : Continuous lam) (hγ : Continuous γ) {S₀ I₀ : ℝ}
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    IsSolution lam γ (susceptibleF lam γ S₀ I₀) (infectedF lam γ S₀ I₀) := by
  have hC : 0 < S₀ / I₀ := div_pos hS₀ hI₀
  refine ⟨fun t _ => ?_, fun t _ => ?_⟩
  · have h := (hasDerivAt_ratioF hlam hγ (S₀ / I₀) t).mul (hasDerivAt_infectedF hlam hγ hC t)
    have hr := ratioF_pos (lam := lam) (γ := γ) hC t
    have hi := infectedF_pos (lam := lam) (γ := γ) (S₀ := S₀) hI₀ t
    change HasDerivAt (fun u => ratioF lam γ (S₀ / I₀) u * infectedF lam γ S₀ I₀ u) _ t
    convert h using 1
    simp only [susceptibleF, growthF]
    field_simp
    ring
  · have h := hasDerivAt_infectedF hlam hγ hC t
    have hr := ratioF_pos (lam := lam) (γ := γ) hC t
    have hi := infectedF_pos (lam := lam) (γ := γ) (S₀ := S₀) hI₀ t
    convert h using 1
    simp only [susceptibleF, growthF]
    field_simp
    ring

private lemma susceptibleF_pos {S₀ I₀ : ℝ} (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (t : ℝ) :
    0 < susceptibleF lam γ S₀ I₀ t :=
  mul_pos (ratioF_pos (div_pos hS₀ hI₀) t) (infectedF_pos hI₀ t)

private lemma susceptibleF_zero {S₀ I₀ : ℝ} (hI₀ : I₀ ≠ 0) : susceptibleF lam γ S₀ I₀ 0 = S₀ := by
  simp [susceptibleF, ratioF, infectedF, div_mul_cancel₀ _ hI₀]

private lemma infectedF_zero {S₀ I₀ : ℝ} : infectedF lam γ S₀ I₀ 0 = I₀ := by
  simp [infectedF]

/-! ### Uniqueness -/

private lemma IsSolution.continuousOn_susceptible (h : IsSolution lam γ S I) :
    ContinuousOn S (Ici 0) :=
  fun t ht => (h.hasDerivAt_susceptible t ht).continuousAt.continuousWithinAt

private lemma IsSolution.continuousOn_infected (h : IsSolution lam γ S I) :
    ContinuousOn I (Ici 0) :=
  fun t ht => (h.hasDerivAt_infected t ht).continuousAt.continuousWithinAt

-- Where `S, I > 0`, the ratio `S / I` of a solution satisfies `x' = -(λ - γ) x`.
private lemma IsSolution.hasDerivAt_ratio (h : IsSolution lam γ S I) {t : ℝ} (ht : 0 ≤ t)
    (hS : 0 < S t) (hI : 0 < I t) :
    HasDerivAt (fun u => S u / I u) (-(lam t - γ t) * (S t / I t)) t := by
  have hd := (h.hasDerivAt_susceptible t ht).div (h.hasDerivAt_infected t ht) hI.ne'
  convert hd using 1
  have hSI : S t + I t ≠ 0 := (add_pos hS hI).ne'
  field_simp
  ring

-- On a forward interval where `S, I > 0`, a solution is the explicit one.
private lemma IsSolution.eq_explicit_of_pos (hlam : Continuous lam) (hγ : Continuous γ)
    (h : IsSolution lam γ S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0) {T : ℝ}
    (hpos : ∀ t ∈ Icc 0 T, 0 < S t ∧ 0 < I t) :
    ∀ t ∈ Icc 0 T,
      S t = susceptibleF lam γ (S 0) (I 0) t ∧ I t = infectedF lam γ (S 0) (I 0) t := by
  have hC : 0 < S 0 / I 0 := div_pos hS0 hI0
  have hx : ∀ t ∈ Icc 0 T, S t / I t = ratioF lam γ (S 0 / I 0) t := by
    intro t ht
    have hd : ∀ u ∈ Icc 0 T,
        HasDerivAt (fun u => S u / I u) ((fun u => -(lam u - γ u)) u * (S u / I u)) u :=
      fun u hu => h.hasDerivAt_ratio hu.1 (hpos u hu).1 (hpos u hu).2
    have := MathlibExt.Biology.Epidemiology.SIR.eq_mul_exp_integral_of_hasDerivAt
      (g := fun u => -(lam u - γ u)) (by fun_prop) hd t ht
    simp only [intervalIntegral.integral_neg] at this
    rw [this, ratioF]
  have hS : ∀ t ∈ Icc 0 T, S t = ratioF lam γ (S 0 / I 0) t * I t := fun t ht => by
    rw [← hx t ht, div_mul_cancel₀ _ (hpos t ht).2.ne']
  have hI : ∀ t ∈ Icc 0 T, I t = infectedF lam γ (S 0) (I 0) t := by
    have hd : ∀ t ∈ Icc 0 T, HasDerivAt I (growthF lam γ (S 0 / I 0) t * I t) t := by
      intro t ht
      convert h.hasDerivAt_infected t ht.1 using 1
      have hr := ratioF_pos (lam := lam) (γ := γ) hC t
      have hIt := (hpos t ht).2
      rw [hS t ht, growthF]
      field_simp
      ring
    intro t ht
    rw [MathlibExt.Biology.Epidemiology.SIR.eq_mul_exp_integral_of_hasDerivAt
      (continuous_growthF hlam hγ hC).continuousOn hd t ht, infectedF]
  intro t ht
  refine ⟨?_, hI t ht⟩
  rw [hS t ht, hI t ht, susceptibleF]

-- A continuation argument: if `(S, I)` agrees with a pair positive on `[0, ∞)` on every
-- interval `[0, T]` on which `S, I > 0`, and all four functions are continuous on `[0, ∞)`,
-- then the two pairs agree on `[0, ∞)`.
private lemma eq_of_forall_eqOn_of_pos {S I S' I' : ℝ → ℝ} (hS : ContinuousOn S (Ici 0))
    (hI : ContinuousOn I (Ici 0)) (hS' : ContinuousOn S' (Ici 0))
    (hI' : ContinuousOn I' (Ici 0)) (hS'pos : ∀ t, 0 ≤ t → 0 < S' t)
    (hI'pos : ∀ t, 0 ≤ t → 0 < I' t) (hS0 : 0 < S 0) (hI0 : 0 < I 0)
    (hloc : ∀ T, (∀ t ∈ Icc 0 T, 0 < S t ∧ 0 < I t) →
      ∀ t ∈ Icc 0 T, S t = S' t ∧ I t = I' t) :
    ∀ t, 0 ≤ t → S t = S' t ∧ I t = I' t := by
  have hpos : ∀ t, 0 ≤ t → 0 < S t ∧ 0 < I t := by
    by_contra hcon
    push Not at hcon
    set A : Set ℝ := Ici 0 ∩ (S ⁻¹' Iic 0 ∪ I ⁻¹' Iic 0) with hA_def
    have hAc : IsClosed A := by
      rw [hA_def, inter_union_distrib_left]
      exact (hS.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic).union
        (hI.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Iic)
    have hmem : ∀ t, 0 ≤ t → ¬ (0 < S t ∧ 0 < I t) → t ∈ A := fun t ht hc => ⟨ht, by
      by_cases h : 0 < S t
      · exact Or.inr (not_lt.1 fun h' => hc ⟨h, h'⟩)
      · exact Or.inl (not_lt.1 h)⟩
    obtain ⟨t₀, ht₀, hbad⟩ := hcon
    have hAne : A.Nonempty := ⟨t₀, hmem t₀ ht₀ fun h => (hbad h.1).not_gt h.2⟩
    have hAb : BddBelow A := ⟨0, fun t ht => ht.1⟩
    have hτA : sInf A ∈ A := hAc.csInf_mem hAne hAb
    have hgood : ∀ t, 0 ≤ t → t < sInf A → 0 < S t ∧ 0 < I t := fun t ht htτ => by
      by_contra hc
      exact absurd (csInf_le hAb (hmem t ht hc)) (not_le.2 htτ)
    have hτ0 : 0 < sInf A := by
      refine lt_of_le_of_ne hτA.1 fun h => ?_
      have h0 := hτA.2
      rw [← h] at h0
      rcases h0 with h' | h'
      · exact (not_lt.2 h') hS0
      · exact (not_lt.2 h') hI0
    have heq : ∀ t ∈ Ico 0 (sInf A), S t = S' t ∧ I t = I' t := fun t ht =>
      hloc t (fun u hu => hgood u hu.1 (hu.2.trans_lt ht.2)) t ⟨ht.1, le_rfl⟩
    have hcl : Icc 0 (sInf A) ⊆ closure (Ico 0 (sInf A)) := by rw [closure_Ico hτ0.ne]
    have hτ : sInf A ∈ Icc 0 (sInf A) := ⟨hτ0.le, le_rfl⟩
    have hSτ : S (sInf A) = S' (sInf A) :=
      (Set.EqOn.of_subset_closure (fun t ht => (heq t ht).1) (hS.mono Icc_subset_Ici_self)
        (hS'.mono Icc_subset_Ici_self) Ico_subset_Icc_self hcl) hτ
    have hIτ : I (sInf A) = I' (sInf A) :=
      (Set.EqOn.of_subset_closure (fun t ht => (heq t ht).2) (hI.mono Icc_subset_Ici_self)
        (hI'.mono Icc_subset_Ici_self) Ico_subset_Icc_self hcl) hτ
    rcases hτA.2 with h' | h'
    · exact (not_lt.2 h') (hSτ ▸ hS'pos _ hτ0.le)
    · exact (not_lt.2 h') (hIτ ▸ hI'pos _ hτ0.le)
  intro t ht
  exact hloc t (fun u hu => hpos u hu.1) t ⟨ht, le_rfl⟩

-- Every solution with positive initial values is the explicit one, for all `t ≥ 0`.
private lemma IsSolution.eq_explicit (hlam : Continuous lam) (hγ : Continuous γ)
    (h : IsSolution lam γ S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    ∀ t, 0 ≤ t →
      S t = susceptibleF lam γ (S 0) (I 0) t ∧ I t = infectedF lam γ (S 0) (I 0) t := by
  have hsol := isSolution_explicit hlam hγ hS0 hI0
  exact eq_of_forall_eqOn_of_pos h.continuousOn_susceptible h.continuousOn_infected
    hsol.continuousOn_susceptible hsol.continuousOn_infected
    (fun t _ => susceptibleF_pos hS0 hI0 t) (fun t _ => infectedF_pos hI0 t) hS0 hI0
    fun T hpos => h.eq_explicit_of_pos hlam hγ hS0 hI0 hpos

/-! ### Constant rates: the closed form -/

-- The closed-form infectives for constant rates `λ ≠ γ`.
private noncomputable def infectedClosed (lam γ S₀ I₀ t : ℝ) : ℝ :=
  I₀ * ((1 + S₀ / I₀ * exp (-(lam - γ) * t)) / (1 + S₀ / I₀)) ^ (-(lam / (lam - γ))) *
    exp (-γ * t)

-- The closed-form susceptibles for constant rates `λ ≠ γ`.
private noncomputable def susceptibleClosed (lam γ S₀ I₀ t : ℝ) : ℝ :=
  S₀ * ((exp ((lam - γ) * t) + S₀ / I₀) / (1 + S₀ / I₀)) ^ (-(lam / (lam - γ)))

private lemma ratioF_const (lam γ C t : ℝ) :
    ratioF (fun _ => lam) (fun _ => γ) C t = C * exp (-(lam - γ) * t) := by
  simp only [ratioF, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring_nf

private lemma growthF_const (lam γ C t : ℝ) :
    growthF (fun _ => lam) (fun _ => γ) C t =
      lam * (C * exp (-(lam - γ) * t)) / (1 + C * exp (-(lam - γ) * t)) - γ := by
  simp only [growthF, ratioF_const]

private lemma hasDerivAt_infectedClosed {lam γ S₀ I₀ : ℝ} (hne : lam ≠ γ) (hC : 0 < S₀ / I₀)
    (t : ℝ) :
    HasDerivAt (infectedClosed lam γ S₀ I₀)
      (growthF (fun _ => lam) (fun _ => γ) (S₀ / I₀) t * infectedClosed lam γ S₀ I₀ t) t := by
  set C := S₀ / I₀ with hC_def
  have hk : lam - γ ≠ 0 := sub_ne_zero.2 hne
  have hE : 0 < C * exp (-(lam - γ) * t) := mul_pos hC (exp_pos _)
  have hB : 0 < (1 + C * exp (-(lam - γ) * t)) / (1 + C) := by positivity
  have hdB : HasDerivAt (fun u => (1 + C * exp (-(lam - γ) * u)) / (1 + C))
      ((C * (exp (-(lam - γ) * t) * (-(lam - γ) * 1))) / (1 + C)) t :=
    ((((hasDerivAt_id t).const_mul (-(lam - γ))).exp.const_mul C).const_add 1).div_const _
  have hdP := hdB.rpow_const (p := -(lam / (lam - γ))) (Or.inl hB.ne')
  have hdE : HasDerivAt (fun u => exp (-γ * u)) (exp (-γ * t) * (-γ * 1)) t :=
    ((hasDerivAt_id t).const_mul (-γ)).exp
  have h := (hdP.const_mul I₀).mul hdE
  change HasDerivAt (fun u => I₀ * ((1 + C * exp (-(lam - γ) * u)) / (1 + C)) ^
    (-(lam / (lam - γ))) * exp (-γ * u)) _ t
  convert h using 1
  rw [growthF_const, rpow_sub_one hB.ne', infectedClosed, ← hC_def]
  have h1C : 1 + C ≠ 0 := by positivity
  have h1E : 1 + C * exp (-(lam - γ) * t) ≠ 0 := by positivity
  field_simp
  ring

private lemma infectedClosed_zero {lam γ S₀ I₀ : ℝ} (hC : 0 < S₀ / I₀) :
    infectedClosed lam γ S₀ I₀ 0 = I₀ := by
  have h1C : 1 + S₀ / I₀ ≠ 0 := by positivity
  simp [infectedClosed, div_self h1C]

-- For constant rates `λ ≠ γ`, the closed-form infectives are the explicit ones.
private lemma infectedClosed_eq {lam γ S₀ I₀ : ℝ} (hne : lam ≠ γ) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀)
    {t : ℝ} (ht : 0 ≤ t) :
    infectedClosed lam γ S₀ I₀ t = infectedF (fun _ => lam) (fun _ => γ) S₀ I₀ t := by
  have hC : 0 < S₀ / I₀ := div_pos hS₀ hI₀
  have := MathlibExt.Biology.Epidemiology.SIR.eq_mul_exp_integral_of_hasDerivAt (T := t)
    (continuous_growthF continuous_const continuous_const hC).continuousOn
    (fun u _ => hasDerivAt_infectedClosed hne hC u) t ⟨ht, le_rfl⟩
  rw [this, infectedClosed_zero hC, infectedF]

-- For constant rates `λ ≠ γ`, the closed-form susceptibles are `x(t) I(t)`.
private lemma susceptibleClosed_eq_mul {lam γ S₀ I₀ : ℝ} (hne : lam ≠ γ) (hS₀ : 0 < S₀)
    (hI₀ : 0 < I₀) (t : ℝ) :
    susceptibleClosed lam γ S₀ I₀ t =
      ratioF (fun _ => lam) (fun _ => γ) (S₀ / I₀) t * infectedClosed lam γ S₀ I₀ t := by
  have hC : 0 < S₀ / I₀ := div_pos hS₀ hI₀
  have hk : lam - γ ≠ 0 := sub_ne_zero.2 hne
  have hB : 0 ≤ (1 + S₀ / I₀ * exp (-(lam - γ) * t)) / (1 + S₀ / I₀) := by positivity
  have hsplit : (exp ((lam - γ) * t) + S₀ / I₀) / (1 + S₀ / I₀) =
      exp ((lam - γ) * t) * ((1 + S₀ / I₀ * exp (-(lam - γ) * t)) / (1 + S₀ / I₀)) := by
    rw [mul_div_assoc', mul_add, mul_one, mul_left_comm, ← exp_add]
    ring_nf
    simp
  rw [susceptibleClosed, hsplit, mul_rpow (exp_pos _).le hB, ← exp_mul, ratioF_const,
    infectedClosed]
  have hexp : exp ((lam - γ) * t * -(lam / (lam - γ))) =
      exp (-(lam - γ) * t) * exp (-γ * t) := by
    rw [← exp_add]
    congr 1
    field_simp
    ring
  rw [hexp]
  field_simp

/-! ### Consequences along a solution -/

-- Facts about a solution with positive initial values, at a time `t ≥ 0`.
private lemma IsSolution.facts (hlam : Continuous lam) (hγ : Continuous γ)
    (h : IsSolution lam γ S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < S t ∧ 0 < I t ∧ S t = ratioF lam γ (S 0 / I 0) t * I t ∧
      HasDerivAt I (growthF lam γ (S 0 / I 0) t * I t) t := by
  obtain ⟨hSt, hIt⟩ := h.eq_explicit hlam hγ hS0 hI0 t ht
  have hSpos : 0 < S t := hSt ▸ susceptibleF_pos hS0 hI0 t
  have hIpos : 0 < I t := hIt ▸ infectedF_pos hI0 t
  have hSr : S t = ratioF lam γ (S 0 / I 0) t * I t := by rw [hSt, hIt, susceptibleF]
  refine ⟨hSpos, hIpos, hSr, ?_⟩
  convert h.hasDerivAt_infected t ht using 1
  have hr := ratioF_pos (lam := lam) (γ := γ) (div_pos hS0 hI0) t
  rw [hSr, growthF]
  field_simp
  ring

-- A function with a derivative at `a` that is maximal at `a` among later times has a
-- nonpositive derivative there.
private lemma hasDerivAt_nonpos_of_forall_le {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (hle : ∀ t, a ≤ t → f t ≤ f a) : d ≤ 0 :=
  le_of_tendsto hf.tendsto_slope_zero_right
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le)
        (sub_nonpos.2 (hle _ (le_add_of_nonneg_right ht.le))))

-- The outbreak condition: initially `I' > 0` iff `λ / γ > 1 + I(0) / S(0)`.
private lemma IsSolution.deriv_infected_pos_iff {lam γ : ℝ}
    (h : IsSolution (fun _ => lam) (fun _ => γ) S I) (hγ : 0 < γ) (hS0 : 0 < S 0)
    (hI0 : 0 < I 0) : 0 < deriv I 0 ↔ 1 + I 0 / S 0 < lam / γ := by
  rw [(h.hasDerivAt_infected 0 le_rfl).deriv]
  have key : lam * I 0 * S 0 / (S 0 + I 0) - γ * I 0 =
      I 0 * γ * S 0 / (S 0 + I 0) * (lam / γ - (1 + I 0 / S 0)) := by
    field_simp
  rw [key, mul_pos_iff_of_pos_left (by positivity), sub_pos]

-- The sign of the per-capita growth rate for constant rates `λ > γ`: it is
-- `γ (e^{(λ - γ)(T* - t)} - 1) / (1 + C e^{-(λ - γ) t})` with `T* = log (C (λ - γ) / γ) / (λ - γ)`.
private lemma growthF_const_eq {lam γ C : ℝ} (hγ : 0 < γ) (hlt : γ < lam) (hC : 0 < C) (t : ℝ) :
    growthF (fun _ => lam) (fun _ => γ) C t =
      γ * (exp ((lam - γ) * (log (C * (lam - γ) / γ) / (lam - γ) - t)) - 1) /
        (1 + C * exp (-(lam - γ) * t)) := by
  have hk : 0 < lam - γ := sub_pos.2 hlt
  have hz : 0 < C * (lam - γ) / γ := by positivity
  have hE : C * exp (-(lam - γ) * t) =
      γ / (lam - γ) * exp ((lam - γ) * (log (C * (lam - γ) / γ) / (lam - γ) - t)) := by
    rw [mul_sub, exp_sub, mul_div_cancel₀ _ hk.ne', exp_log hz]
    field_simp
    rw [← exp_add]
    ring_nf
    simp
  rw [growthF_const, hE]
  have h1 : 0 < 1 + γ / (lam - γ) *
      exp ((lam - γ) * (log (C * (lam - γ) / γ) / (lam - γ) - t)) := by positivity
  field_simp
  ring

-- The peak of the infectives for constant rates `λ > γ`, at
-- `T = (log (C (λ - γ) / γ))⁺ / (λ - γ)` with `C = S(0) / I(0)`.
private lemma IsSolution.peak {lam γ : ℝ} (h : IsSolution (fun _ => lam) (fun _ => γ) S I)
    (hγ : 0 < γ) (hlt : γ < lam) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    StrictMonoOn I (Icc 0 (posLog (S 0 / I 0 * (lam - γ) / γ) / (lam - γ))) ∧
      StrictAntiOn I (Ici (posLog (S 0 / I 0 * (lam - γ) / γ) / (lam - γ))) ∧
      (∀ t, 0 ≤ t → t ≠ posLog (S 0 / I 0 * (lam - γ) / γ) / (lam - γ) →
        I t < I (posLog (S 0 / I 0 * (lam - γ) / γ) / (lam - γ))) ∧
      (1 ≤ S 0 / I 0 * (lam - γ) / γ →
        HasDerivAt I 0 (posLog (S 0 / I 0 * (lam - γ) / γ) / (lam - γ))) ∧
      (0 < posLog (S 0 / I 0 * (lam - γ) / γ) / (lam - γ) ↔ 0 < deriv I 0) := by
  set C := S 0 / I 0 with hC_def
  have hC : 0 < C := div_pos hS0 hI0
  have hk : 0 < lam - γ := sub_pos.2 hlt
  set Tstar := log (C * (lam - γ) / γ) / (lam - γ) with hTstar
  set T := posLog (C * (lam - γ) / γ) / (lam - γ) with hT_def
  have hTmax : T = max 0 Tstar := by
    rw [hT_def, hTstar, Real.posLog, ← max_div_div_right hk.le, zero_div]
  have hT0 : 0 ≤ T := hTmax ▸ le_max_left _ _
  have hfacts : ∀ t, 0 ≤ t → 0 < S t ∧ 0 < I t ∧
      S t = ratioF (fun _ => lam) (fun _ => γ) C t * I t ∧
      HasDerivAt I (growthF (fun _ => lam) (fun _ => γ) C t * I t) t := fun t ht =>
    h.facts continuous_const continuous_const hS0 hI0 ht
  have hg : ∀ t, growthF (fun _ => lam) (fun _ => γ) C t =
      γ * (exp ((lam - γ) * (Tstar - t)) - 1) / (1 + C * exp (-(lam - γ) * t)) :=
    growthF_const_eq hγ hlt hC
  have hpos_of_lt : ∀ t, t < Tstar → 0 < growthF (fun _ => lam) (fun _ => γ) C t := by
    intro t ht
    rw [hg]
    have h1 : 1 < exp ((lam - γ) * (Tstar - t)) :=
      Real.one_lt_exp_iff.2 (mul_pos hk (sub_pos.2 ht))
    have h2 : 0 < 1 + C * exp (-(lam - γ) * t) := by positivity
    exact div_pos (mul_pos hγ (sub_pos.2 h1)) h2
  have hnonpos_of_le : ∀ t, Tstar ≤ t → growthF (fun _ => lam) (fun _ => γ) C t ≤ 0 := by
    intro t ht
    rw [hg]
    have h1 : exp ((lam - γ) * (Tstar - t)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hk.le (sub_nonpos.2 ht))
    have h2 : 0 < 1 + C * exp (-(lam - γ) * t) := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ.le
      (sub_nonpos.2 h1)) h2.le
  have hneg_of_lt : ∀ t, Tstar < t → growthF (fun _ => lam) (fun _ => γ) C t < 0 := by
    intro t ht
    rw [hg]
    have h1 : exp ((lam - γ) * (Tstar - t)) < 1 :=
      Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg hk (sub_neg.2 ht))
    have h2 : 0 < 1 + C * exp (-(lam - γ) * t) := by positivity
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hγ (sub_neg.2 h1)) h2
  have hcont : ContinuousOn I (Ici 0) := h.continuousOn_infected
  have hmono : StrictMonoOn I (Icc 0 T) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 T) (hcont.mono Icc_subset_Ici_self)
      fun t ht => ?_
    rw [interior_Icc] at ht
    obtain ⟨-, hIt, -, hd⟩ := hfacts t ht.1.le
    rw [hd.deriv]
    have htT : t < Tstar := by
      have h1 := ht.2
      rw [hTmax, lt_max_iff] at h1
      exact h1.resolve_left (not_lt.2 ht.1.le)
    exact mul_pos (hpos_of_lt t htT) hIt
  have hanti : StrictAntiOn I (Ici T) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici T) (hcont.mono (Ici_subset_Ici.2 hT0))
      fun t ht => ?_
    rw [interior_Ici] at ht
    obtain ⟨-, hIt, -, hd⟩ := hfacts t (hT0.trans ht.le)
    rw [hd.deriv]
    have htT : Tstar < t := lt_of_le_of_lt (hTmax ▸ le_max_right _ _) ht
    exact mul_neg_of_neg_of_pos (hneg_of_lt t htT) hIt
  refine ⟨hmono, hanti, fun t ht htne => ?_, fun hz => ?_, ?_⟩
  · rcases lt_or_gt_of_ne htne with hlt' | hgt
    · exact hmono ⟨ht, hlt'.le⟩ ⟨hT0, le_rfl⟩ hlt'
    · exact hanti (show T ∈ Ici T from le_rfl) (show t ∈ Ici T from hgt.le) hgt
  · have hTeq : T = Tstar := by
      rw [hTmax, max_eq_right]
      exact div_nonneg (log_nonneg hz) hk.le
    obtain ⟨-, -, -, hd⟩ := hfacts T hT0
    have hzero : growthF (fun _ => lam) (fun _ => γ) C T = 0 := by
      rw [hTeq, hg, sub_self, mul_zero, exp_zero, sub_self, mul_zero, zero_div]
    simpa [hzero] using hd
  · obtain ⟨-, hI0', -, hd⟩ := hfacts 0 le_rfl
    rw [hd.deriv, hTmax, lt_max_iff]
    constructor
    · rintro (h0 | h0)
      · exact absurd h0 (lt_irrefl 0)
      · exact mul_pos (hpos_of_lt 0 h0) hI0'
    · intro h0
      right
      by_contra hle
      exact (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (hnonpos_of_le 0 (not_lt.1 hle))
        hI0'.le)) h0

-- For constant rates `λ < γ` the infectives decrease from the start.
private lemma IsSolution.strictAntiOn_of_lt {lam γ : ℝ}
    (h : IsSolution (fun _ => lam) (fun _ => γ) S I) (hγ : 0 < γ) (hlt : lam < γ)
    (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    StrictAntiOn I (Ici 0) ∧ ∀ t, 0 ≤ t → deriv I t < 0 := by
  have hderiv : ∀ t, 0 ≤ t → deriv I t < 0 := by
    intro t ht
    obtain ⟨-, hIt, -, hd⟩ := h.facts continuous_const continuous_const hS0 hI0 ht
    rw [hd.deriv]
    refine mul_neg_of_neg_of_pos ?_ hIt
    rw [growthF_const]
    have hE : 0 < S 0 / I 0 * exp (-(lam - γ) * t) := by positivity
    have h1 : 0 < 1 + S 0 / I 0 * exp (-(lam - γ) * t) := by positivity
    rw [sub_neg, div_lt_iff₀ h1]
    nlinarith [mul_pos (sub_pos.2 hlt) hE]
  refine ⟨strictAntiOn_of_deriv_neg (convex_Ici 0) h.continuousOn_infected fun t ht => ?_,
    hderiv⟩
  rw [interior_Ici] at ht
  exact hderiv t ht.le

-- For continuous rates with `λ ≥ 0` and `γ > 0`, every time `T ≥ 0` at which the infectives
-- are largest solves `∫₀ᵀ (λ - γ) = (log (C (λ(T) - γ(T)) / γ(T)))⁺`, the positive part read as
-- `0` when its argument is at most `1`.
private lemma IsSolution.peak_eq (hlam : Continuous lam) (hγ : Continuous γ)
    (h : IsSolution lam γ S I) (hS0 : 0 < S 0) (hI0 : 0 < I 0)
    (hrates : ∀ t, 0 ≤ t → 0 ≤ lam t ∧ 0 < γ t) {T : ℝ} (hT : 0 ≤ T)
    (hmax : ∀ t, 0 ≤ t → I t ≤ I T) :
    ∫ t in (0 : ℝ)..T, (lam t - γ t) =
      if 1 < S 0 / I 0 * (lam T - γ T) / γ T then log (S 0 / I 0 * (lam T - γ T) / γ T)
      else 0 := by
  set C := S 0 / I 0 with hC_def
  have hC : 0 < C := div_pos hS0 hI0
  rcases hT.eq_or_lt with hT0 | hTpos
  · subst hT0
    rw [intervalIntegral.integral_same]
    obtain ⟨-, hI0', -, hd⟩ := h.facts hlam hγ hS0 hI0 le_rfl
    have hd0 := hasDerivAt_nonpos_of_forall_le hd hmax
    have hg0 : growthF lam γ C 0 ≤ 0 := by
      by_contra hpos
      exact (not_lt.2 hd0) (mul_pos (not_le.1 hpos) hI0')
    have hγ0 := (hrates 0 le_rfl).2
    have hr0 : ratioF lam γ C 0 = C := by simp [ratioF]
    rw [growthF, hr0, sub_nonpos, div_le_iff₀ (by positivity)] at hg0
    split_ifs with h1
    · rw [lt_div_iff₀ hγ0] at h1
      nlinarith
    · rfl
  · obtain ⟨-, hIT, -, hd⟩ := h.facts hlam hγ hS0 hI0 hT
    have hloc : IsLocalMax I T :=
      Filter.eventually_of_mem (Ioi_mem_nhds hTpos) fun t ht => hmax t (le_of_lt ht)
    have hgT : growthF lam γ C T = 0 :=
      (mul_eq_zero.1 (hloc.hasDerivAt_eq_zero hd)).resolve_right hIT.ne'
    have hγT := (hrates T hT).2
    have hx : 0 < ratioF lam γ C T := ratioF_pos hC T
    have hrel : ratioF lam γ C T * (lam T - γ T) = γ T := by
      rw [growthF, sub_eq_zero, div_eq_iff (by positivity)] at hgT
      linarith
    have hz : C * (lam T - γ T) / γ T = exp (∫ t in (0 : ℝ)..T, (lam t - γ t)) := by
      have hl : lam T - γ T = γ T / ratioF lam γ C T := by
        field_simp
        linarith
      rw [hl, ratioF, exp_neg]
      field_simp
    have hJ : 0 ≤ ∫ t in (0 : ℝ)..T, (lam t - γ t) := by
      have hge : I 0 ≤ I T := hmax 0 le_rfl
      rw [(h.eq_explicit hlam hγ hS0 hI0 T hT).2, infectedF] at hge
      have hint : 0 ≤ ∫ s in (0 : ℝ)..T, growthF lam γ C s := by
        by_contra hneg
        have h1 := Real.exp_lt_one_iff.2 (not_le.1 hneg)
        nlinarith
      refine hint.trans (intervalIntegral.integral_mono_on hT
        ((continuous_growthF hlam hγ hC).intervalIntegrable _ _)
        ((hlam.sub hγ).intervalIntegrable _ _) fun s hs => ?_)
      have hxs := ratioF_pos (lam := lam) (γ := γ) hC s
      have hls := (hrates s hs.1).1
      have h1 : lam s * ratioF lam γ C s / (1 + ratioF lam γ C s) ≤ lam s := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      rw [growthF]
      linarith
    rw [hz]
    split_ifs with h1
    · rw [log_exp]
    · exact le_antisymm (not_lt.1 fun hpos => h1 (Real.one_lt_exp_iff.2 hpos)) hJ

-- The removed sub-compartment `R' = β I`, `R(0) = 0`, has a solution, and every solution is
-- the quadrature `R(t) = β ∫₀ᵗ I`.
private lemma IsSolution.removed (h : IsSolution lam γ S I) (β : ℝ) :
    (∃ R : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt R (β * I t) t) ∧ R 0 = 0) ∧
      ∀ R : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt R (β * I t) t) → R 0 = 0 →
        ∀ t, 0 ≤ t → R t = β * ∫ s in (0 : ℝ)..t, I s := by
  have hcont := h.continuousOn_infected
  refine ⟨?_, fun R hR hR0 t ht => ?_⟩
  · have hc : Continuous fun t => I (max t 0) :=
      hcont.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
    refine ⟨fun t => β * ∫ s in (0 : ℝ)..t, I (max s 0), fun t ht => ?_, by simp⟩
    have := ((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul β
    simpa [max_eq_left ht] using this
  · have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := R)
      (f' := fun s => β * I s) (fun s hs => hR s (by rw [uIcc_of_le ht] at hs; exact hs.1))
      ((continuousOn_const.mul (hcont.mono Icc_subset_Ici_self)).intervalIntegrable_of_Icc ht)
    rw [intervalIntegral.integral_const_mul, hR0, sub_zero] at hint
    exact hint.symm

/-! ### Imported infections -/

/-- **SIR-NC model with imported infections.** `(S, I)` solves the non-population-conserving SIR
model of Borkar and Manjunath with constant infection rate `lam` (written `λ` in the source),
removal rate `γ` and rate `ν` at which susceptibles are infected from outside the community,
for all times `t ≥ 0`: `S'(t) = -λ I(t) S(t) / (S(t) + I(t)) - ν S(t)` and
`I'(t) = λ I(t) S(t) / (S(t) + I(t)) + ν S(t) - γ I(t)`, with two-sided derivatives
(`HasDerivAt`). With Lean's convention `a / 0 = 0` the incidence `λ I S / (S + I)` is `0` when
`S + I = 0`. -/
structure IsImportSolution (lam γ ν : ℝ) (S I : ℝ → ℝ) : Prop where
  /-- Susceptibles are infected within the community and from outside it. -/
  hasDerivAt_susceptible : ∀ t, 0 ≤ t →
    HasDerivAt S (-(lam * I t * S t / (S t + I t)) - ν * S t) t
  /-- Infectives gain both kinds of infections and are removed at rate `γ I`. -/
  hasDerivAt_infected : ∀ t, 0 ≤ t →
    HasDerivAt I (lam * I t * S t / (S t + I t) + ν * S t - γ * I t) t

-- The ratio `r(t) = I(t) / S(t)`, which solves `r' = (λ - γ + ν) r + ν`.
private noncomputable def importRatio (lam γ ν r₀ t : ℝ) : ℝ :=
  (r₀ + ν / (lam - γ + ν)) * exp ((lam - γ + ν) * t) - ν / (lam - γ + ν)

-- The base `(1 + C₁ e^{-(λ - γ + ν) t}) / (1 + C₁)` of the closed form, with
-- `C₁ = S₀ (λ - γ) / (I₀ (λ - γ + ν) + S₀ ν)`.
private noncomputable def importBase (lam γ ν S₀ I₀ t : ℝ) : ℝ :=
  (1 + S₀ * (lam - γ) / (I₀ * (lam - γ + ν) + S₀ * ν) * exp (-(lam - γ + ν) * t)) /
    (1 + S₀ * (lam - γ) / (I₀ * (lam - γ + ν) + S₀ * ν))

-- The closed-form susceptibles.
private noncomputable def importSusceptible (lam γ ν S₀ I₀ t : ℝ) : ℝ :=
  S₀ * importBase lam γ ν S₀ I₀ t ^ (-(lam / (lam - γ))) * exp (-(lam + ν) * t)

-- The closed-form infectives `I = r S`.
private noncomputable def importInfected (lam γ ν S₀ I₀ t : ℝ) : ℝ :=
  importRatio lam γ ν (I₀ / S₀) t * importSusceptible lam γ ν S₀ I₀ t

section Import

variable {lam γ ν S₀ I₀ : ℝ}

private lemma hasDerivAt_importRatio (ha : lam - γ + ν ≠ 0) (r₀ t : ℝ) :
    HasDerivAt (importRatio lam γ ν r₀) ((lam - γ + ν) * importRatio lam γ ν r₀ t + ν) t := by
  have h : HasDerivAt (fun u => (r₀ + ν / (lam - γ + ν)) * exp ((lam - γ + ν) * u) -
      ν / (lam - γ + ν))
      ((r₀ + ν / (lam - γ + ν)) * (exp ((lam - γ + ν) * t) * ((lam - γ + ν) * 1))) t :=
    ((((hasDerivAt_id t).const_mul (lam - γ + ν)).exp).const_mul _).sub_const _
  change HasDerivAt (fun u => (r₀ + ν / (lam - γ + ν)) * exp ((lam - γ + ν) * u) -
      ν / (lam - γ + ν)) _ t
  convert h using 1
  simp only [importRatio]
  field_simp
  ring

private lemma importRatio_zero (r₀ : ℝ) : importRatio lam γ ν r₀ 0 = r₀ := by
  simp [importRatio]

private lemma continuous_importRatio (ha : lam - γ + ν ≠ 0) (r₀ : ℝ) :
    Continuous (importRatio lam γ ν r₀) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_importRatio ha r₀ t).continuousAt

private lemma importRatio_pos (ha : lam - γ + ν ≠ 0) (hν : 0 ≤ ν) {r₀ : ℝ} (hr₀ : 0 < r₀)
    {t : ℝ} (ht : 0 ≤ t) : 0 < importRatio lam γ ν r₀ t := by
  have key : importRatio lam γ ν r₀ t = r₀ * exp ((lam - γ + ν) * t) +
      ν * ((exp ((lam - γ + ν) * t) - 1) / (lam - γ + ν)) := by
    simp only [importRatio]
    field_simp
    ring
  have hq : 0 ≤ (exp ((lam - γ + ν) * t) - 1) / (lam - γ + ν) := by
    rcases lt_or_gt_of_ne ha with hneg | hpos
    · exact div_nonneg_of_nonpos (sub_nonpos.2 (exp_le_one_iff.2
        (mul_nonpos_of_nonpos_of_nonneg hneg.le ht))) hneg.le
    · exact div_nonneg (sub_nonneg.2 (one_le_exp (mul_nonneg hpos.le ht))) hpos.le
  rw [key]
  exact add_pos_of_pos_of_nonneg (mul_pos hr₀ (exp_pos _)) (mul_nonneg hν hq)

private lemma one_add_importConst (ha : lam - γ + ν ≠ 0)
    (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    1 + S₀ * (lam - γ) / (I₀ * (lam - γ + ν) + S₀ * ν) ≠ 0 := by
  rw [show 1 + S₀ * (lam - γ) / (I₀ * (lam - γ + ν) + S₀ * ν) =
      (lam - γ + ν) * (S₀ + I₀) / (I₀ * (lam - γ + ν) + S₀ * ν) by field_simp; ring]
  exact div_ne_zero (mul_ne_zero ha (by positivity)) hD

private lemma importBase_eq (ha : lam - γ + ν ≠ 0) (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (t : ℝ) :
    importBase lam γ ν S₀ I₀ t =
      exp (-(lam - γ + ν) * t) * (1 + importRatio lam γ ν (I₀ / S₀) t) / (1 + I₀ / S₀) := by
  have hSI : S₀ + I₀ ≠ 0 := by positivity
  have hE : exp (-(lam - γ + ν) * t) ≠ 0 := (exp_pos _).ne'
  have he : exp ((lam - γ + ν) * t) = (exp (-(lam - γ + ν) * t))⁻¹ := by
    rw [← exp_neg]
    ring_nf
  have hL : importBase lam γ ν S₀ I₀ t =
      (I₀ * (lam - γ + ν) + S₀ * ν + S₀ * (lam - γ) * exp (-(lam - γ + ν) * t)) /
        ((lam - γ + ν) * (S₀ + I₀)) := by
    unfold importBase
    rw [show 1 + S₀ * (lam - γ) / (I₀ * (lam - γ + ν) + S₀ * ν) * exp (-(lam - γ + ν) * t) =
        (I₀ * (lam - γ + ν) + S₀ * ν + S₀ * (lam - γ) * exp (-(lam - γ + ν) * t)) /
          (I₀ * (lam - γ + ν) + S₀ * ν) by field_simp,
      show 1 + S₀ * (lam - γ) / (I₀ * (lam - γ + ν) + S₀ * ν) =
        (lam - γ + ν) * (S₀ + I₀) / (I₀ * (lam - γ + ν) + S₀ * ν) by field_simp; ring,
      div_div_div_cancel_right₀ hD]
  rw [hL, importRatio, he]
  field_simp
  ring

private lemma importBase_pos (ha : lam - γ + ν ≠ 0) (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0)
    (hν : 0 ≤ ν) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) {t : ℝ} (ht : 0 ≤ t) :
    0 < importBase lam γ ν S₀ I₀ t := by
  rw [importBase_eq ha hD hS₀ hI₀]
  have := importRatio_pos ha hν (div_pos hI₀ hS₀) ht (lam := lam) (γ := γ)
  positivity

private lemma hasDerivAt_importBase (ha : lam - γ + ν ≠ 0)
    (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) {t : ℝ}
    (hr : 1 + importRatio lam γ ν (I₀ / S₀) t ≠ 0) :
    HasDerivAt (importBase lam γ ν S₀ I₀)
      (importBase lam γ ν S₀ I₀ t * (-(lam - γ) / (1 + importRatio lam γ ν (I₀ / S₀) t))) t := by
  have hfun : importBase lam γ ν S₀ I₀ = fun u =>
      exp (-(lam - γ + ν) * u) * (1 + importRatio lam γ ν (I₀ / S₀) u) / (1 + I₀ / S₀) :=
    funext (importBase_eq ha hD hS₀ hI₀)
  have hdE : HasDerivAt (fun u => exp (-(lam - γ + ν) * u))
      (exp (-(lam - γ + ν) * t) * (-(lam - γ + ν) * 1)) t :=
    ((hasDerivAt_id t).const_mul _).exp
  have h : HasDerivAt (fun u =>
      exp (-(lam - γ + ν) * u) * (1 + importRatio lam γ ν (I₀ / S₀) u) / (1 + I₀ / S₀))
      ((exp (-(lam - γ + ν) * t) * (-(lam - γ + ν) * 1) *
          (1 + importRatio lam γ ν (I₀ / S₀) t) +
        exp (-(lam - γ + ν) * t) * ((lam - γ + ν) * importRatio lam γ ν (I₀ / S₀) t + ν)) /
        (1 + I₀ / S₀)) t :=
    (hdE.mul ((hasDerivAt_importRatio ha (I₀ / S₀) t).const_add 1)).div_const _
  rw [hfun]
  refine h.congr_deriv ?_
  have h1 : 1 + I₀ / S₀ ≠ 0 := by positivity
  field_simp
  ring

private lemma hasDerivAt_importSusceptible (ha : lam - γ + ν ≠ 0) (hb : lam - γ ≠ 0)
    (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0) (hν : 0 ≤ ν) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivAt (importSusceptible lam γ ν S₀ I₀)
      (-(lam * importRatio lam γ ν (I₀ / S₀) t / (1 + importRatio lam γ ν (I₀ / S₀) t) + ν) *
        importSusceptible lam γ ν S₀ I₀ t) t := by
  have hr := importRatio_pos ha hν (div_pos hI₀ hS₀) ht (lam := lam) (γ := γ)
  have hB := importBase_pos ha hD hν hS₀ hI₀ ht
  have hdB := hasDerivAt_importBase ha hD hS₀ hI₀ (t := t) (by positivity)
  have hdP := hdB.rpow_const (p := -(lam / (lam - γ))) (Or.inl hB.ne')
  have hdE : HasDerivAt (fun u => exp (-(lam + ν) * u)) (exp (-(lam + ν) * t) * (-(lam + ν) * 1))
      t := ((hasDerivAt_id t).const_mul _).exp
  have h := (hdP.const_mul S₀).mul hdE
  change HasDerivAt (fun u => S₀ * importBase lam γ ν S₀ I₀ u ^ (-(lam / (lam - γ))) *
    exp (-(lam + ν) * u)) _ t
  convert h using 1
  rw [rpow_sub_one hB.ne', importSusceptible]
  field_simp
  ring

private lemma importSusceptible_pos (ha : lam - γ + ν ≠ 0)
    (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0) (hν : 0 ≤ ν) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) {t : ℝ}
    (ht : 0 ≤ t) : 0 < importSusceptible lam γ ν S₀ I₀ t := by
  have hB := importBase_pos ha hD hν hS₀ hI₀ ht
  unfold importSusceptible
  positivity

private lemma importInfected_pos (ha : lam - γ + ν ≠ 0)
    (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0) (hν : 0 ≤ ν) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) {t : ℝ}
    (ht : 0 ≤ t) : 0 < importInfected lam γ ν S₀ I₀ t :=
  mul_pos (importRatio_pos ha hν (div_pos hI₀ hS₀) ht) (importSusceptible_pos ha hD hν hS₀ hI₀ ht)

private lemma importBase_zero (ha : lam - γ + ν ≠ 0) (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0)
    (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) : importBase lam γ ν S₀ I₀ 0 = 1 := by
  rw [importBase_eq ha hD hS₀ hI₀, importRatio_zero]
  have h1 : 1 + I₀ / S₀ ≠ 0 := by positivity
  simp [h1]

private lemma importSusceptible_zero (ha : lam - γ + ν ≠ 0)
    (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    importSusceptible lam γ ν S₀ I₀ 0 = S₀ := by
  simp [importSusceptible, importBase_zero ha hD hS₀ hI₀]

private lemma importInfected_zero (ha : lam - γ + ν ≠ 0)
    (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    importInfected lam γ ν S₀ I₀ 0 = I₀ := by
  rw [importInfected, importRatio_zero, importSusceptible_zero ha hD hS₀ hI₀,
    div_mul_cancel₀ _ hS₀.ne']

-- The explicit pair solves the model with imports.
private lemma isImportSolution_explicit (ha : lam - γ + ν ≠ 0) (hb : lam - γ ≠ 0)
    (hD : I₀ * (lam - γ + ν) + S₀ * ν ≠ 0) (hν : 0 ≤ ν) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    IsImportSolution lam γ ν (importSusceptible lam γ ν S₀ I₀) (importInfected lam γ ν S₀ I₀) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h := hasDerivAt_importSusceptible ha hb hD hν hS₀ hI₀ ht
    have hr := importRatio_pos ha hν (div_pos hI₀ hS₀) ht (lam := lam) (γ := γ)
    have hS := importSusceptible_pos ha hD hν hS₀ hI₀ ht
    convert h using 1
    simp only [importInfected]
    field_simp
    ring
  · have h := (hasDerivAt_importRatio ha (I₀ / S₀) t).mul
      (hasDerivAt_importSusceptible ha hb hD hν hS₀ hI₀ ht)
    have hr := importRatio_pos ha hν (div_pos hI₀ hS₀) ht (lam := lam) (γ := γ)
    have hS := importSusceptible_pos ha hD hν hS₀ hI₀ ht
    change HasDerivAt (fun u => importRatio lam γ ν (I₀ / S₀) u * importSusceptible lam γ ν S₀ I₀ u)
      _ t
    convert h using 1
    simp only [importInfected]
    field_simp
    ring

private lemma IsImportSolution.continuousOn_susceptible (h : IsImportSolution lam γ ν S I) :
    ContinuousOn S (Ici 0) :=
  fun t ht => (h.hasDerivAt_susceptible t ht).continuousAt.continuousWithinAt

private lemma IsImportSolution.continuousOn_infected (h : IsImportSolution lam γ ν S I) :
    ContinuousOn I (Ici 0) :=
  fun t ht => (h.hasDerivAt_infected t ht).continuousAt.continuousWithinAt

-- On a forward interval where `S, I > 0`, a solution with imports is the explicit one.
private lemma IsImportSolution.eq_explicit_of_pos (h : IsImportSolution lam γ ν S I)
    (ha : lam - γ + ν ≠ 0) (hb : lam - γ ≠ 0) (hD : I 0 * (lam - γ + ν) + S 0 * ν ≠ 0)
    (hν : 0 ≤ ν) (hS0 : 0 < S 0) (hI0 : 0 < I 0) {T : ℝ}
    (hpos : ∀ t ∈ Icc 0 T, 0 < S t ∧ 0 < I t) :
    ∀ t ∈ Icc 0 T, S t = importSusceptible lam γ ν (S 0) (I 0) t ∧
      I t = importInfected lam γ ν (S 0) (I 0) t := by
  have hρ : ∀ t ∈ Icc 0 T, I t / S t = importRatio lam γ ν (I 0 / S 0) t := by
    have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun u => I u / S u - importRatio lam γ ν (I 0 / S 0) u)
        ((fun _ => lam - γ + ν) t * (I t / S t - importRatio lam γ ν (I 0 / S 0) t)) t := by
      intro t ht
      obtain ⟨hSt, hIt⟩ := hpos t ht
      have hSI : S t + I t ≠ 0 := (add_pos hSt hIt).ne'
      have h1 := ((h.hasDerivAt_infected t ht.1).div (h.hasDerivAt_susceptible t ht.1)
        hSt.ne').sub (hasDerivAt_importRatio ha (I 0 / S 0) t)
      convert h1 using 1
      field_simp
      ring
    intro t ht
    have h1 := MathlibExt.Biology.Epidemiology.SIR.eq_mul_exp_integral_of_hasDerivAt
      (g := fun _ => lam - γ + ν) continuousOn_const hd t ht
    simp only [importRatio_zero, sub_self, zero_mul] at h1
    linarith
  have hIS : ∀ t ∈ Icc 0 T, I t = importRatio lam γ ν (I 0 / S 0) t * S t := fun t ht => by
    rw [← hρ t ht, div_mul_cancel₀ _ (hpos t ht).1.ne']
  have hrpos : ∀ t ∈ Icc 0 T, 0 < importRatio lam γ ν (I 0 / S 0) t := fun t ht =>
    importRatio_pos ha hν (div_pos hI0 hS0) ht.1
  have hg : ContinuousOn (fun t => -(lam * importRatio lam γ ν (I 0 / S 0) t /
      (1 + importRatio lam γ ν (I 0 / S 0) t) + ν)) (Icc 0 T) := by
    have hr := (continuous_importRatio ha (I 0 / S 0) (lam := lam) (γ := γ)).continuousOn
      (s := Icc 0 T)
    exact (((continuousOn_const.mul hr).div (continuousOn_const.add hr)
      fun t ht => (add_pos one_pos (hrpos t ht)).ne').add continuousOn_const).neg
  have hS : ∀ t ∈ Icc 0 T, S t = importSusceptible lam γ ν (S 0) (I 0) t := by
    have hd : ∀ t ∈ Icc 0 T, HasDerivAt S ((fun t => -(lam * importRatio lam γ ν (I 0 / S 0) t /
        (1 + importRatio lam γ ν (I 0 / S 0) t) + ν)) t * S t) t := by
      intro t ht
      have hSt := (hpos t ht).1
      have hr := hrpos t ht
      convert h.hasDerivAt_susceptible t ht.1 using 1
      rw [hIS t ht]
      field_simp
      ring
    have hd' : ∀ t ∈ Icc 0 T, HasDerivAt (importSusceptible lam γ ν (S 0) (I 0))
        ((fun t => -(lam * importRatio lam γ ν (I 0 / S 0) t /
          (1 + importRatio lam γ ν (I 0 / S 0) t) + ν)) t *
          importSusceptible lam γ ν (S 0) (I 0) t) t :=
      fun t ht => hasDerivAt_importSusceptible ha hb hD hν hS0 hI0 ht.1
    intro t ht
    rw [MathlibExt.Biology.Epidemiology.SIR.eq_mul_exp_integral_of_hasDerivAt hg hd t ht,
      MathlibExt.Biology.Epidemiology.SIR.eq_mul_exp_integral_of_hasDerivAt hg hd' t ht,
      importSusceptible_zero ha hD hS0 hI0]
  intro t ht
  refine ⟨hS t ht, ?_⟩
  rw [hIS t ht, hS t ht, importInfected]

-- Every solution with imports and positive initial values is the explicit one, for `t ≥ 0`.
private lemma IsImportSolution.eq_explicit (h : IsImportSolution lam γ ν S I)
    (ha : lam - γ + ν ≠ 0) (hb : lam - γ ≠ 0) (hD : I 0 * (lam - γ + ν) + S 0 * ν ≠ 0)
    (hν : 0 ≤ ν) (hS0 : 0 < S 0) (hI0 : 0 < I 0) :
    ∀ t, 0 ≤ t → S t = importSusceptible lam γ ν (S 0) (I 0) t ∧
      I t = importInfected lam γ ν (S 0) (I 0) t := by
  have hsol := isImportSolution_explicit ha hb hD hν hS0 hI0
  exact eq_of_forall_eqOn_of_pos h.continuousOn_susceptible h.continuousOn_infected
    hsol.continuousOn_susceptible hsol.continuousOn_infected
    (fun t ht => importSusceptible_pos ha hD hν hS0 hI0 ht)
    (fun t ht => importInfected_pos ha hD hν hS0 hI0 ht) hS0 hI0
    fun T hpos => h.eq_explicit_of_pos ha hb hD hν hS0 hI0 hpos

private lemma integral_exp_neg_mul {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, exp (-a * s) = (1 - exp (-a * t)) / a := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun u => -exp (-a * u) / a) (exp (-a * s)) s := by
    intro s _
    have h1 : HasDerivAt (fun u => -exp (-a * u) / a) (-(exp (-a * s) * (-a * 1)) / a) s :=
      (((hasDerivAt_id s).const_mul (-a)).exp.neg).div_const a
    convert h1 using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun s =>
    exp (-a * s)).intervalIntegrable 0 t)]
  simp only [mul_zero, exp_zero]
  ring

-- The variation-of-constants form of the infectives: one convolution integral against `S`.
private lemma IsImportSolution.infected_eq_conv (h : IsImportSolution lam γ ν S I)
    (ha : lam - γ + ν ≠ 0) (hb : lam - γ ≠ 0) (hD : I 0 * (lam - γ + ν) + S 0 * ν ≠ 0)
    (hν : 0 ≤ ν) (hS0 : 0 < S 0) (hI0 : 0 < I 0) {t : ℝ} (ht : 0 ≤ t) :
    I t = I 0 * importBase lam γ ν (S 0) (I 0) t ^ (-(lam / (lam - γ))) * exp (-γ * t) +
      ν * ∫ s in (0 : ℝ)..t,
        ((1 + S 0 * (lam - γ) / (I 0 * (lam - γ + ν) + S 0 * ν) * exp (-(lam - γ + ν) * t)) /
          (1 + S 0 * (lam - γ) / (I 0 * (lam - γ + ν) + S 0 * ν) * exp (-(lam - γ + ν) * s))) ^
          (-(lam / (lam - γ))) * exp (-γ * (t - s)) * S s := by
  have hexpl := h.eq_explicit ha hb hD hν hS0 hI0
  set B := importBase lam γ ν (S 0) (I 0) with hB_def
  set p := -(lam / (lam - γ)) with hp
  have hBpos : ∀ s, 0 ≤ s → 0 < B s := fun s hs => importBase_pos ha hD hν hS0 hI0 hs
  have h1C := one_add_importConst ha hD hS0 hI0
  have hint : ∀ s ∈ uIcc 0 t,
      ((1 + S 0 * (lam - γ) / (I 0 * (lam - γ + ν) + S 0 * ν) * exp (-(lam - γ + ν) * t)) /
        (1 + S 0 * (lam - γ) / (I 0 * (lam - γ + ν) + S 0 * ν) * exp (-(lam - γ + ν) * s))) ^
        p * exp (-γ * (t - s)) * S s =
      B t ^ p * exp (-γ * t) * S 0 * exp (-(lam - γ + ν) * s) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hBs := hBpos s hs.1
    have hBt := hBpos t ht
    have hratio : (1 + S 0 * (lam - γ) / (I 0 * (lam - γ + ν) + S 0 * ν) *
        exp (-(lam - γ + ν) * t)) /
        (1 + S 0 * (lam - γ) / (I 0 * (lam - γ + ν) + S 0 * ν) * exp (-(lam - γ + ν) * s)) =
        B t / B s := by
      simp only [hB_def, importBase]
      rw [div_div_div_cancel_right₀ h1C]
    rw [hratio, div_rpow hBt.le hBs.le, (hexpl s hs.1).1]
    change B t ^ p / B s ^ p * exp (-γ * (t - s)) * (S 0 * B s ^ p * exp (-(lam + ν) * s)) = _
    have hexp : exp (-γ * (t - s)) * exp (-(lam + ν) * s) =
        exp (-γ * t) * exp (-(lam - γ + ν) * s) := by
      rw [← exp_add, ← exp_add]
      ring_nf
    have hBsp : B s ^ p ≠ 0 := (rpow_pos_of_pos hBs p).ne'
    calc B t ^ p / B s ^ p * exp (-γ * (t - s)) * (S 0 * B s ^ p * exp (-(lam + ν) * s))
        = B t ^ p * S 0 * (exp (-γ * (t - s)) * exp (-(lam + ν) * s)) := by
          field_simp
      _ = B t ^ p * exp (-γ * t) * S 0 * exp (-(lam - γ + ν) * s) := by
          rw [hexp]
          ring
  rw [intervalIntegral.integral_congr hint, intervalIntegral.integral_const_mul,
    integral_exp_neg_mul ha, (hexpl t ht).2, importInfected, importSusceptible, importRatio]
  have he1 : exp (-(lam + ν) * t) = exp (-γ * t) * exp (-(lam - γ + ν) * t) := by
    rw [← exp_add]
    ring_nf
  have he2 : exp ((lam - γ + ν) * t) = (exp (-(lam - γ + ν) * t))⁻¹ := by
    rw [← exp_neg]
    ring_nf
  rw [he1, he2]
  have hE : exp (-(lam - γ + ν) * t) ≠ 0 := (exp_pos _).ne'
  field_simp
  ring

end Import

/-! ### The closed-form solution -/

/-- **Closed-form solution of the non-population-conserving SIR model.** Let `γ > 0`,
`S₀ > 0`, `I₀ > 0` and `C = S₀ / I₀`. For the SIR-NC model (`IsSolution`) with constant
infection rate `λ` (written `lam`) and removal rate `γ`, some solution has `S(0) = S₀` and
`I(0) = I₀`, and every such solution satisfies:

* `S(t) > 0` and `I(t) > 0` for all `t ≥ 0`;
* for every rate `β`, the removed sub-compartment `R' = β I` with `R(0) = 0` (derivatives at
  every `t ≥ 0`) has a solution, and every solution is the quadrature `R(t) = β ∫₀ᵗ I(s) ds`
  for all `t ≥ 0`;
* an outbreak occurs, `I'(0) > 0`, iff `λ / γ > 1 + I₀ / S₀`;
* if `λ ≠ γ`, then for all `t ≥ 0`
  `I(t) = I₀ ((1 + C e^{-(λ - γ) t}) / (1 + C))^{-λ / (λ - γ)} e^{-γ t}` and
  `S(t) = S₀ ((e^{(λ - γ) t} + C) / (1 + C))^{-λ / (λ - γ)}`;
* if `λ > γ`, the infectives peak at `T_max = (log (C (λ - γ) / γ))⁺ / (λ - γ)`: they increase
  strictly for `0 ≤ t ≤ T_max` and decrease strictly for `t ≥ T_max`, so `I(t) < I(T_max)` for
  every `t ≥ 0` other than `T_max`; moreover `I'(T_max) = 0` when `C (λ - γ) / γ ≥ 1`, and
  `T_max > 0` iff `I'(0) > 0`;
* if `λ < γ`, then `I'(t) < 0` for all `t ≥ 0`: the infectives decrease strictly from the start,
  so they peak at `T_max = 0`.

For continuous time-dependent rates `λ(t)` and `γ(t)`, some solution has these initial values,
and every such solution satisfies, for all `t ≥ 0`,
`I(t) = I₀ exp (∫₀ᵗ (λ(s) C e^{-∫₀ˢ (λ - γ)} / (1 + C e^{-∫₀ˢ (λ - γ)}) - γ(s)) ds)`. If moreover
`λ(t) ≥ 0` and `γ(t) > 0` for all `t ≥ 0`, every time `T_max ≥ 0` at which `I` attains its
maximum over `t ≥ 0` solves `∫₀^{T_max} (λ - γ) dt = (log z)⁺` with
`z = C (λ(T_max) - γ(T_max)) / γ(T_max)`, where `(log z)⁺` is read as `0` for `z ≤ 1`, a
nonpositive `z` included.

With imported infections (`IsImportSolution`) at a constant rate `ν ≥ 0`, if `λ ≠ γ`,
`λ - γ + ν ≠ 0` and `I₀ (λ - γ + ν) + S₀ ν ≠ 0`, let `C₁ = S₀ (λ - γ) / (I₀ (λ - γ + ν) + S₀ ν)`.
Some solution has these initial values, and every such solution satisfies, for all `t ≥ 0`,
`S(t) = S₀ ((1 + C₁ e^{-(λ - γ + ν) t}) / (1 + C₁))^{-λ / (λ - γ)} e^{-(λ + ν) t}` and
`I(t) = I₀ ((1 + C₁ e^{-(λ - γ + ν) t}) / (1 + C₁))^{-λ / (λ - γ)} e^{-γ t} +
ν ∫₀ᵗ ((1 + C₁ e^{-(λ - γ + ν) t}) / (1 + C₁ e^{-(λ - γ + ν) s}))^{-λ / (λ - γ)} e^{-γ (t - s)}
S(s) ds`.

All solutions here have two-sided derivatives at every `t ≥ 0`. Source: V. S. Borkar and
D. Manjunath, *Revisiting SIR in the age of COVID-19: explicit solutions and control problems*,
SIAM J. Control Optim. 60 (2022) S370–S395; arXiv:2010.06445, §2 (the model, the outbreak
condition and Theorem 1) and §3.1 (Theorem 2). -/
theorem closed_form_solution {lam γ S₀ I₀ : ℝ} (hγ : 0 < γ) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) :
    ((∃ S I : ℝ → ℝ, IsSolution (fun _ => lam) (fun _ => γ) S I ∧ S 0 = S₀ ∧ I 0 = I₀) ∧
      ∀ S I : ℝ → ℝ, IsSolution (fun _ => lam) (fun _ => γ) S I → S 0 = S₀ → I 0 = I₀ →
        (∀ t, 0 ≤ t → 0 < S t ∧ 0 < I t) ∧
        (∀ β : ℝ, (∃ R : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt R (β * I t) t) ∧ R 0 = 0) ∧
          ∀ R : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivAt R (β * I t) t) → R 0 = 0 →
            ∀ t, 0 ≤ t → R t = β * ∫ s in (0 : ℝ)..t, I s) ∧
        (0 < deriv I 0 ↔ 1 + I₀ / S₀ < lam / γ) ∧
        (lam ≠ γ → ∀ t, 0 ≤ t →
          I t = I₀ * ((1 + S₀ / I₀ * exp (-(lam - γ) * t)) / (1 + S₀ / I₀)) ^
            (-(lam / (lam - γ))) * exp (-γ * t) ∧
          S t = S₀ * ((exp ((lam - γ) * t) + S₀ / I₀) / (1 + S₀ / I₀)) ^
            (-(lam / (lam - γ)))) ∧
        (γ < lam → ∀ T, T = posLog (S₀ / I₀ * (lam - γ) / γ) / (lam - γ) →
          StrictMonoOn I (Icc 0 T) ∧ StrictAntiOn I (Ici T) ∧
          (∀ t, 0 ≤ t → t ≠ T → I t < I T) ∧
          (1 ≤ S₀ / I₀ * (lam - γ) / γ → HasDerivAt I 0 T) ∧ (0 < T ↔ 0 < deriv I 0)) ∧
        (lam < γ → StrictAntiOn I (Ici 0) ∧ ∀ t, 0 ≤ t → deriv I t < 0)) ∧
    (∀ lamt γt : ℝ → ℝ, Continuous lamt → Continuous γt →
      (∃ S I : ℝ → ℝ, IsSolution lamt γt S I ∧ S 0 = S₀ ∧ I 0 = I₀) ∧
      ∀ S I : ℝ → ℝ, IsSolution lamt γt S I → S 0 = S₀ → I 0 = I₀ →
        (∀ t, 0 ≤ t → I t = I₀ * exp (∫ s in (0 : ℝ)..t,
          (lamt s * (S₀ / I₀ * exp (-∫ r in (0 : ℝ)..s, (lamt r - γt r))) /
            (1 + S₀ / I₀ * exp (-∫ r in (0 : ℝ)..s, (lamt r - γt r))) - γt s))) ∧
        ((∀ t, 0 ≤ t → 0 ≤ lamt t ∧ 0 < γt t) → ∀ T, 0 ≤ T → (∀ t, 0 ≤ t → I t ≤ I T) →
          ∫ t in (0 : ℝ)..T, (lamt t - γt t) =
            if 1 < S₀ / I₀ * (lamt T - γt T) / γt T then
              log (S₀ / I₀ * (lamt T - γt T) / γt T) else 0)) ∧
    (∀ ν : ℝ, 0 ≤ ν → lam ≠ γ → lam - γ + ν ≠ 0 → I₀ * (lam - γ + ν) + S₀ * ν ≠ 0 →
      ∀ C₁, C₁ = S₀ * (lam - γ) / (I₀ * (lam - γ + ν) + S₀ * ν) →
      (∃ S I : ℝ → ℝ, IsImportSolution lam γ ν S I ∧ S 0 = S₀ ∧ I 0 = I₀) ∧
      ∀ S I : ℝ → ℝ, IsImportSolution lam γ ν S I → S 0 = S₀ → I 0 = I₀ → ∀ t, 0 ≤ t →
        S t = S₀ * ((1 + C₁ * exp (-(lam - γ + ν) * t)) / (1 + C₁)) ^ (-(lam / (lam - γ))) *
          exp (-(lam + ν) * t) ∧
        I t = I₀ * ((1 + C₁ * exp (-(lam - γ + ν) * t)) / (1 + C₁)) ^ (-(lam / (lam - γ))) *
            exp (-γ * t) +
          ν * ∫ s in (0 : ℝ)..t, ((1 + C₁ * exp (-(lam - γ + ν) * t)) /
            (1 + C₁ * exp (-(lam - γ + ν) * s))) ^ (-(lam / (lam - γ))) *
              exp (-γ * (t - s)) * S s) := by
  refine ⟨⟨⟨susceptibleF _ _ S₀ I₀, infectedF _ _ S₀ I₀,
    isSolution_explicit continuous_const continuous_const hS₀ hI₀, susceptibleF_zero hI₀.ne',
    infectedF_zero⟩, fun S I h hS hI => ?_⟩, fun lamt γt hlamt hγt => ⟨⟨susceptibleF _ _ S₀ I₀,
    infectedF _ _ S₀ I₀, isSolution_explicit hlamt hγt hS₀ hI₀, susceptibleF_zero hI₀.ne',
    infectedF_zero⟩, fun S I h hS hI => ?_⟩,
    fun ν hν hne ha hD C₁ hC₁ => ⟨⟨importSusceptible lam γ ν S₀ I₀, importInfected lam γ ν S₀ I₀,
    isImportSolution_explicit ha (sub_ne_zero.2 hne) hD hν hS₀ hI₀,
    importSusceptible_zero ha hD hS₀ hI₀, importInfected_zero ha hD hS₀ hI₀⟩,
    fun S I h hS hI t ht => ?_⟩⟩
  · subst hS hI
    refine ⟨fun t ht => ?_, h.removed, h.deriv_infected_pos_iff hγ hS₀ hI₀, fun hne t ht => ?_,
      fun hlt T hT => hT ▸ h.peak hγ hlt hS₀ hI₀, fun hlt => h.strictAntiOn_of_lt hγ hlt hS₀ hI₀⟩
    · obtain ⟨h1, h2, -⟩ := h.facts continuous_const continuous_const hS₀ hI₀ ht
      exact ⟨h1, h2⟩
    · obtain ⟨hSt, hIt⟩ := h.eq_explicit continuous_const continuous_const hS₀ hI₀ t ht
      have hIc := (infectedClosed_eq hne hS₀ hI₀ ht).symm
      refine ⟨hIt.trans hIc, ?_⟩
      rw [hSt, susceptibleF, hIc]
      exact (susceptibleClosed_eq_mul hne hS₀ hI₀ t).symm
  · subst hS hI
    exact ⟨fun t ht => (h.eq_explicit hlamt hγt hS₀ hI₀ t ht).2,
      fun hrates T hT hmax => h.peak_eq hlamt hγt hS₀ hI₀ hrates hT hmax⟩
  · subst hS hI hC₁
    exact ⟨(h.eq_explicit ha (sub_ne_zero.2 hne) hD hν hS₀ hI₀ t ht).1,
      h.infected_eq_conv ha (sub_ne_zero.2 hne) hD hν hS₀ hI₀ ht⟩

end Domains.Biology.Epidemiology.SIRNonConserving
