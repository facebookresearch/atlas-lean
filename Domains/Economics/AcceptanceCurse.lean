/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.MarriageMarketWithNoisySignals
import MathlibExt.MeasureTheory.Integral.ProductsOfIntegralsIdentity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The acceptance curse

In the marriage market with noisy signals of H. Chade, "Matching with noise and the acceptance
curse", *Journal of Economic Theory* 129(1) (2006), 81–113, let the women follow reservation-signal
strategies. Then a man's probability of being accepted grows with his type, and when the women's
thresholds grow with their types, so do his payoff of marriage given acceptance and his value of
continuing the search, while that payoff stays below the expected value of his partner given the
signal alone (`acceptance_curse`, Proposition 4 of the paper).

No derivative is used. Monotone likelihood ratios give first-order dominance and a
log-supermodular tail for the signal; the integral identity
`MathlibExt.Economics.IntegralIdentityWanted.integral_identity_products_of_integrals` compares the
payoffs; and the man's functional equation reduces to
`(1 - β) Ψ(y) = ∫ a (γ - β Ψ(y))⁺ m`, whose right side increases with `y`.

## Helpers

Facts about the model, public for other results on it, each with a `--` comment:
`Population.types_compact`, `Population.signals_compact`,
`Population.signalDensity_continuousOn_snd`, `Population.signalDensity_continuousOn_fst`,
`Population.marginal_pos`, `Population.integral_marginal`, `Population.posterior_pos`,
`Population.posterior_continuousOn`, `Population.posterior_integrableOn`,
`Population.integral_posterior`, `Population.mlr_le`, `Population.mlr_setIntegral`,
`measurable_partnerAcceptance`, `partnerAcceptance_nonneg`, `partnerAcceptance_le_one`,
`integrableOn_acceptance`, `integrableOn_acceptance'`, `acceptanceProbability_nonneg`,
`acceptedPayoff_nonneg`, `marriagePayoff_eq` and `marriagePayoff_nonneg`.
-/

@[expose] public section

namespace Domains.Economics.MarriageMarketWithNoisySignals

open MeasureTheory Set

noncomputable section

/-! ### Densities -/

section Densities

variable (P : Population)

-- The type interval is compact.
theorem Population.types_compact : IsCompact P.types := isCompact_Icc

-- The signal interval is compact.
theorem Population.signals_compact : IsCompact P.signals := isCompact_Icc

-- The signal density is continuous in the type, for a signal in its range.
theorem Population.signalDensity_continuousOn_snd {s : ℝ} (hs : s ∈ P.signals) :
    ContinuousOn (fun x => P.signalDensity s x) P.types :=
  P.signal_continuous.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx => ⟨hs, hx⟩

-- The signal density is continuous in the signal, for a type in its range.
theorem Population.signalDensity_continuousOn_fst {x : ℝ} (hx : x ∈ P.types) :
    ContinuousOn (fun s => P.signalDensity s x) P.signals :=
  P.signal_continuous.comp (continuousOn_id.prodMk continuousOn_const) fun _ hs => ⟨hs, hx⟩

-- The marginal density of the signal is positive on the signals.
theorem Population.marginal_pos {s : ℝ} (hs : s ∈ P.signals) : 0 < P.marginal s := by
  have hcont : ContinuousOn (fun x => P.signalDensity s x * P.density x) P.types :=
    (Population.signalDensity_continuousOn_snd P hs).mul P.density_continuous
  obtain ⟨x₀, hx₀, hmin⟩ := (Population.types_compact P).exists_isMinOn
    (nonempty_Icc.2 P.type_lt.le) hcont
  have hpos : 0 < P.signalDensity s x₀ * P.density x₀ :=
    mul_pos (P.signal_pos s hs x₀ hx₀) (P.density_pos x₀ hx₀)
  have hle : ∫ _ in P.types, P.signalDensity s x₀ * P.density x₀ ≤ P.marginal s :=
    setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top (a := P.typeLower)
      (b := P.typeUpper)).ne) (hcont.integrableOn_compact (Population.types_compact P))
      measurableSet_Icc
      fun x hx => hmin hx
  have hvol : 0 < (volume P.types).toReal := by
    simp only [Population.types, Real.volume_Icc]
    rw [ENNReal.toReal_ofReal (by linarith [P.type_lt])]
    linarith [P.type_lt]
  have : 0 < ∫ _ in P.types, P.signalDensity s x₀ * P.density x₀ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
    exact mul_pos hvol hpos
  linarith

-- The posterior density of the type is positive.
theorem Population.posterior_pos {x s : ℝ} (hx : x ∈ P.types) (hs : s ∈ P.signals) :
    0 < P.posterior x s :=
  div_pos (mul_pos (P.signal_pos s hs x hx) (P.density_pos x hx)) (Population.marginal_pos P hs)

-- The posterior density is continuous in the type.
theorem Population.posterior_continuousOn {s : ℝ} (hs : s ∈ P.signals) :
    ContinuousOn (fun x => P.posterior x s) P.types :=
  ((Population.signalDensity_continuousOn_snd P hs).mul P.density_continuous).div_const _

-- The posterior density is integrable over the types.
theorem Population.posterior_integrableOn {s : ℝ} (hs : s ∈ P.signals) :
    IntegrableOn (fun x => P.posterior x s) P.types :=
  (Population.posterior_continuousOn P hs).integrableOn_compact (Population.types_compact P)

-- The posterior is a probability density on the types.
theorem Population.integral_posterior {s : ℝ} (hs : s ∈ P.signals) :
    ∫ x in P.types, P.posterior x s = 1 := by
  unfold Population.posterior
  rw [integral_div]
  exact div_self (Population.marginal_pos P hs).ne'

end Densities

/-! ### Monotone likelihood ratios -/

section MLR

variable (P : Population)

-- The likelihood ratio inequality, weakly, for `c ≤ a` and `x ≤ x'`.
theorem Population.mlr_le {a c x x' : ℝ} (ha : a ∈ P.signals) (hc : c ∈ P.signals)
    (hx : x ∈ P.types) (hx' : x' ∈ P.types) (hca : c ≤ a) (hxx' : x ≤ x') :
    P.signalDensity a x * P.signalDensity c x' ≤ P.signalDensity a x' * P.signalDensity c x := by
  rcases eq_or_lt_of_le hca with rfl | hca'
  · rw [mul_comm]
  rcases eq_or_lt_of_le hxx' with rfl | hxx''
  · exact le_rfl
  have := P.strict_mlr c hc a ha x hx x' hx' hca' hxx''
  linarith

-- Integrated over a set `A` of signals above a set `C`: the likelihood ratio inequality for
-- the probabilities of `A` and `C`.
theorem Population.mlr_setIntegral {A C : Set ℝ} (hA : MeasurableSet A) (hC : MeasurableSet C)
    (hAs : A ⊆ P.signals) (hCs : C ⊆ P.signals) (hCA : ∀ a ∈ A, ∀ c ∈ C, c ≤ a)
    {x x' : ℝ} (hx : x ∈ P.types) (hx' : x' ∈ P.types) (hxx' : x ≤ x') :
    (∫ a in A, P.signalDensity a x) * (∫ c in C, P.signalDensity c x') ≤
      (∫ a in A, P.signalDensity a x') * ∫ c in C, P.signalDensity c x := by
  have hcont : ∀ x ∈ P.types, ∀ x' ∈ P.types,
      ContinuousOn (fun z : ℝ × ℝ => P.signalDensity z.1 x * P.signalDensity z.2 x')
        (P.signals ×ˢ P.signals) := fun x hx x' hx' =>
    ((Population.signalDensity_continuousOn_fst P hx).comp continuousOn_fst
      fun z (hz : z ∈ P.signals ×ˢ P.signals) => hz.1).mul
      ((Population.signalDensity_continuousOn_fst P hx').comp continuousOn_snd
        fun z (hz : z ∈ P.signals ×ˢ P.signals) => hz.2)
  have hint : ∀ x ∈ P.types, ∀ x' ∈ P.types,
      IntegrableOn (fun z : ℝ × ℝ => P.signalDensity z.1 x * P.signalDensity z.2 x') (A ×ˢ C) :=
    fun x hx x' hx' => ((hcont x hx x' hx').integrableOn_compact
      ((Population.signals_compact P).prod (Population.signals_compact P))).mono_set
        (prod_mono hAs hCs)
  have e : ∀ x x', (∫ a in A, P.signalDensity a x) * (∫ c in C, P.signalDensity c x') =
      ∫ z in A ×ˢ C, P.signalDensity z.1 x * P.signalDensity z.2 x' := fun x x' => by
    rw [Measure.volume_eq_prod]
    exact (setIntegral_prod_mul (fun a => P.signalDensity a x) (fun c => P.signalDensity c x')
      A C).symm
  rw [e, e]
  exact setIntegral_mono_on (hint x hx x' hx') (hint x' hx' x hx) (hA.prod hC) fun z hz =>
    Population.mlr_le P (hAs hz.1) (hCs hz.2) hx hx' (hCA _ hz.1 _ hz.2) hxx'

end MLR


/-! ### Tail probabilities of the signal -/

section Tail

variable (P : Population)

/- The probability that the signal about a member of type `y` is at least `w`. -/
private def tail (w y : ℝ) : ℝ := ∫ r in Icc w P.signalUpper, P.signalDensity r y

private theorem signalDensity_integrableOn {y : ℝ} (hy : y ∈ P.types) {A : Set ℝ}
    (hA : A ⊆ P.signals) : IntegrableOn (fun r => P.signalDensity r y) A :=
  ((Population.signalDensity_continuousOn_fst P hy).integrableOn_compact
    (Population.signals_compact P)).mono_set hA

private theorem tail_add {w y : ℝ} (hw : w ∈ P.signals) (hy : y ∈ P.types) :
    tail P w y + ∫ r in Ico P.signalLower w, P.signalDensity r y = 1 := by
  have hunion : Icc w P.signalUpper ∪ Ico P.signalLower w = P.signals := by
    ext r
    simp only [mem_union, mem_Icc, mem_Ico, Population.signals]
    constructor
    · rintro (h | h)
      · exact ⟨hw.1.trans h.1, h.2⟩
      · exact ⟨h.1, h.2.le.trans hw.2⟩
    · intro h
      by_cases hr : w ≤ r
      · exact Or.inl ⟨hr, h.2⟩
      · exact Or.inr ⟨h.1, lt_of_not_ge hr⟩
  have hdisj : Disjoint (Icc w P.signalUpper) (Ico P.signalLower w) :=
    Set.disjoint_left.2 fun r h1 h2 => (not_lt.2 h1.1) h2.2
  rw [tail, ← setIntegral_union hdisj measurableSet_Ico
    (signalDensity_integrableOn P hy fun r hr => ⟨hw.1.trans hr.1, hr.2⟩)
    (signalDensity_integrableOn P hy fun r hr => ⟨hr.1, hr.2.le.trans hw.2⟩), hunion]
  exact P.signal_integral y hy

-- First-order dominance: the tail above `w` grows with the type.
private theorem tail_mono_right {w y y' : ℝ} (hw : w ∈ P.signals) (hy : y ∈ P.types)
    (hy' : y' ∈ P.types) (hyy' : y ≤ y') : tail P w y ≤ tail P w y' := by
  have h := Population.mlr_setIntegral P measurableSet_Icc measurableSet_Ico
    (fun r hr => ⟨hw.1.trans hr.1, hr.2⟩) (fun r hr => ⟨hr.1, hr.2.le.trans hw.2⟩)
    (fun a ha c hc => hc.2.le.trans ha.1) hy hy' hyy'
  change tail P w y * _ ≤ tail P w y' * _ at h
  have e := tail_add P hw hy
  have e' := tail_add P hw hy'
  rw [show ∫ r in Ico P.signalLower w, P.signalDensity r y = 1 - tail P w y by linarith,
    show ∫ r in Ico P.signalLower w, P.signalDensity r y' = 1 - tail P w y' by linarith] at h
  linarith

-- The tail shrinks as the threshold rises.
private theorem tail_anti_left {w w' y : ℝ} (hw : P.signalLower ≤ w) (hww' : w ≤ w')
    (hy : y ∈ P.types) : tail P w' y ≤ tail P w y :=
  setIntegral_mono_set (signalDensity_integrableOn P hy fun _ hr => ⟨hw.trans hr.1, hr.2⟩)
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun r hr =>
      (P.signal_pos r ⟨hw.trans hr.1, hr.2⟩ y hy).le))
    (Filter.Eventually.of_forall fun _ hr => Icc_subset_Icc_left hww' hr)

private theorem tail_nonneg {w y : ℝ} (hw : P.signalLower ≤ w) (hy : y ∈ P.types) :
    0 ≤ tail P w y :=
  setIntegral_nonneg measurableSet_Icc fun r hr => (P.signal_pos r ⟨hw.trans hr.1, hr.2⟩ y hy).le

-- Log-supermodularity of the tail in the threshold and the type.
private theorem tail_logspm {w w' y y' : ℝ} (hw : w ∈ P.signals) (hww' : w ≤ w')
    (hw' : w' ∈ P.signals) (hy : y ∈ P.types) (hy' : y' ∈ P.types) (hyy' : y ≤ y') :
    tail P w' y * tail P w y' ≤ tail P w' y' * tail P w y := by
  have hsplit : ∀ y ∈ P.types,
      tail P w y = tail P w' y + ∫ r in Ico w w', P.signalDensity r y := by
    intro y hy
    have hunion : Icc w P.signalUpper = Icc w' P.signalUpper ∪ Ico w w' := by
      ext r
      simp only [mem_union, mem_Icc, mem_Ico]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hr : w' ≤ r
        · exact Or.inl ⟨hr, h2⟩
        · exact Or.inr ⟨h1, lt_of_not_ge hr⟩
      · rintro (h | h)
        · exact ⟨hww'.trans h.1, h.2⟩
        · exact ⟨h.1, h.2.le.trans hw'.2⟩
    have hdisj : Disjoint (Icc w' P.signalUpper) (Ico w w') :=
      Set.disjoint_left.2 fun r h1 h2 => (not_lt.2 h1.1) h2.2
    rw [tail, hunion, setIntegral_union hdisj measurableSet_Ico
      (signalDensity_integrableOn P hy fun r hr => ⟨hw'.1.trans hr.1, hr.2⟩)
      (signalDensity_integrableOn P hy fun r hr => ⟨hw.1.trans hr.1, hr.2.le.trans hw'.2⟩)]
    rfl
  have h := Population.mlr_setIntegral P measurableSet_Icc measurableSet_Ico
    (A := Icc w' P.signalUpper) (C := Ico w w')
    (fun r hr => ⟨hw'.1.trans hr.1, hr.2⟩) (fun r hr => ⟨hw.1.trans hr.1, hr.2.le.trans hw'.2⟩)
    (fun a ha c hc => hc.2.le.trans ha.1) hy hy' hyy'
  change tail P w' y * _ ≤ tail P w' y' * _ at h
  rw [hsplit y hy, hsplit y' hy']
  nlinarith [h]

end Tail

/-! ### Acceptance by the partner side -/

section Acceptance

private theorem acceptanceSet_eq_Icc {own seen : Population} {σ : StationaryProfile}
    {t : ℝ → ℝ} (hσ : IsReservationProfile own seen σ t) {x : ℝ} (hx : x ∈ own.types) :
    acceptanceSet seen σ x = Icc (t x) seen.signalUpper := by
  ext s
  simp only [acceptanceSet, Set.mem_sep_iff, mem_Icc]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨((hσ x hx).2 s hs).1 h, hs.2⟩
  · rintro ⟨h1, h2⟩
    have hs : s ∈ seen.signals := ⟨(hσ x hx).1.1.trans h1, h2⟩
    exact ⟨hs, ((hσ x hx).2 s hs).2 h1⟩

private theorem partnerAcceptance_eq_tail {own seen : Population} {σ : StationaryProfile}
    {t : ℝ → ℝ} (hσ : IsReservationProfile own seen σ t) {x : ℝ} (hx : x ∈ own.types)
    (y : ℝ) : partnerAcceptance seen σ x y = tail seen (t x) y := by
  rw [partnerAcceptance, acceptanceSet_eq_Icc hσ hx]
  rfl

-- The probability that the partner accepts is measurable in the partner's type.
theorem measurable_partnerAcceptance (own : Population) (σ : StationaryProfile) {y : ℝ}
    (hy : y ∈ own.types) : Measurable fun x => partnerAcceptance own σ x y := by
  classical
  set g : ℝ → ℝ := own.signals.piecewise (fun r => own.signalDensity r y) 0 with hg
  have hgm : Measurable g := (Population.signalDensity_continuousOn_fst own hy).measurable_piecewise
    continuousOn_const measurableSet_Icc
  set E : Set (ℝ × ℝ) := {z | σ.strategy z.1 z.2 = true} with hE
  have hEm : MeasurableSet E := σ.measurable (measurableSet_singleton true)
  have hFm : StronglyMeasurable (Function.uncurry fun x r => E.indicator (fun z => g z.2) (x, r)) :=
    ((hgm.comp measurable_snd).indicator hEm).stronglyMeasurable
  have heq : (fun x => partnerAcceptance own σ x y) =
      fun x => ∫ r, E.indicator (fun z => g z.2) (x, r) := by
    funext x
    have hAm : MeasurableSet (acceptanceSet own σ x) :=
      measurableSet_Icc.inter (hEm.preimage measurable_prodMk_left)
    rw [partnerAcceptance, ← integral_indicator hAm]
    congr 1
    funext r
    by_cases hr : r ∈ own.signals <;> by_cases hs : σ.strategy x r = true <;>
      simp [Set.indicator_apply, acceptanceSet, hr, hs, hE, hg]
  rw [heq]
  exact hFm.integral_prod_right.measurable

-- The probability that the partner accepts is nonnegative.
theorem partnerAcceptance_nonneg (own : Population) (σ : StationaryProfile) {y : ℝ}
    (hy : y ∈ own.types) (x : ℝ) : 0 ≤ partnerAcceptance own σ x y :=
  setIntegral_nonneg_of_ae_restrict (ae_restrict_of_forall_mem
    (measurableSet_Icc.inter
      ((σ.measurable (measurableSet_singleton true)).preimage measurable_prodMk_left))
    fun r hr => (own.signal_pos r hr.1 y hy).le)

-- The probability that the partner accepts is at most one.
theorem partnerAcceptance_le_one (own : Population) (σ : StationaryProfile) {y : ℝ}
    (hy : y ∈ own.types) (x : ℝ) : partnerAcceptance own σ x y ≤ 1 := by
  rw [← own.signal_integral y hy]
  exact setIntegral_mono_set (signalDensity_integrableOn own hy subset_rfl)
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun r hr => (own.signal_pos r hr y hy).le))
    (Filter.Eventually.of_forall fun r hr => hr.1)

-- With a continuous weight `c`, the acceptance integrands are integrable over the types.
theorem integrableOn_acceptance (partner own : Population) (σ : StationaryProfile)
    {y s : ℝ} (hy : y ∈ own.types) (hs : s ∈ partner.signals) {c : ℝ → ℝ}
    (hc : ContinuousOn c partner.types) :
    IntegrableOn (fun x => c x * (partnerAcceptance own σ x y * partner.posterior x s))
      partner.types := by
  have hP : IntegrableOn (fun x => partnerAcceptance own σ x y) partner.types :=
    Measure.integrableOn_of_bounded (M := 1) measure_Icc_lt_top.ne
      (measurable_partnerAcceptance own σ hy).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (partnerAcceptance_nonneg own σ hy x)]
        exact partnerAcceptance_le_one own σ hy x)
  refine (hP.mul_continuousOn (hc.mul (Population.posterior_continuousOn partner hs))
    (Population.types_compact partner)).congr_fun (fun x _ => by simp only [Pi.mul_apply]; ring)
    measurableSet_Icc

end Acceptance


/-! ### Sign form of the integral identity -/

open MathlibExt.Economics.IntegralIdentityWanted in
-- If the integrand over the triangle is nonnegative, `(∫ f h)(∫ g z) ≤ (∫ f g)(∫ z h)`.
private theorem identity_le {a b : ℝ} {f g h z : ℝ → ℝ} (hf : IntegrableOn f (Icc a b))
    (hg : IntegrableOn g (Icc a b)) (hh : IntegrableOn h (Icc a b))
    (hz : IntegrableOn z (Icc a b)) (hfg : IntegrableOn (fun x => f x * g x) (Icc a b))
    (hzh : IntegrableOn (fun x => z x * h x) (Icc a b))
    (hfh : IntegrableOn (fun x => f x * h x) (Icc a b))
    (hgz : IntegrableOn (fun x => g x * z x) (Icc a b))
    (hpos : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t →
      0 ≤ (f s * z t - f t * z s) * (g s * h t - g t * h s)) :
    (∫ x in Icc a b, f x * h x) * (∫ x in Icc a b, g x * z x) ≤
      (∫ x in Icc a b, f x * g x) * ∫ x in Icc a b, z x * h x := by
  have e := integral_identity_products_of_integrals a b f g h z hf hg hh hz hfg hzh hfh hgz
  have hT : MeasurableSet {q : ℝ × ℝ | q ∈ Icc a b ×ˢ Icc a b ∧ q.1 < q.2} :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have h0 := setIntegral_nonneg (μ := volume) hT fun q hq => hpos q.1 hq.1.1 q.2 hq.1.2 hq.2
  linarith

/-! ### The men's acceptance probability and marriage payoff -/

section Payoff

variable {p : Market} {W : StationaryProfile} {ωhat : ℝ → ℝ}

-- The acceptance probability is nonnegative.
theorem acceptanceProbability_nonneg (partner own : Population) (σ : StationaryProfile)
    {s y : ℝ} (hs : s ∈ partner.signals) (hy : y ∈ own.types) :
    0 ≤ acceptanceProbability partner own σ s y :=
  setIntegral_nonneg measurableSet_Icc fun x hx =>
    mul_nonneg (partnerAcceptance_nonneg own σ hy x) (Population.posterior_pos partner hx hs).le

-- The expected payoff of an accepted match is nonnegative.
theorem acceptedPayoff_nonneg (partner own : Population) {β : ℝ} (hβ : β < 1)
    (σ : StationaryProfile) {s y : ℝ} (hs : s ∈ partner.signals) (hy : y ∈ own.types) :
    0 ≤ acceptedPayoff partner own β σ s y :=
  setIntegral_nonneg measurableSet_Icc fun x hx =>
    mul_nonneg (div_nonneg (partner.type_pos.le.trans hx.1) (by linarith))
      (mul_nonneg (partnerAcceptance_nonneg own σ hy x) (Population.posterior_pos partner hx hs).le)

-- The marriage payoff is the accepted payoff divided by the acceptance probability.
theorem marriagePayoff_eq (partner own : Population) (β : ℝ) (σ : StationaryProfile)
    (s y : ℝ) : marriagePayoff partner own β σ s y =
      if acceptanceProbability partner own σ s y = 0 then 0 else
        acceptedPayoff partner own β σ s y / acceptanceProbability partner own σ s y := by
  unfold marriagePayoff acceptedPayoff
  split_ifs
  · rfl
  · rw [← integral_div]
    congr 1
    funext x
    ring

-- The marriage payoff is nonnegative.
theorem marriagePayoff_nonneg (partner own : Population) {β : ℝ} (hβ : β < 1)
    (σ : StationaryProfile) {s y : ℝ} (hs : s ∈ partner.signals) (hy : y ∈ own.types) :
    0 ≤ marriagePayoff partner own β σ s y := by
  rw [marriagePayoff_eq]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (acceptedPayoff_nonneg partner own hβ σ hs hy)
      (acceptanceProbability_nonneg partner own σ hs hy)

-- The acceptance integrand is integrable over the types.
theorem integrableOn_acceptance' (partner own : Population) (σ : StationaryProfile)
    {y s : ℝ} (hy : y ∈ own.types) (hs : s ∈ partner.signals) :
    IntegrableOn (fun x => partnerAcceptance own σ x y * partner.posterior x s) partner.types :=
  (integrableOn_acceptance partner own σ hy hs (c := fun _ => 1) continuousOn_const).congr_fun
    (fun _ _ => one_mul _) measurableSet_Icc

-- Item 1: the acceptance probability grows with the man's type.
private theorem acceptanceProbability_mono (hW : IsReservationProfile p.women p.men W ωhat)
    {θ : ℝ} (hθ : θ ∈ p.women.signals) :
    MonotoneOn (fun y => acceptanceProbability p.women p.men W θ y) p.men.types := by
  intro y hy y' hy' hyy'
  refine setIntegral_mono_on (integrableOn_acceptance' _ _ W hy hθ)
    (integrableOn_acceptance' _ _ W hy' hθ) measurableSet_Icc fun x hx => ?_
  rw [partnerAcceptance_eq_tail hW hx, partnerAcceptance_eq_tail hW hx]
  exact mul_le_mul_of_nonneg_right (tail_mono_right p.men (hW x hx).1 hy hy' hyy')
    (Population.posterior_pos p.women hx hθ).le

private theorem div_one_sub_continuous (β : ℝ) : Continuous fun x : ℝ => x / (1 - β) :=
  continuous_id.div_const _

-- Item 2, monotonicity: the payoff given acceptance grows with the man's type.
private theorem acceptedPayoff_mul_le (hW : IsReservationProfile p.women p.men W ωhat)
    (hmono : MonotoneOn ωhat p.women.types) {θ y y' : ℝ} (hθ : θ ∈ p.women.signals)
    (hy : y ∈ p.men.types) (hy' : y' ∈ p.men.types) (hyy' : y ≤ y') :
    acceptedPayoff p.women p.men p.discount W θ y *
        acceptanceProbability p.women p.men W θ y' ≤
      acceptedPayoff p.women p.men p.discount W θ y' *
        acceptanceProbability p.women p.men W θ y := by
  set β := p.discount
  set k := fun x => p.women.posterior x θ
  set P := fun y x => partnerAcceptance p.men W x y
  have hβ : 0 < 1 - β := by linarith [p.discount_lt_one]
  have h := identity_le (a := p.women.typeLower) (b := p.women.typeUpper)
    (f := fun x => x / (1 - β)) (g := fun x => P y' x * k x) (h := fun x => P y x * k x)
    (z := fun _ => 1) ((div_one_sub_continuous β).integrableOn_Icc)
    (integrableOn_acceptance' _ _ W hy' hθ) (integrableOn_acceptance' _ _ W hy hθ)
    (integrableOn_const measure_Icc_lt_top.ne)
    (integrableOn_acceptance _ _ W hy' hθ (div_one_sub_continuous β).continuousOn)
    (integrableOn_acceptance _ _ W hy hθ (c := fun _ => 1) continuousOn_const)
    (integrableOn_acceptance _ _ W hy hθ (div_one_sub_continuous β).continuousOn)
    ((integrableOn_acceptance' _ _ W hy' hθ).congr_fun (fun x _ => (mul_one _).symm)
      measurableSet_Icc) ?_
  · have e1 : ∫ x in Icc p.women.typeLower p.women.typeUpper, (fun _ => (1 : ℝ)) x * (P y x * k x)
        = acceptanceProbability p.women p.men W θ y := by
      simp only [one_mul]
      rfl
    have e2 : ∫ x in Icc p.women.typeLower p.women.typeUpper, P y' x * k x * (fun _ => (1 : ℝ)) x
        = acceptanceProbability p.women p.men W θ y' := by
      simp only [mul_one]
      rfl
    rw [e1, e2] at h
    exact h
  · intro s hs t ht hst
    have hlog := tail_logspm p.men (hW s hs).1 (hmono hs ht hst.le) (hW t ht).1 hy hy' hyy'
    rw [← partnerAcceptance_eq_tail hW hs, ← partnerAcceptance_eq_tail hW hs,
      ← partnerAcceptance_eq_tail hW ht, ← partnerAcceptance_eq_tail hW ht] at hlog
    have hks := (Population.posterior_pos p.women hs hθ).le
    have hkt := (Population.posterior_pos p.women ht hθ).le
    refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
    · have : s / (1 - β) ≤ t / (1 - β) := div_le_div_of_nonneg_right hst.le hβ.le
      simp only [mul_one]
      linarith
    · have hkk : 0 ≤ k s * k t := mul_nonneg hks hkt
      have : P y' s * k s * (P y t * k t) - P y' t * k t * (P y s * k s) =
          (k s * k t) * (P y t * P y' s - P y' t * P y s) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hkk (by simp only [P]; linarith)

-- Item 2, the bound: the payoff given acceptance is at most the expected discounted type.
private theorem acceptedPayoff_le (hW : IsReservationProfile p.women p.men W ωhat)
    (hmono : MonotoneOn ωhat p.women.types) {θ y : ℝ} (hθ : θ ∈ p.women.signals)
    (hy : y ∈ p.men.types) :
    acceptedPayoff p.women p.men p.discount W θ y ≤
      (∫ x in p.women.types, x / (1 - p.discount) * p.women.posterior x θ) *
        acceptanceProbability p.women p.men W θ y := by
  set β := p.discount
  set k := fun x => p.women.posterior x θ
  set P := fun y x => partnerAcceptance p.men W x y
  have hβ : 0 < 1 - β := by linarith [p.discount_lt_one]
  have h := identity_le (a := p.women.typeLower) (b := p.women.typeUpper)
    (f := fun x => x / (1 - β)) (g := k) (h := fun x => P y x * k x)
    (z := fun _ => 1) ((div_one_sub_continuous β).integrableOn_Icc)
    (Population.posterior_integrableOn p.women hθ) (integrableOn_acceptance' _ _ W hy hθ)
    (integrableOn_const measure_Icc_lt_top.ne)
    (((div_one_sub_continuous β).continuousOn.mul
      (Population.posterior_continuousOn p.women hθ)).integrableOn_compact
        (Population.types_compact p.women))
    (integrableOn_acceptance _ _ W hy hθ (c := fun _ => 1) continuousOn_const)
    (integrableOn_acceptance _ _ W hy hθ (div_one_sub_continuous β).continuousOn)
    ((Population.posterior_integrableOn p.women hθ).congr_fun (fun x _ => (mul_one _).symm)
      measurableSet_Icc) ?_
  · have e1 : ∫ x in Icc p.women.typeLower p.women.typeUpper, (fun _ => (1 : ℝ)) x * (P y x * k x)
        = acceptanceProbability p.women p.men W θ y := by
      simp only [one_mul]
      rfl
    have e2 : ∫ x in Icc p.women.typeLower p.women.typeUpper, k x * (fun _ => (1 : ℝ)) x = 1 := by
      simp only [mul_one]
      exact Population.integral_posterior p.women hθ
    rw [e1, e2, mul_one] at h
    exact h
  · intro s hs t ht hst
    have hanti : P y t ≤ P y s := by
      simp only [P]
      rw [partnerAcceptance_eq_tail hW hs, partnerAcceptance_eq_tail hW ht]
      exact tail_anti_left p.men (hW s hs).1.1 (hmono hs ht hst.le) hy
    have hks := (Population.posterior_pos p.women hs hθ).le
    have hkt := (Population.posterior_pos p.women ht hθ).le
    refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
    · have : s / (1 - β) ≤ t / (1 - β) := div_le_div_of_nonneg_right hst.le hβ.le
      simp only [mul_one]
      linarith
    · have : k s * (P y t * k t) - k t * (P y s * k s) = (k s * k t) * (P y t - P y s) := by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hks hkt) (by linarith)

-- Item 2 for the marriage payoff itself: monotonicity in the man's type.
private theorem marriagePayoff_mono (hW : IsReservationProfile p.women p.men W ωhat)
    (hmono : MonotoneOn ωhat p.women.types) {θ : ℝ} (hθ : θ ∈ p.women.signals) :
    MonotoneOn (fun y => marriagePayoff p.women p.men p.discount W θ y) p.men.types := by
  intro y hy y' hy' hyy'
  have ha := acceptanceProbability_nonneg p.women p.men W hθ hy
  have haa := acceptanceProbability_mono hW hθ hy hy' hyy'
  simp only [marriagePayoff_eq]
  split_ifs with h0 h1 h1
  · exact le_rfl
  · exact div_nonneg (acceptedPayoff_nonneg _ _ p.discount_lt_one W hθ hy')
      (acceptanceProbability_nonneg _ _ W hθ hy')
  · exact absurd h1 (ne_of_gt (lt_of_lt_of_le (lt_of_le_of_ne ha (Ne.symm h0)) haa))
  · have ha0 : 0 < acceptanceProbability p.women p.men W θ y := lt_of_le_of_ne ha (Ne.symm h0)
    rw [div_le_div_iff₀ ha0 (ha0.trans_le haa)]
    exact acceptedPayoff_mul_le hW hmono hθ hy hy' hyy'

-- Item 2 for the marriage payoff itself: the bound.
private theorem marriagePayoff_le (hW : IsReservationProfile p.women p.men W ωhat)
    (hmono : MonotoneOn ωhat p.women.types) {θ y : ℝ} (hθ : θ ∈ p.women.signals)
    (hy : y ∈ p.men.types) :
    marriagePayoff p.women p.men p.discount W θ y ≤
      ∫ x in p.women.types, x / (1 - p.discount) * p.women.posterior x θ := by
  rw [marriagePayoff_eq]
  split_ifs with h0
  · exact setIntegral_nonneg measurableSet_Icc fun x hx =>
      mul_nonneg (div_nonneg (p.women.type_pos.le.trans hx.1) (by linarith [p.discount_lt_one]))
        (Population.posterior_pos p.women hx hθ).le
  · have ha0 : 0 < acceptanceProbability p.women p.men W θ y :=
      lt_of_le_of_ne (acceptanceProbability_nonneg p.women p.men W hθ hy) (Ne.symm h0)
    rw [div_le_iff₀ ha0]
    exact acceptedPayoff_le hW hmono hθ hy

end Payoff

/-! ### The man's functional equation -/

-- The marginal density of the signal integrates to one over the signals.
theorem Population.integral_marginal (P : Population) : ∫ s in P.signals, P.marginal s = 1 := by
  have hcont : ContinuousOn (fun z : ℝ × ℝ => P.signalDensity z.1 z.2 * P.density z.2)
      (P.signals ×ˢ P.types) :=
    P.signal_continuous.mul (P.density_continuous.comp continuousOn_snd fun z hz => hz.2)
  have hint : Integrable (Function.uncurry fun s x => P.signalDensity s x * P.density x)
      ((volume.restrict P.signals).prod (volume.restrict P.types)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hcont.integrableOn_compact
      ((Population.signals_compact P).prod (Population.types_compact P))
  unfold Population.marginal
  rw [integral_integral_swap hint]
  calc ∫ x in P.types, ∫ s in P.signals, P.signalDensity s x * P.density x
      = ∫ x in P.types, P.density x := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
        rw [integral_mul_const]
        change (∫ s in Icc P.signalLower P.signalUpper, P.signalDensity s x) * P.density x = _
        rw [P.signal_integral x hx, one_mul]
    _ = 1 := P.density_integral

-- Item 3: every solution of the functional equation has a nondecreasing continuation value.
private theorem continuation_mono {p : Market} {W : StationaryProfile} {ωhat : ℝ → ℝ}
    (hW : IsReservationProfile p.women p.men W ωhat)
    (hmono : MonotoneOn ωhat p.women.types) (v : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ)
    (hint : ∀ y ∈ p.men.types,
      IntegrableOn (fun s => v s y * p.women.marginal s) p.women.signals)
    (hbell : ∀ s ∈ p.women.signals, ∀ y ∈ p.men.types,
      v s y = max
        (acceptanceProbability p.women p.men W s y * marriagePayoff p.women p.men p.discount W s y +
          (1 - acceptanceProbability p.women p.men W s y) * p.discount * Ψ y)
        (p.discount * Ψ y))
    (hcont : ∀ y ∈ p.men.types, Ψ y = ∫ s in p.women.signals, v s y * p.women.marginal s) :
    MonotoneOn Ψ p.men.types := by
  set β := p.discount
  set a := fun s y => acceptanceProbability p.women p.men W s y
  set γ := fun s y => marriagePayoff p.women p.men β W s y
  set m := p.women.marginal
  have hβ : β < 1 := p.discount_lt_one
  -- the gain from the option to marry, as a function of the signal
  set φ := fun y s => a s y * max (γ s y - β * Ψ y) 0 with hφ
  have hv : ∀ s ∈ p.women.signals, ∀ y ∈ p.men.types, v s y = β * Ψ y + φ y s := by
    intro s hs y hy
    rw [hbell s hs y hy]
    have ha : 0 ≤ a s y := acceptanceProbability_nonneg _ _ W hs hy
    simp only [hφ]
    rcases le_total (γ s y - β * Ψ y) 0 with h | h
    · rw [max_eq_right h, mul_zero, add_zero, max_eq_right]
      nlinarith
    · rw [max_eq_left h, max_eq_left]
      · ring
      · nlinarith
  have hm : IntegrableOn m p.women.signals := by
    by_contra hne
    have := Population.integral_marginal p.women
    rw [integral_undef hne] at this
    exact zero_ne_one this
  have hφint : ∀ y ∈ p.men.types, IntegrableOn (fun s => φ y s * m s) p.women.signals := by
    intro y hy
    refine ((hint y hy).sub (hm.const_mul (β * Ψ y))).congr_fun (fun s hs => ?_) measurableSet_Icc
    change v s y * m s - β * Ψ y * m s = φ y s * m s
    rw [hv s hs y hy]
    ring
  have hkey : ∀ y ∈ p.men.types, (1 - β) * Ψ y = ∫ s in p.women.signals, φ y s * m s := by
    intro y hy
    have e : ∫ s in p.women.signals, v s y * m s =
        ∫ s in p.women.signals, (β * Ψ y * m s + φ y s * m s) :=
      setIntegral_congr_fun measurableSet_Icc fun s hs => by
        rw [hv s hs y hy]
        ring
    have := hcont y hy
    rw [e, integral_add (hm.const_mul _) (hφint y hy), integral_const_mul,
      Population.integral_marginal] at this
    linarith
  intro y hy y' hy' hyy'
  by_contra hlt
  push Not at hlt
  have hle : ∫ s in p.women.signals, φ y s * m s ≤ ∫ s in p.women.signals, φ y' s * m s := by
    refine setIntegral_mono_on (hφint y hy) (hφint y' hy') measurableSet_Icc fun s hs => ?_
    have hms : 0 ≤ m s := (Population.marginal_pos p.women hs).le
    refine mul_le_mul_of_nonneg_right ?_ hms
    have ha := acceptanceProbability_nonneg p.women p.men W hs hy
    have haa : a s y ≤ a s y' := acceptanceProbability_mono hW hs hy hy' hyy'
    have hγ : γ s y ≤ γ s y' := marriagePayoff_mono hW hmono hs hy hy' hyy'
    simp only [hφ]
    refine mul_le_mul haa ?_ (le_max_right _ _) (ha.trans haa)
    refine max_le_max ?_ le_rfl
    nlinarith [p.discount_pos]
  have := hkey y hy
  have := hkey y' hy'
  nlinarith [p.discount_pos]



/-- **The acceptance curse.** In the marriage market with noisy signals, let the women follow a
reservation-signal profile `W` with thresholds $\hat\omega$, each threshold $\hat\omega(x)$ lying in
$[\underline\omega, \bar\omega]$: a woman of type $x$ accepts a man exactly when the signal $\omega$
she observes about him satisfies $\omega \ge \hat\omega(x)$, so that her acceptance set is
$\Lambda_x = [\hat\omega(x), \bar\omega]$. For a man of type $y$ who
observes the signal $\theta$ about the woman he meets, let $a(\theta, y)$ be the probability that
she accepts him and $\gamma(\theta, y)$ his expected payoff of marriage given that she accepts
(zero when $a(\theta, y) = 0$); let $k(x \mid \theta)$ be the posterior density of her type,
$m(\theta)$ the marginal density of the signal and $\beta$ the discount factor. Then, for every
signal $\theta \in [\underline\theta, \bar\theta]$, with types $y$ ranging over
$[\underline y, \bar y]$:

1. $a(\theta, y)$ is nondecreasing in $y$;
2. if $\hat\omega(x)$ is nondecreasing in $x$, then $\gamma(\theta, y)$ is nondecreasing in $y$,
   and
   $$\gamma(\theta, y) \le E\Bigl[\frac{x}{1 - \beta} \Bigm| \theta\Bigr] =
   \int_{\underline x}^{\bar x} \frac{x}{1 - \beta}\, k(x \mid \theta)\, dx;$$
3. if $\hat\omega(x)$ is nondecreasing in $x$, then for all functions $v$ and $\Psi$ that satisfy
   the man's functional equation
   $$v(\theta, y) = \max\{a(\theta, y)\, \gamma(\theta, y) + (1 - a(\theta, y))\, \beta\, \Psi(y),
   \ \beta\, \Psi(y)\}, \qquad \Psi(y) = \int_{\underline\theta}^{\bar\theta} v(\theta, y)\,
   m(\theta)\, d\theta$$
   for all signals $\theta$ and types $y$, with $\theta \mapsto v(\theta, y)\, m(\theta)$
   integrable for each $y$, $\Psi(y)$ is nondecreasing in $y$.

Item 2 is the acceptance curse: being accepted never raises a man's estimate of his partner's type.

Source's version: Chade states this as Proposition 4, with "increasing" for nondecreasing and
$\Psi(y)$ the value of the man's functional equation. His Appendix proves 1 by differentiating
$a$ in $y$, the monotonicity in 2 by Lemma 1 applied to the derivative of the acceptance
probability in $y$, the bound in 2 by a lemma of N. Persico, "Information acquisition in
auctions", *Econometrica* 68 (2000) 135–148, Lemma 1 (not read), and 3 by differentiating his
equation (4) for the optimal threshold in $y$. Derived here: item 3 for every solution of the
functional equation, not only for its value.

Source: H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory*
129(1) (2006), 81–113 (the published version, the version read): Section 3.3, Proposition 4, and
its proof in the Appendix, which uses Lemma 1. -/
theorem acceptance_curse (p : Market) (W : StationaryProfile) (ωhat : ℝ → ℝ)
    (hW : IsReservationProfile p.women p.men W ωhat) :
    (∀ θ ∈ p.women.signals,
      MonotoneOn (fun y => acceptanceProbability p.women p.men W θ y) p.men.types) ∧
    (MonotoneOn ωhat p.women.types → ∀ θ ∈ p.women.signals,
      MonotoneOn (fun y => marriagePayoff p.women p.men p.discount W θ y) p.men.types ∧
        ∀ y ∈ p.men.types, marriagePayoff p.women p.men p.discount W θ y ≤
          ∫ x in p.women.types, x / (1 - p.discount) * p.women.posterior x θ) ∧
    (MonotoneOn ωhat p.women.types → ∀ (v : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ),
      (∀ y ∈ p.men.types,
        IntegrableOn (fun θ => v θ y * p.women.marginal θ) p.women.signals) →
      (∀ θ ∈ p.women.signals, ∀ y ∈ p.men.types,
        v θ y = max
          (acceptanceProbability p.women p.men W θ y *
              marriagePayoff p.women p.men p.discount W θ y +
            (1 - acceptanceProbability p.women p.men W θ y) * p.discount * Ψ y)
          (p.discount * Ψ y)) →
      (∀ y ∈ p.men.types, Ψ y = ∫ θ in p.women.signals, v θ y * p.women.marginal θ) →
      MonotoneOn Ψ p.men.types) :=
  ⟨fun _ hθ => acceptanceProbability_mono hW hθ,
    fun hmono _ hθ =>
      ⟨marriagePayoff_mono hW hmono hθ, fun _ hy => marriagePayoff_le hW hmono hθ hy⟩,
    fun hmono v Ψ hint hbell hcont => continuation_mono hW hmono v Ψ hint hbell hcont⟩

end

end Domains.Economics.MarriageMarketWithNoisySignals
