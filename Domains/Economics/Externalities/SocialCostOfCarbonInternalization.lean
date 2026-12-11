/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Externalities.SocialCostOfCarbon
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Internalizing the global social cost of carbon

In Kotchen's model of global and domestic social costs of carbon, countries `i` emit `x i` with
benefit `B i (x i)` and bear the damage `α i * X` of global emissions `X`. In the Nash equilibrium
each country internalizes its domestic social cost of carbon `α i`; efficient emissions
internalize the global one, `A = ∑ᵢ α i`.

Moving from the Nash to the efficient emissions changes country `i`'s net benefit by the avoided
damages of the other countries' reductions, which are positive, and the net private cost of its own
reduction, which is negative. With identical countries every country gains; with heterogeneous ones
a country can lose. In general the gains add up to a positive total, and balanced transfers can make
every country gain. A country that
conjectures that the others' emissions respond to its own with slope `γ i` internalizes
`α i * (1 + γ i)`, the global social cost of carbon exactly when `γ i = (A - α i) / α i`; when every
country holds that conjecture, emissions are efficient.

## Main results

* `netBenefit_efficient_sub_nash`: the change in each country's net benefit from the Nash to the
  efficient emissions, its value for identical countries, balanced transfers, and two heterogeneous
  countries one of which loses.
* `conjecturalVariations_globalSocialCostOfCarbon`: conjectural variations that make
  internalizing the global social cost of carbon rational.

## Implementation notes

As in `efficient_and_nash_emissions`, countries choose emissions in nonempty open intervals, and the
benefits are differentiable there with a strictly decreasing derivative.

## References

* M. J. Kotchen, *Which social cost of carbon? A theoretical perspective*, Journal of the
  Association of Environmental and Resource Economists 5(3) (2018), 673–694 (the version read: the
  published article, on the author's page): Sections 3 and 4.1.
-/

@[expose] public section

open Set MathlibExt.GameTheory MeasureTheory

namespace MathlibExt.Economics.SocialCostOfCarbon

variable {ι : Type*} [Fintype ι]

/-- Two countries with benefits `6 log x` and `12 log x` and marginal damages `1` and `2`: the Nash
equilibrium `(6, 6)`, the efficient emissions `(2, 4)`, and the changes of the net benefits. -/
private theorem netBenefit_example :
    (∃ σ₀ : ∀ _ : Fin 2, Ioi (0 : ℝ), (∀ j, (σ₀ j : ℝ) = 6) ∧
      (emissionsGame (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2]
        (fun _ => Ioi 0) fun _ => nonempty_Ioi).IsNash σ₀) ∧
    IsMaxOn (surplus (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2])
      (univ.pi fun _ => Ioi 0) ![2, 4] ∧
    netBenefit (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2] 0 ![2, 4] -
        netBenefit (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2] 0 ![6, 6] =
      6 * (1 - Real.log 3) ∧ 6 * (1 - Real.log 3) < 0 ∧
    netBenefit (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2] 1 ![2, 4] -
        netBenefit (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2] 1 ![6, 6] =
      12 * (1 - Real.log (3 / 2)) ∧ 0 < 12 * (1 - Real.log (3 / 2)) := by
  set B : Fin 2 → ℝ → ℝ := fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y with hBdef
  have hderiv : ∀ i {y : ℝ}, 0 < y → deriv (B i) y = (![6, 12] : Fin 2 → ℝ) i / y :=
    fun i y hy => by
      rw [((Real.hasDerivAt_log hy.ne').const_mul _).deriv, div_eq_mul_inv]
  have hcpos : ∀ i, (0 : ℝ) < (![6, 12] : Fin 2 → ℝ) i := fun i => by
    fin_cases i <;> norm_num
  have hdiff : ∀ i, DifferentiableOn ℝ (B i) (Ioi 0) := fun i y hy =>
    ((Real.hasDerivAt_log (ne_of_gt hy)).const_mul _).differentiableAt.differentiableWithinAt
  have hanti : ∀ i, StrictAntiOn (deriv (B i)) (Ioi 0) := fun i y hy z hz hyz => by
    rw [hderiv i hy, hderiv i hz]
    exact div_lt_div_of_pos_left (hcpos i) hy hyz
  have hmain := efficient_and_nash_emissions (B := B) (α := ![1, 2]) (U := fun _ => Ioi 0)
    (fun _ => isOpen_Ioi) (fun _ => convex_Ioi 0) (fun _ => nonempty_Ioi) hdiff hanti
  have hA : globalSocialCostOfCarbon (![1, 2] : Fin 2 → ℝ) = 3 := by
    norm_num [globalSocialCostOfCarbon, Fin.sum_univ_two]
  have hx : (![2, 4] : Fin 2 → ℝ) ∈ univ.pi fun _ => Ioi (0 : ℝ) := fun i _ => by
    fin_cases i <;> norm_num
  have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog32' : Real.log (3 / 2) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  refine ⟨⟨fun _ => ⟨6, by norm_num⟩, fun _ => rfl, (hmain.2.2.1.1 _).2 fun i => ?_⟩,
    (hmain.1 _ hx).2 fun i => ?_, ?_, by linarith, ?_, by linarith⟩
  · rw [hderiv i (by norm_num)]
    fin_cases i <;> norm_num
  · rw [hderiv i (hx i (mem_univ i)), hA]
    fin_cases i <;> norm_num
  · simp only [netBenefit, B, Fin.sum_univ_two]
    norm_num
    linear_combination (-6) * hlog6
  · simp only [netBenefit, B, Fin.sum_univ_two]
    norm_num
    linear_combination 12 * hlog4 - 12 * hlog6 + 12 * hlog32

/-- **Moving from Nash to efficient emissions can make a country worse off without transfers.**
Let at least two countries $i$ choose emissions in nonempty open intervals $U_i$, let each benefit
$B_i$ be differentiable on $U_i$ with a strictly decreasing derivative $B_i'$ there, and let the
marginal damages be $\alpha_i > 0$. Let $x^*$ be efficient emissions, which maximize the aggregate
surplus, and $\hat x$ a Nash equilibrium of the emissions game. Write
$v_i^* = B_i(x_i^*) - \alpha_i X^*$ and $\hat v_i = B_i(\hat x_i) - \alpha_i \hat X$ for country
$i$'s net benefits there, where $X$ is the global emissions and $X_{-i}$ the emissions of the
countries other than $i$. Then:
1. for every $i$,
   $$v_i^* - \hat v_i = \alpha_i\bigl(\hat X_{-i} - X_{-i}^*\bigr)
   + \Bigl(\alpha_i(\hat x_i - x_i^*) - \int_{x_i^*}^{\hat x_i} B_i'(z)\, dz\Bigr),$$
   where the first term is positive and the second is negative;
2. if all countries have the same benefit $B$, the same marginal damage $\alpha$ and the same
   interval $U$ of emissions, then all of them emit the same amount $x^*$ at the efficient emissions
   and the same amount $\hat x$ in the Nash equilibrium, and, with $n$ the number of countries,
   $$v^* - \hat v = \alpha n(\hat x - x^*) - \int_{x^*}^{\hat x} B'(z)\, dz > 0;$$
3. $\sum_i (v_i^* - \hat v_i) > 0$, and there are transfers $\tau_i$ with $\sum_i \tau_i = 0$ and
   $v_i^* - \hat v_i + \tau_i > 0$ for every $i$;
4. the sign of $v_i^* - \hat v_i$ can go either way for heterogeneous countries: for two countries
   with benefits $B_1(x) = 6\log x$ and $B_2(x) = 12\log x$ on $x > 0$ and marginal damages
   $\alpha_1 = 1$ and $\alpha_2 = 2$, the emissions $(6, 6)$ are a Nash equilibrium, $(2, 4)$ are
   efficient emissions, and
   $$v_1^* - \hat v_1 = 6(1 - \log 3) < 0 < 12\bigl(1 - \log\tfrac32\bigr) = v_2^* - \hat v_2.$$

Source: equations (5)–(8), the remark after (8) that its sign may go either way, and the transfers
of M. J. Kotchen, "Which social cost of carbon? A theoretical perspective", *Journal of the
Association of Environmental and Resource Economists* 5(3):673–694, 2018 (the version read: the
published article, on the author's page): Section 3 (pp. 679–680), which are stated there for
benefits with $B_i' > 0$ and $B_i'' < 0$ and interior solutions, with transfers that leave every
country at least as well off as in the Nash equilibrium and one strictly better off, and with no
example for the sign; the example of item 4 is derived here. -/
theorem netBenefit_efficient_sub_nash [DecidableEq ι] [Nontrivial ι] {B : ι → ℝ → ℝ}
    {α : ι → ℝ} {U : ι → Set ℝ} (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, Convex ℝ (U i))
    (hUn : ∀ i, (U i).Nonempty) (hB : ∀ i, DifferentiableOn ℝ (B i) (U i))
    (hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i)) (hα : ∀ i, 0 < α i) {x : ι → ℝ}
    (hx : x ∈ univ.pi U) (hxmax : IsMaxOn (surplus B α) (univ.pi U) x) {σ : ∀ i, U i}
    (hσ : (emissionsGame B α U hUn).IsNash σ) :
    (∀ i, netBenefit B α i x - netBenefit B α i (fun j => σ j) =
        α i * (∑ j ∈ Finset.univ.erase i, (σ j : ℝ) - ∑ j ∈ Finset.univ.erase i, x j) +
          (α i * ((σ i : ℝ) - x i) - ∫ z in x i..(σ i : ℝ), deriv (B i) z) ∧
      0 < α i * (∑ j ∈ Finset.univ.erase i, (σ j : ℝ) - ∑ j ∈ Finset.univ.erase i, x j) ∧
      α i * ((σ i : ℝ) - x i) - ∫ z in x i..(σ i : ℝ), deriv (B i) z < 0) ∧
    (∀ (B₀ : ℝ → ℝ) (a : ℝ) (U₀ : Set ℝ), (∀ i, B i = B₀) → (∀ i, α i = a) →
      (∀ i, U i = U₀) →
      (∀ i j, x i = x j ∧ (σ i : ℝ) = σ j) ∧
      ∀ i, netBenefit B α i x - netBenefit B α i (fun j => σ j) =
          a * Fintype.card ι * ((σ i : ℝ) - x i) - ∫ z in x i..(σ i : ℝ), deriv B₀ z ∧
        0 < a * Fintype.card ι * ((σ i : ℝ) - x i) - ∫ z in x i..(σ i : ℝ), deriv B₀ z) ∧
    (0 < ∑ i, (netBenefit B α i x - netBenefit B α i (fun j => σ j)) ∧
      ∃ τ : ι → ℝ, ∑ i, τ i = 0 ∧
        ∀ i, 0 < netBenefit B α i x - netBenefit B α i (fun j => σ j) + τ i) ∧
    ((∃ σ₀ : ∀ _ : Fin 2, Ioi (0 : ℝ), (∀ j, (σ₀ j : ℝ) = 6) ∧
      (emissionsGame (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2]
        (fun _ => Ioi 0) fun _ => nonempty_Ioi).IsNash σ₀) ∧
    IsMaxOn (surplus (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2])
      (univ.pi fun _ => Ioi 0) ![2, 4] ∧
    netBenefit (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2] 0 ![2, 4] -
        netBenefit (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2] 0 ![6, 6] =
      6 * (1 - Real.log 3) ∧ 6 * (1 - Real.log 3) < 0 ∧
    netBenefit (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2] 1 ![2, 4] -
        netBenefit (fun j y => (![6, 12] : Fin 2 → ℝ) j * Real.log y) ![1, 2] 1 ![6, 6] =
      12 * (1 - Real.log (3 / 2)) ∧ 0 < 12 * (1 - Real.log (3 / 2))) := by
  have hmain := efficient_and_nash_emissions (α := α) hUo hUc hUn hB hB'
  have hxi : ∀ i, x i ∈ U i := fun i => hx i (mem_univ i)
  have hdx : ∀ i, deriv (B i) (x i) = globalSocialCostOfCarbon α := (hmain.1 x hx).1 hxmax
  have hdσ : ∀ i, deriv (B i) (σ i) = α i := (hmain.2.2.1.1 σ).1 hσ
  have hlt : ∀ i, x i < σ i := (hmain.2.2.2 inferInstance hα x hx σ hxmax hσ).1
  have hsub : ∀ i, uIcc (x i) (σ i) ⊆ U i := fun i =>
    (hUc i).ordConnected.uIcc_subset (hxi i) (σ i).2
  have hint : ∀ i, IntervalIntegrable (deriv (B i)) volume (x i) (σ i) := fun i =>
    ((hB' i).antitoneOn.mono (hsub i)).intervalIntegrable
  have hftc : ∀ i, ∫ z in x i..(σ i : ℝ), deriv (B i) z = B i (σ i) - B i (x i) := fun i =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z hz =>
      ((hB i z (hsub i hz)).differentiableAt ((hUo i).mem_nhds (hsub i hz))).hasDerivAt) (hint i)
  have hIoo : ∀ i, ∀ z ∈ Ioo (x i) (σ i : ℝ), z ∈ U i := fun i z hz =>
    hsub i (by rw [uIcc_of_le (hlt i).le]; exact Ioo_subset_Icc_self hz)
  have hsplit : ∀ (f : ι → ℝ) (i : ι), ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j :=
    fun f i => (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  -- item 1
  have h1 : ∀ i, netBenefit B α i x - netBenefit B α i (fun j => σ j) =
      α i * (∑ j ∈ Finset.univ.erase i, (σ j : ℝ) - ∑ j ∈ Finset.univ.erase i, x j) +
        (α i * ((σ i : ℝ) - x i) - ∫ z in x i..(σ i : ℝ), deriv (B i) z) := by
    intro i
    simp only [netBenefit]
    rw [hsplit x i, hsplit (fun j => (σ j : ℝ)) i, hftc i]
    ring
  have h1pos : ∀ i,
      0 < α i * (∑ j ∈ Finset.univ.erase i, (σ j : ℝ) - ∑ j ∈ Finset.univ.erase i, x j) := by
    intro i
    refine mul_pos (hα i) ?_
    rw [← Finset.sum_sub_distrib]
    obtain ⟨j, hj⟩ := exists_ne i
    exact Finset.sum_pos (fun k _ => sub_pos.2 (hlt k))
      ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩⟩
  have h1neg : ∀ i, α i * ((σ i : ℝ) - x i) - ∫ z in x i..(σ i : ℝ), deriv (B i) z < 0 := by
    intro i
    have hpos : 0 < ∫ z in x i..(σ i : ℝ), (deriv (B i) z - α i) := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hint i).sub intervalIntegrable_const) (fun z hz => ?_) (hlt i)
      have := (hB' i) (hIoo i z hz) (σ i).2 hz.2
      rw [hdσ i] at this
      linarith
    rw [intervalIntegral.integral_sub (hint i) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hpos
    linarith
  -- the net benefits add up to the aggregate surplus
  have hsum : ∀ y : ι → ℝ, ∑ i, netBenefit B α i y = surplus B α y := fun y => by
    simp only [netBenefit, surplus, globalSocialCostOfCarbon, Finset.sum_sub_distrib,
      Finset.sum_mul]
  have hσmem : (fun j => (σ j : ℝ)) ∈ univ.pi U := fun j _ => (σ j).2
  have hG : 0 < ∑ i, (netBenefit B α i x - netBenefit B α i (fun j => σ j)) := by
    rw [Finset.sum_sub_distrib, hsum, hsum, sub_pos]
    refine lt_of_le_of_ne (isMaxOn_iff.1 hxmax _ hσmem) fun heq => ?_
    have hσmax : IsMaxOn (surplus B α) (univ.pi U) (fun j => (σ j : ℝ)) :=
      isMaxOn_iff.2 fun y hy => (isMaxOn_iff.1 hxmax y hy).trans heq.symm.le
    have hd := (hmain.1 _ hσmem).1 hσmax
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    obtain ⟨j, hj⟩ := exists_ne i
    have hAi : α i < globalSocialCostOfCarbon α := by
      rw [globalSocialCostOfCarbon, hsplit α i]
      have := Finset.single_le_sum (f := α) (fun k _ => (hα k).le)
        (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
      linarith [hα j]
    have hdi : deriv (B i) (σ i) = globalSocialCostOfCarbon α := hd i
    rw [hdσ i] at hdi
    linarith
  refine ⟨fun i => ⟨h1 i, h1pos i, h1neg i⟩, fun B₀ a U₀ hBi hαi hUi => ?_, ⟨hG, ?_⟩,
    netBenefit_example⟩
  · -- item 2, identical countries
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have hanti : StrictAntiOn (deriv B₀) U₀ := by
      have := hB' i₀
      rwa [hBi i₀, hUi i₀] at this
    have hxU : ∀ i, x i ∈ U₀ := fun i => hUi i ▸ hxi i
    have hσU : ∀ i, (σ i : ℝ) ∈ U₀ := fun i => hUi i ▸ (σ i).2
    have hdx₀ : ∀ i, deriv B₀ (x i) = globalSocialCostOfCarbon α := fun i => by
      rw [← hBi i]
      exact hdx i
    have hdσ₀ : ∀ i, deriv B₀ (σ i) = a := fun i => by
      rw [← hBi i, ← hαi i]
      exact hdσ i
    have hsym : ∀ i j, x i = x j ∧ (σ i : ℝ) = σ j := fun i j =>
      ⟨hanti.injOn (hxU i) (hxU j) ((hdx₀ i).trans (hdx₀ j).symm),
        hanti.injOn (hσU i) (hσU j) ((hdσ₀ i).trans (hdσ₀ j).symm)⟩
    have hA : globalSocialCostOfCarbon α = Fintype.card ι * a := by
      simp only [globalSocialCostOfCarbon, hαi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine ⟨hsym, fun i => ?_⟩
    have hsumx : ∑ j, x j = Fintype.card ι * x i := by
      rw [Finset.sum_congr rfl (fun j _ => (hsym j i).1), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hsumσ : ∑ j, (σ j : ℝ) = Fintype.card ι * σ i := by
      rw [Finset.sum_congr rfl (fun j _ => (hsym j i).2), Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hftc₀ : ∫ z in x i..(σ i : ℝ), deriv B₀ z = B₀ (σ i) - B₀ (x i) := by
      have h := hftc i
      rwa [hBi i] at h
    have hint₀ : IntervalIntegrable (deriv B₀) volume (x i) (σ i) := by
      have h := hint i
      rwa [hBi i] at h
    refine ⟨?_, ?_⟩
    · simp only [netBenefit]
      rw [hsumx, hsumσ, hαi i, hBi i, hftc₀]
      ring
    · have hpos : 0 < ∫ z in x i..(σ i : ℝ), (Fintype.card ι * a - deriv B₀ z) := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          (intervalIntegrable_const.sub hint₀) (fun z hz => ?_) (hlt i)
        have hzU : z ∈ U₀ := hUi i ▸ hIoo i z hz
        have := hanti (hxU i) hzU hz.1
        rw [hdx₀ i, hA] at this
        linarith
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint₀,
        intervalIntegral.integral_const, smul_eq_mul] at hpos
      linarith
  · -- item 3, transfers
    set G := ∑ i, (netBenefit B α i x - netBenefit B α i (fun j => σ j)) with hGdef
    have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    refine ⟨fun i => G / Fintype.card ι - (netBenefit B α i x - netBenefit B α i (fun j => σ j)),
      ?_, fun i => ?_⟩
    · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hGdef]
      field_simp
      ring
    · have : 0 < G / Fintype.card ι := div_pos hG hcard
      linarith

/-- **Conjectural variations that make internalizing the global social cost of carbon rational.**
Let finitely many countries $i$ choose emissions in nonempty open intervals $U_i$, let each benefit
$B_i$ be differentiable on $U_i$ with a strictly decreasing derivative $B_i'$ there, let the
marginal damages be $\alpha_i > 0$, with global social cost of carbon $A = \sum_i \alpha_i$, and
write $A_{-i} = A - \alpha_i$. Suppose each country $i$ conjectures that the other countries'
emissions respond to its own emissions $x_i$ as $\tilde X_{-i} = \gamma_i x_i + \kappa_i$, for real
numbers $\gamma_i$ and $\kappa_i$, and chooses $x_i$ to maximize
$B_i(x_i) - \alpha_i x_i - \alpha_i(\gamma_i x_i + \kappa_i)$ over $U_i$. Then:
1. country $i$ chooses $x_i \in U_i$ if and only if $B_i'(x_i) = \alpha_i(1 + \gamma_i)$;
2. country $i$ internalizes exactly the global social cost of carbon, $\alpha_i(1 + \gamma_i) = A$,
   if and only if $\gamma_i = A_{-i}/\alpha_i$; and emissions $x_i$ it chooses are its emissions
   $x_i^*$ at efficient emissions $x^*$, which maximize the aggregate surplus, if and only if
   $\gamma_i = A_{-i}/\alpha_i$;
3. if $\gamma_i = A_{-i}/\alpha_i$ for every $i$, emissions chosen by every country are efficient.

Source: equation (9), the knife-edge result after it and footnote 11 of M. J. Kotchen, "Which
social cost of carbon? A theoretical perspective", *Journal of the Association of Environmental and
Resource Economists* 5(3):673–694, 2018 (the version read: the published article, on the author's
page): Section 4.1 (p. 683), which are stated there for $n \ge 2$ countries, conjectures with
$\gamma_i > 0$ and benefits with $B_i' > 0$ and $B_i'' < 0$, with (9) as the condition that the
solution of the country's problem satisfies; the equivalences, for every real $\gamma_i$, are
derived here. -/
theorem conjecturalVariations_globalSocialCostOfCarbon {B : ι → ℝ → ℝ}
    {α : ι → ℝ} {U : ι → Set ℝ} (hUo : ∀ i, IsOpen (U i)) (hUc : ∀ i, Convex ℝ (U i))
    (hUn : ∀ i, (U i).Nonempty) (hB : ∀ i, DifferentiableOn ℝ (B i) (U i))
    (hB' : ∀ i, StrictAntiOn (deriv (B i)) (U i)) (hα : ∀ i, 0 < α i) (γ κ : ι → ℝ) :
    (∀ i, ∀ t ∈ U i, IsMaxOn (fun y => B i y - α i * y - α i * (γ i * y + κ i)) (U i) t ↔
      deriv (B i) t = α i * (1 + γ i)) ∧
    (∀ i, (α i * (1 + γ i) = globalSocialCostOfCarbon α ↔
        γ i = (globalSocialCostOfCarbon α - α i) / α i) ∧
      ∀ t ∈ U i, IsMaxOn (fun y => B i y - α i * y - α i * (γ i * y + κ i)) (U i) t →
        ∀ x ∈ univ.pi U, IsMaxOn (surplus B α) (univ.pi U) x →
          (t = x i ↔ γ i = (globalSocialCostOfCarbon α - α i) / α i)) ∧
    ((∀ i, γ i = (globalSocialCostOfCarbon α - α i) / α i) → ∀ t ∈ univ.pi U,
      (∀ i, IsMaxOn (fun y => B i y - α i * y - α i * (γ i * y + κ i)) (U i) (t i)) →
      IsMaxOn (surplus B α) (univ.pi U) t) := by
  classical
  have hmain := efficient_and_nash_emissions (α := α) hUo hUc hUn hB hB'
  -- item 1
  have h1 : ∀ i, ∀ t ∈ U i,
      IsMaxOn (fun y => B i y - α i * y - α i * (γ i * y + κ i)) (U i) t ↔
        deriv (B i) t = α i * (1 + γ i) := by
    intro i t ht
    rw [← forall_sub_mul_le_iff (hUo i) (hUc i) (hB i) (hB' i) ht, isMaxOn_iff]
    constructor
    · intro h y hy
      have := h y hy
      linarith
    · intro h y hy
      have := h y hy
      linarith
  -- internalizing the global social cost of carbon
  have hγ : ∀ i, α i * (1 + γ i) = globalSocialCostOfCarbon α ↔
      γ i = (globalSocialCostOfCarbon α - α i) / α i := by
    intro i
    have hai := (hα i).ne'
    constructor
    · intro h
      field_simp
      linarith
    · intro h
      rw [h]
      field_simp
      ring
  refine ⟨h1, fun i => ⟨hγ i, fun t ht hmax x hx hxmax => ?_⟩, fun hall t ht hmax => ?_⟩
  · have hdt := (h1 i t ht).1 hmax
    have hdx := (hmain.1 x hx).1 hxmax i
    have hxi : x i ∈ U i := hx i (mem_univ i)
    constructor
    · rintro rfl
      exact (hγ i).1 (hdt.symm.trans hdx)
    · intro h
      exact (hB' i).injOn ht hxi (hdt.trans (((hγ i).2 h).trans hdx.symm))
  · exact ((hmain.1 t ht).2 fun i =>
      ((h1 i (t i) (ht i (mem_univ i))).1 (hmax i)).trans ((hγ i).2 (hall i)))

end MathlibExt.Economics.SocialCostOfCarbon
