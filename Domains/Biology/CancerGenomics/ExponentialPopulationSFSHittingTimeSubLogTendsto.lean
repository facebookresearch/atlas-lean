/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ExponentialPopulationSFS
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The hitting time of a large size is the deterministic approximation up to `o(1)`

This module proves `hittingTime_sub_log_tendsto`: for the continuous-time Galton–Watson process of
`Domains.Biology.CancerGenomics.ExponentialPopulationSFS` with `Exp(a)` lifetimes, offspring mean
`m > 1` and finite third moment, almost surely on survival `τ_N - λ⁻¹ ln(N / Y) → 0`, where
`λ = a (m - 1)` and `Y = lim_t e^{-λ t} Z(t)`.

## Proof outline

* Births are locally finite, since the expected sum of discounted birth weights is finite.
* The generation sums `W_n = ∑_{|c| = n} e^{-λ σ_c}` over the born individuals have increments that
  are orthogonal sums of independent centred terms, with `E (W_{n+1} - W_n)² ≤ C ρ^n` for some
  `ρ < 1`. Hence `W_n → W_∞` almost surely and in `L¹`, so `W_∞` is not almost surely `0`.
* For the numbers `A(t)` of births and `D(t)` of deaths by time `t`, a decomposition along
  generations writes `e^{-λ t} A(t) - α W_∞ + β e^{-λ t}` (and the same for `D`) as an orthogonal
  sum with second moment `O(e^{-λ t / 2})`. Borel–Cantelli along the lattices `i / j`, the
  monotonicity of `A` and `D`, and `Z = A - D` give `e^{-λ t} Z(t) → W_∞` almost surely.
* The events `{W_∞ = 0}` and `{generation n is empty}` satisfy the fixed-point recursion of the
  offspring generating function through the subtrees of the ancestor's children. The fixed point
  below `1` is unique, so `W_∞ > 0` almost surely on survival.
* A positive limit of `e^{-λ t} Z(t)` along a locally bounded path gives the hitting-time
  asymptotics.

## References

E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Eq. (4) and Proposition 1, Eq. (8).
-/

@[expose] public section

open Real Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval
open Domains.Biology.CancerGenomics.ExponentialPopulationSFS

namespace WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted

/-! ### Discounted birth weights and the local finiteness of births -/

private def edgeWeight (w : IndividualNoise → ℝ≥0∞) (k : ℕ) (x : IndividualNoise) : ℝ≥0∞ :=
  if k < x.2.1 then w x else 0

private lemma measurable_edgeWeight {w : IndividualNoise → ℝ≥0∞} (hw : Measurable w) (k : ℕ) :
    Measurable (edgeWeight w k) :=
  Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) hw measurable_const

private noncomputable def birthWeight (w : IndividualNoise → ℝ≥0∞) (ω : Noise) :
    Individual → ℝ≥0∞
  | [] => 1
  | k :: c => edgeWeight w k (ω c) * birthWeight w ω c

private lemma measurable_birthWeight {w : IndividualNoise → ℝ≥0∞} (hw : Measurable w) :
    ∀ c : Individual, Measurable (fun ω : Noise ↦ birthWeight w ω c)
  | [] => measurable_const
  | k :: c => ((measurable_edgeWeight hw k).comp (measurable_pi_apply c)).mul
      (measurable_birthWeight hw c)

private lemma birthWeight_eq_prod (w : IndividualNoise → ℝ≥0∞) (ω : Noise) (c : Individual) :
    birthWeight w ω c = ∏ j : Fin c.length, edgeWeight w c[j] (ω (c.drop (j + 1))) := by
  induction c with
  | nil => simp [birthWeight]
  | cons k c ih =>
    rw [birthWeight, ih]
    change _ = ∏ j : Fin (c.length + 1), edgeWeight w (k :: c)[j] (ω ((k :: c).drop (j + 1)))
    rw [Fin.prod_univ_succ]
    simp [Fin.val_succ, List.getElem_cons_succ, List.drop_succ_cons, Nat.add_assoc]

private lemma lintegral_birthWeight_eq_prod {w : IndividualNoise → ℝ≥0∞}
    (hw : Measurable w) (u : PMF ℕ) (c : Individual) :
    (∫⁻ ω, birthWeight w ω c ∂noiseLaw u) =
      ∏ j : Fin c.length, ∫⁻ x, edgeWeight w c[j] x ∂individualLaw u := by
  let parent (j : Fin c.length) := c.drop (j + 1)
  have hinj : Function.Injective parent := by
    intro i j h
    have hlength := congrArg List.length h
    simp only [parent, List.length_drop] at hlength
    exact Fin.ext (by omega)
  have hind :
      iIndepFun (fun (j : Fin c.length) (ω : Noise) ↦ ω (parent j)) (noiseLaw u) :=
    (iIndepFun_infinitePi (P := fun _ : Individual ↦ individualLaw u)
      (X := fun _ ↦ id) (fun _ ↦ measurable_id)).precomp hinj
  have hm (j : Fin c.length) : Measurable (edgeWeight w c[j]) :=
    measurable_edgeWeight hw _
  simp only [birthWeight_eq_prod]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
    (fun (j : Fin c.length) (ω : Noise) ↦ edgeWeight w c[j] (ω (parent j)))
    (hind.comp _ hm) (fun j ↦ (hm j).comp (measurable_pi_apply (parent j)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact (measurePreserving_eval_infinitePi (fun _ : Individual ↦ individualLaw u)
    (parent j)).lintegral_comp (hm j)

private def consEquiv (n : ℕ) :
    (ℕ × {c : Individual // c.length = n}) ≃ {c : Individual // c.length = n + 1} where
  toFun p := ⟨p.1 :: p.2, by simp [p.2.property]⟩
  invFun c := by
    obtain ⟨c, h⟩ := c
    cases c with
    | nil => simp at h
    | cons k c => exact (k, ⟨c, Nat.succ.inj h⟩)
  left_inv := by rintro ⟨k, c, hc⟩; rfl
  right_inv := by
    rintro ⟨c, h⟩
    cases c with
    | nil => simp at h
    | cons k c => rfl

private lemma tsum_gen_lintegral_birthWeight {w : IndividualNoise → ℝ≥0∞}
    (hw : Measurable w) (u : PMF ℕ) (n : ℕ) :
    (∑' c : {c : Individual // c.length = n}, ∫⁻ ω, birthWeight w ω c ∂noiseLaw u) =
      (∫⁻ x : IndividualNoise, (x.2.1 : ℝ≥0∞) * w x ∂individualLaw u) ^ n := by
  let mass (c : Individual) := ∫⁻ ω, birthWeight w ω c ∂noiseLaw u
  let edge (k : ℕ) := ∫⁻ x, edgeWeight w k x ∂individualLaw u
  have hcons (k : ℕ) (c : Individual) : mass (k :: c) = edge k * mass c := by
    dsimp [mass, edge]
    simp only [lintegral_birthWeight_eq_prod hw, List.length_cons, Fin.prod_univ_succ]
    simp [List.getElem_cons_succ]
  have hsum : ∑' k, edge k =
      ∫⁻ x : IndividualNoise, (x.2.1 : ℝ≥0∞) * w x ∂individualLaw u := by
    rw [← lintegral_tsum (fun k ↦ (measurable_edgeWeight hw k).aemeasurable)]
    congr with x
    rw [tsum_eq_sum (s := Finset.range x.2.1)]
    · calc
        (∑ k ∈ Finset.range x.2.1, edgeWeight w k x) =
            ∑ _k ∈ Finset.range x.2.1, w x :=
          Finset.sum_congr rfl fun k hk ↦ ite_eq_left (Finset.mem_range.1 hk)
        _ = (x.2.1 : ℝ≥0∞) * w x := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro k hk
      exact ite_eq_right (fun h ↦ hk (Finset.mem_range.2 h))
  rw [← hsum]
  change (∑' c : {c : Individual // c.length = n}, mass c) = _
  induction n with
  | zero =>
    let root : {c : Individual // c.length = 0} := ⟨[], rfl⟩
    rw [tsum_eq_single root (fun c h ↦
      (h (Subtype.ext (List.length_eq_zero_iff.1 c.property))).elim), pow_zero]
    simp [root, mass, birthWeight]
  | succ n ih =>
    rw [← (consEquiv n).tsum_eq (fun c ↦ mass c), tsum_prod']
    change (∑' k : ℕ, ∑' c : {c : Individual // c.length = n}, mass (k :: c)) = _
    simp only [hcons, ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right, pow_succ']

private lemma tsum_lintegral_birthWeight {w : IndividualNoise → ℝ≥0∞}
    (hw : Measurable w) (u : PMF ℕ) :
    (∑' c : Individual, ∫⁻ ω, birthWeight w ω c ∂noiseLaw u) =
      ∑' n : ℕ, (∫⁻ x : IndividualNoise, (x.2.1 : ℝ≥0∞) * w x ∂individualLaw u) ^ n := by
  rw [← (Equiv.sigmaFiberEquiv (List.length : Individual → ℕ)).tsum_eq, tsum_sigma']
  congr with n
  exact tsum_gen_lintegral_birthWeight hw u n

private noncomputable def discount (q : ℕ) (x : IndividualNoise) : ℝ≥0∞ :=
  ENNReal.ofReal (exp ((q : ℝ) * log (x.1 : ℝ)))

private lemma measurable_discount (q : ℕ) : Measurable (discount q) := by
  unfold discount
  fun_prop

private lemma exists_discount_mean_lt_one {u : PMF ℕ}
    (hm : Summable fun k : ℕ ↦ (k : ℝ) * (u k).toReal) :
    ∃ q : ℕ, (∫⁻ x : IndividualNoise, (x.2.1 : ℝ≥0∞) * discount q x ∂individualLaw u) < 1 := by
  have hmp : MeasurePreserving (fun x : IndividualNoise ↦ x.2.1)
      (individualLaw u) u.toMeasure := measurePreserving_fst.comp measurePreserving_snd
  have hfin : (∫⁻ x : IndividualNoise, (x.2.1 : ℝ≥0∞) ∂individualLaw u) ≠ ∞ := by
    rw [hmp.lintegral_comp (f := fun k : ℕ ↦ (k : ℝ≥0∞)) (by fun_prop), lintegral_countable']
    simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    have heq (k : ℕ) : ENNReal.ofReal ((k : ℝ) * (u k).toReal) = (k : ℝ≥0∞) * u k := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast,
        ENNReal.ofReal_toReal (u.apply_ne_top k)]
    simpa only [heq] using hm.tsum_ofReal_ne_top
  have hfst : MeasurePreserving (Prod.fst : IndividualNoise → I) (individualLaw u) volume :=
    measurePreserving_fst
  have hne : ∀ᵐ x : IndividualNoise ∂individualLaw u, x.1 ≠ 0 ∧ x.1 ≠ 1 := by
    apply hfst.quasiMeasurePreserving.ae (p := fun x : I ↦ x ≠ 0 ∧ x ≠ 1)
    have h0 : ∀ᵐ x : I, x ≠ 0 := by simp [ae_iff]
    have h1 : ∀ᵐ x : I, x ≠ 1 := by simp [ae_iff]
    exact h0.and h1
  have hdom (q : ℕ) :
      (fun x : IndividualNoise ↦ (x.2.1 : ℝ≥0∞) * discount q x) ≤ᵐ[individualLaw u]
        (fun x ↦ (x.2.1 : ℝ≥0∞)) := by
    refine Eventually.of_forall fun x ↦ mul_le_of_le_one_right' ?_
    rw [discount, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal <| exp_le_one_iff.2 <|
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (log_nonpos x.1.2.1 x.1.2.2)
  have hpoint : ∀ᵐ x : IndividualNoise ∂individualLaw u,
      Tendsto (fun q : ℕ ↦ (x.2.1 : ℝ≥0∞) * discount q x) atTop (𝓝 0) := by
    filter_upwards [hne] with x hx
    have hlog : 0 < -log (x.1 : ℝ) := by
      apply neg_pos.mpr
      exact log_neg (lt_of_le_of_ne x.1.2.1 (fun h ↦ hx.1 (Subtype.ext h.symm)))
        (lt_of_le_of_ne x.1.2.2 (fun h ↦ hx.2 (Subtype.ext h)))
    have harg := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hlog
    have hexp := tendsto_exp_neg_atTop_nhds_zero.comp harg
    change Tendsto (fun q : ℕ ↦ exp (-((q : ℝ) * -log (x.1 : ℝ)))) atTop (𝓝 0) at hexp
    simp only [mul_neg, neg_neg] at hexp
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp
    simpa [discount, Function.comp_def] using
      ENNReal.Tendsto.const_mul h (a := (x.2.1 : ℝ≥0∞)) (Or.inr (by simp))
  have hzero :
      Tendsto
        (fun q : ℕ ↦ ∫⁻ x : IndividualNoise, (x.2.1 : ℝ≥0∞) * discount q x ∂individualLaw u)
        atTop (𝓝 0) := by
    have hmeas : Measurable (fun x : IndividualNoise ↦ (x.2.1 : ℝ≥0∞)) := by fun_prop
    simpa only [lintegral_zero, Pi.mul_apply] using
      tendsto_lintegral_of_dominated_convergence (f := fun _ ↦ 0) _
        (fun q ↦ hmeas.mul (measurable_discount q)) hdom hfin hpoint
  exact (hzero.eventually_lt_const zero_lt_one).exists

private lemma birthWeight_discount (q : ℕ) {a : ℝ} (ha : 0 < a) (ω : Noise) (c : Individual)
    (hc : IsBorn ω c) :
    birthWeight (discount q) ω c = ENNReal.ofReal (exp (-(a * (q : ℝ) * birthTime a ω c))) := by
  induction c with
  | nil => simp [birthWeight, birthTime]
  | cons k c ih =>
    have hc' : IsBorn ω c ∧ k < (ω c).2.1 := hc
    rw [birthWeight, ih hc'.1, edgeWeight, ite_eq_left hc'.2, discount,
      ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, birthTime]
    congr 2
    unfold lifetime
    field_simp
    ring

private theorem ae_finite_births_le {a : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : Summable fun k : ℕ ↦ (k : ℝ) * (u k).toReal) :
    ∀ᵐ ω ∂noiseLaw u, ∀ T : ℝ, {c | IsBorn ω c ∧ birthTime a ω c ≤ T}.Finite := by
  obtain ⟨q, hq⟩ := exists_discount_mean_lt_one hm
  have hmeas := measurable_birthWeight (measurable_discount q)
  have hfin : (∫⁻ ω, ∑' c, birthWeight (discount q) ω c ∂noiseLaw u) ≠ ∞ := by
    rw [lintegral_tsum (fun c ↦ (hmeas c).aemeasurable),
      tsum_lintegral_birthWeight (measurable_discount q)]
    exact (tsum_geometric_lt_top.2 hq).ne
  filter_upwards [ae_lt_top (Measurable.tsum hmeas) hfin] with ω hω
  intro T
  let C := ENNReal.ofReal (exp (-(a * (q : ℝ) * T)))
  have hC : C ≠ 0 := (ENNReal.ofReal_pos.2 (exp_pos _)).ne'
  refine (ENNReal.finite_const_le_of_tsum_ne_top hω.ne hC).subset ?_
  intro c hc
  change IsBorn ω c ∧ birthTime a ω c ≤ T at hc
  change C ≤ birthWeight (discount q) ω c
  rw [birthWeight_discount q ha ω c hc.1]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2
    (neg_le_neg (mul_le_mul_of_nonneg_left hc.2 (by positivity))))

/-! ### The first crossing of a path with a positive exponential limit -/

private theorem firstCrossing_sub_log_tendsto {z : ℝ → ℕ} {r Y : ℝ}
    (hr : 0 < r) (hY : 0 < Y)
    (hbound : ∀ T : ℝ, ∃ M : ℕ, ∀ t, 0 ≤ t → t ≤ T → z t ≤ M)
    (hlim : Tendsto (fun t ↦ exp (-(r * t)) * (z t : ℝ)) atTop (𝓝 Y)) :
    Tendsto (fun N : ℕ ↦ sInf {t : ℝ | 0 ≤ t ∧ N ≤ z t} - log (N / Y) / r)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hleft : Y * exp (-(r * δ)) < Y := by
    simpa using mul_lt_mul_of_pos_left (exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hr hδ))) hY
  have hright : Y < Y * exp (r * δ) := by
    simpa using mul_lt_mul_of_pos_left (one_lt_exp_iff.2 (mul_pos hr hδ)) hY
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hlim.eventually_const_lt hleft).and (hlim.eventually_lt_const hright))
  obtain ⟨M, hM⟩ := hbound T
  let t₀ (N : ℕ) := log (N / Y) / r
  have ht₀ : Tendsto t₀ atTop atTop := by
    have hdiv : Tendsto (fun N : ℕ ↦ (N : ℝ) / Y) atTop atTop := by
      simpa only [div_eq_mul_inv] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (inv_pos.2 hY)
    simpa only [t₀, div_eq_mul_inv, Function.comp_apply] using
      (tendsto_log_atTop.comp hdiv).atTop_mul_const (inv_pos.2 hr)
  filter_upwards [eventually_gt_atTop M, (tendsto_atTop.1 ht₀) (max T 0)] with N hN ht
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (Nat.zero_le M).trans_lt hN
  have hscale : Y * exp (r * t₀ N) = (N : ℝ) := by
    rw [show r * t₀ N = log (N / Y) by
      dsimp [t₀]
      rw [mul_comm, div_mul_cancel₀ _ hr.ne']]
    rw [exp_log (div_pos hNpos hY)]
    field_simp
  have hcancel (t : ℝ) : exp (r * t) * (exp (-(r * t)) * (z t : ℝ)) = z t := by
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hshift (t d : ℝ) :
      exp (r * t) * (Y * exp (r * d)) = Y * exp (r * (t + d)) := by
    rw [mul_add, exp_add]
    ring
  have hlate : t₀ N + δ ∈ {t : ℝ | 0 ≤ t ∧ N ≤ z t} := by
    have ht' : T ≤ t₀ N + δ := by linarith [le_trans (le_max_left T 0) ht]
    refine ⟨by linarith [le_trans (le_max_right T 0) ht], ?_⟩
    have h := mul_lt_mul_of_pos_left (hT _ ht').1 (exp_pos (r * (t₀ N + δ)))
    rw [hcancel, ← mul_neg, hshift, add_neg_cancel_right, hscale] at h
    exact_mod_cast h.le
  have hupper : sInf {t : ℝ | 0 ≤ t ∧ N ≤ z t} ≤ t₀ N + δ :=
    csInf_le ⟨0, fun _ hx ↦ hx.1⟩ hlate
  have hlower : t₀ N - δ ≤ sInf {t : ℝ | 0 ≤ t ∧ N ≤ z t} := by
    refine le_csInf ⟨_, hlate⟩ fun t htmem ↦ ?_
    change 0 ≤ t ∧ N ≤ z t at htmem
    by_contra! h
    have ht' : T ≤ t := by
      by_contra! hT'
      exact (not_le_of_gt hN) ((htmem.2).trans (hM t htmem.1 hT'.le))
    have hlt := mul_lt_mul_of_pos_left (hT t ht').2 (exp_pos (r * t))
    rw [hcancel, hshift] at hlt
    have hle : Y * exp (r * (t + δ)) ≤ N := by
      rw [← hscale]
      exact mul_le_mul_of_nonneg_left
        (exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hr.le)) hY.le
    exact (not_lt_of_ge (Nat.cast_le.2 htmem.2 : (N : ℝ) ≤ z t)) (hlt.trans_le hle)
  change dist (sInf {t : ℝ | 0 ≤ t ∧ N ≤ z t} - t₀ N) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_lt]
  have hδε : δ < ε := by dsimp [δ]; linarith
  constructor <;> linarith

private theorem hittingTime_sub_log_tendsto_of_tendsto {a : ℝ} {u : PMF ℕ} {ω : Noise}
    {Y : ℝ} (hr : 0 < growthRate a u) (hY : 0 < Y)
    (hbound : ∀ T : ℝ, ∃ M : ℕ, ∀ t, 0 ≤ t → t ≤ T → popSize a ω t ≤ M)
    (hlim : Tendsto (fun t ↦ exp (-(growthRate a u * t)) * (popSize a ω t : ℝ)) atTop (𝓝 Y)) :
    Tendsto (fun N : ℕ ↦
        hittingTime a ω N - log (N / martingaleLimit a u ω) / growthRate a u)
      atTop (𝓝 0) := by
  rw [martingaleLimit, hlim.limUnder_eq]
  exact firstCrossing_sub_log_tendsto hr hY hbound hlim

/-! ### Generations, invariance and the splicing of noises -/

private instance decIsBorn (ω : Noise) : DecidablePred (IsBorn ω)
  | [] => isTrue trivial
  | k :: c =>
    haveI := decIsBorn ω c
    inferInstanceAs (Decidable (IsBorn ω c ∧ k < offspring ω c))

private lemma lifetime_nonneg {a : ℝ} (ha : 0 < a) (ω : Noise) (c : Individual) :
    0 ≤ lifetime a ω c := by
  unfold lifetime
  exact div_nonneg (neg_nonneg.2 (log_nonpos (ω c).1.2.1 (ω c).1.2.2)) ha.le

private def bornGen (ω : Noise) : ℕ → Finset Individual
  | 0 => {[]}
  | n + 1 => (bornGen ω n).biUnion fun c ↦ (Finset.range (offspring ω c)).image (· :: c)

private lemma mem_bornGen {ω : Noise} {n : ℕ} {c : Individual} :
    c ∈ bornGen ω n ↔ c.length = n ∧ IsBorn ω c := by
  induction n generalizing c with
  | zero => cases c <;> simp [bornGen, IsBorn]
  | succ n ih =>
    cases c with
    | nil => simp [bornGen]
    | cons k c =>
      simp only [bornGen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, ih,
        List.length_cons, IsBorn, List.cons.injEq]
      constructor
      · rintro ⟨d, ⟨hd, hb⟩, j, hj, rfl, rfl⟩
        exact ⟨by rw [hd], hb, hj⟩
      · rintro ⟨hl, hb, hk⟩
        exact ⟨c, ⟨by omega, hb⟩, k, hk, rfl, rfl⟩

private def boxGen (M : ℕ) : ℕ → Finset Individual
  | 0 => {[]}
  | n + 1 => (boxGen M n).biUnion fun c ↦ (Finset.range M).image (· :: c)

private lemma mem_boxGen {M n : ℕ} {c : Individual} :
    c ∈ boxGen M n ↔ c.length = n ∧ ∀ k ∈ c, k < M := by
  induction n generalizing c with
  | zero => cases c <;> simp [boxGen]
  | succ n ih =>
    cases c with
    | nil => simp [boxGen]
    | cons k c =>
      simp only [boxGen, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, ih,
        List.length_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨d, ⟨hd, hb⟩, j, hj, rfl, rfl⟩
        exact ⟨by rw [hd], hj, hb⟩
      · rintro ⟨hl, hk, hb⟩
        exact ⟨c, ⟨by omega, hb⟩, k, hk, rfl, rfl⟩

private lemma exists_bound_mem {F : Finset Individual} :
    ∃ M₀ : ℕ, ∀ M, M₀ ≤ M → ∀ c ∈ F, ∀ k ∈ c, k < M := by
  refine ⟨F.sup List.sum + 1, fun M hM c hc k hk ↦ ?_⟩
  have h1 : k ≤ c.sum := List.le_sum_of_mem hk
  have h2 : c.sum ≤ F.sup List.sum := Finset.le_sup (f := List.sum) hc
  omega

private lemma isBorn_birthTime_congr {a : ℝ} {ω ω' : Noise} :
    ∀ c : Individual, (∀ e, e <:+ c → e.length < c.length → ω e = ω' e) →
      (IsBorn ω c ↔ IsBorn ω' c) ∧ birthTime a ω c = birthTime a ω' c
  | [], _ => by simp [IsBorn, birthTime]
  | k :: c, h => by
    have hc : ω c = ω' c := h c (List.suffix_cons k c) (by simp)
    have ih := isBorn_birthTime_congr (a := a) c fun e he hl ↦
      h e (he.trans (List.suffix_cons k c)) (by simp only [List.length_cons]; omega)
    simp [IsBorn, birthTime, offspring, lifetime, ih.1, ih.2, hc]

private lemma measurableSet_isBorn : ∀ c : Individual, MeasurableSet {ω : Noise | IsBorn ω c}
  | [] => by simp [IsBorn]
  | k :: c => by
    have h : MeasurableSet {ω : Noise | k < offspring ω c} :=
      measurableSet_lt measurable_const ((measurable_fst.comp measurable_snd).comp
        (measurable_pi_apply c))
    exact (measurableSet_isBorn c).inter h

private lemma measurable_lifetime (a : ℝ) (c : Individual) :
    Measurable fun ω : Noise ↦ lifetime a ω c := by
  unfold lifetime
  fun_prop

private lemma measurable_birthTime (a : ℝ) : ∀ c : Individual,
    Measurable fun ω : Noise ↦ birthTime a ω c
  | [] => measurable_const
  | _ :: c => (measurable_birthTime a c).add (measurable_lifetime a c)

private lemma measurePreserving_piecewise (u : PMF ℕ) (S : Set Individual)
    [DecidablePred (· ∈ S)] :
    MeasurePreserving (fun p : Noise × Noise ↦ S.piecewise p.2 p.1)
      ((noiseLaw u).prod (noiseLaw u)) (noiseLaw u) := by
  have hmeas : Measurable (fun p : Noise × Noise ↦ S.piecewise p.2 p.1) := by
    refine Measurable.of_eval fun d ↦ ?_
    by_cases hd : d ∈ S
    · have h : (fun p : Noise × Noise ↦ S.piecewise p.2 p.1 d) = fun p ↦ p.2 d :=
        funext fun p ↦ Set.piecewise_eq_of_mem _ _ _ hd
      rw [h]
      fun_prop
    · have h : (fun p : Noise × Noise ↦ S.piecewise p.2 p.1 d) = fun p ↦ p.1 d :=
        funext fun p ↦ Set.piecewise_eq_of_notMem _ _ _ hd
      rw [h]
      fun_prop
  refine ⟨hmeas, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply hmeas (.pi s.countable_toSet fun i _ ↦ ht i)]
  have hpre : (fun p : Noise × Noise ↦ S.piecewise p.2 p.1) ⁻¹' (s : Set Individual).pi t =
      ((s.filter (· ∉ S) : Finset Individual) : Set Individual).pi t ×ˢ
        ((s.filter (· ∈ S) : Finset Individual) : Set Individual).pi t := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · simpa [Set.piecewise, hi.2] using h i hi.1
      · simpa [Set.piecewise, hi.2] using h i hi.1
    · rintro ⟨h1, h2⟩ i hi
      by_cases hiS : i ∈ S
      · simpa [Set.piecewise, hiS] using h2 i ⟨hi, hiS⟩
      · simpa [Set.piecewise, hiS] using h1 i ⟨hi, hiS⟩
  rw [hpre, Measure.prod_prod, noiseLaw, Measure.infinitePi_pi _ (fun i _ ↦ ht i),
    Measure.infinitePi_pi _ (fun i _ ↦ ht i), mul_comm, Finset.prod_filter_mul_prod_filter_not]

open Classical in
private lemma measure_inter_eq_mul_of_split (u : PMF ℕ) (S : Set Individual) {E F : Set Noise}
    (hEm : MeasurableSet E) (hFm : MeasurableSet F)
    (hE : ∀ ω ω' : Noise, (∀ d ∉ S, ω d = ω' d) → (ω ∈ E ↔ ω' ∈ E))
    (hF : ∀ ω ω' : Noise, (∀ d ∈ S, ω d = ω' d) → (ω ∈ F ↔ ω' ∈ F)) :
    noiseLaw u (E ∩ F) = noiseLaw u E * noiseLaw u F := by
  have hΨ := measurePreserving_piecewise u S
  have hpre : (fun p : Noise × Noise ↦ S.piecewise p.2 p.1) ⁻¹' (E ∩ F) = E ×ˢ F := by
    ext p
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod]
    rw [hE _ p.1 fun d hd ↦ Set.piecewise_eq_of_notMem _ _ _ hd,
      hF _ p.2 fun d hd ↦ Set.piecewise_eq_of_mem _ _ _ hd]
  rw [← hΨ.measure_preimage (hEm.inter hFm).nullMeasurableSet, hpre, Measure.prod_prod]

private lemma integral_integrateOut (u : PMF ℕ) (c : Individual)
    {Φ : Noise → IndividualNoise → ℝ} (hΦm : Measurable (Function.uncurry Φ))
    (hΦ : ∀ ω ω' : Noise, (∀ d ≠ c, ω d = ω' d) → ∀ x, Φ ω x = Φ ω' x)
    (hint : Integrable (fun ω ↦ Φ ω (ω c)) (noiseLaw u)) :
    ∫ ω, Φ ω (ω c) ∂noiseLaw u = ∫ ω, ∫ x, Φ ω x ∂individualLaw u ∂noiseLaw u := by
  have hΨ := measurePreserving_piecewise u {c}
  have hgm : Measurable fun ω : Noise ↦ Φ ω (ω c) :=
    hΦm.comp (measurable_id.prodMk (measurable_pi_apply c))
  have hcomp : (fun ω : Noise ↦ Φ ω (ω c)) ∘
      (fun p : Noise × Noise ↦ ({c} : Set _).piecewise p.2 p.1) = fun p ↦ Φ p.1 (p.2 c) := by
    funext p
    simp only [Function.comp_apply, Set.piecewise_eq_of_mem _ _ _ (Set.mem_singleton c)]
    exact hΦ (({c} : Set Individual).piecewise p.2 p.1) p.1
      (fun d hd ↦ Set.piecewise_eq_of_notMem _ _ _ (by simpa using hd)) _
  have hmap := integral_map (μ := (noiseLaw u).prod (noiseLaw u)) hΨ.measurable.aemeasurable
    (f := fun ω : Noise ↦ Φ ω (ω c)) (by rw [hΨ.map_eq]; exact hgm.aestronglyMeasurable)
  rw [hΨ.map_eq] at hmap
  rw [hmap, show (fun p : Noise × Noise ↦ Φ (({c} : Set Individual).piecewise p.2 p.1)
    (({c} : Set Individual).piecewise p.2 p.1 c)) = fun p ↦ Φ p.1 (p.2 c) from hcomp]
  have hint' : Integrable (fun p : Noise × Noise ↦ Φ p.1 (p.2 c))
      ((noiseLaw u).prod (noiseLaw u)) := by
    rw [← hcomp]
    exact hΨ.integrable_comp_of_integrable hint
  rw [integral_prod _ hint']
  congr 1 with ω
  have he := measurePreserving_eval_infinitePi (fun _ : Individual ↦ individualLaw u) c
  rw [← noiseLaw] at he
  have hmap' := integral_map (μ := noiseLaw u) he.measurable.aemeasurable
    (f := fun x ↦ Φ ω x) (by
      rw [he.map_eq]
      exact (hΦm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  rw [he.map_eq] at hmap'
  exact hmap'.symm

private lemma lintegral_integrateOut (u : PMF ℕ) (c : Individual)
    {Φ : Noise → IndividualNoise → ℝ≥0∞} (hΦm : Measurable (Function.uncurry Φ))
    (hΦ : ∀ ω ω' : Noise, (∀ d ≠ c, ω d = ω' d) → ∀ x, Φ ω x = Φ ω' x) :
    ∫⁻ ω, Φ ω (ω c) ∂noiseLaw u = ∫⁻ ω, ∫⁻ x, Φ ω x ∂individualLaw u ∂noiseLaw u := by
  have hΨ := measurePreserving_piecewise u {c}
  have hgm : Measurable fun ω : Noise ↦ Φ ω (ω c) :=
    hΦm.comp (measurable_id.prodMk (measurable_pi_apply c))
  have hcomp : (fun ω : Noise ↦ Φ ω (ω c)) ∘
      (fun p : Noise × Noise ↦ ({c} : Set _).piecewise p.2 p.1) = fun p ↦ Φ p.1 (p.2 c) := by
    funext p
    simp only [Function.comp_apply, Set.piecewise_eq_of_mem _ _ _ (Set.mem_singleton c)]
    exact hΦ (({c} : Set Individual).piecewise p.2 p.1) p.1
      (fun d hd ↦ Set.piecewise_eq_of_notMem _ _ _ (by simpa using hd)) _
  have h1 : ∫⁻ ω, Φ ω (ω c) ∂noiseLaw u =
      ∫⁻ p, Φ p.1 (p.2 c) ∂(noiseLaw u).prod (noiseLaw u) := by
    rw [← hΨ.lintegral_comp hgm]
    exact lintegral_congr fun p ↦ congrFun hcomp p
  rw [h1,
    lintegral_prod (fun p : Noise × Noise ↦ Φ p.1 (p.2 c)) (hΦm.comp (measurable_fst.prodMk
      ((measurable_pi_apply c).comp measurable_snd))).aemeasurable]
  congr 1 with ω
  have he := measurePreserving_eval_infinitePi (fun _ : Individual ↦ individualLaw u) c
  rw [← noiseLaw] at he
  exact he.lintegral_comp (f := fun x ↦ Φ ω x) (hΦm.comp (measurable_const.prodMk measurable_id))

private lemma lintegral_mul_eval (u : PMF ℕ) (c : Individual) {F : Noise → ℝ≥0∞}
    {G : IndividualNoise → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    (hFc : ∀ ω ω' : Noise, (∀ d ≠ c, ω d = ω' d) → F ω = F ω') :
    ∫⁻ ω, F ω * G (ω c) ∂noiseLaw u = (∫⁻ ω, F ω ∂noiseLaw u) * ∫⁻ x, G x ∂individualLaw u := by
  rw [lintegral_integrateOut u c (Φ := fun ω x ↦ F ω * G x)
    ((hF.comp measurable_fst).mul (hG.comp measurable_snd))
    (fun ω ω' h x ↦ by rw [hFc ω ω' h])]
  simp_rw [lintegral_const_mul _ hG]
  rw [lintegral_mul_const _ hF]

/-- The noise of the subtree of the child `k` of the ancestor. -/
private def shift (k : ℕ) (ω : Noise) : Noise := fun c ↦ ω (c ++ [k])

private lemma measurePreserving_shift (u : PMF ℕ) (k : ℕ) :
    MeasurePreserving (shift k) (noiseLaw u) (noiseLaw u) := by
  refine ⟨Measurable.of_eval fun c ↦ measurable_pi_apply _, ?_⟩
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Individual ↦ individualLaw u)
    (f := fun c : Individual ↦ c ++ [k]) (List.append_left_injective [k])

private lemma isBorn_birthTime_append {a : ℝ} (ω : Noise) (k : ℕ) : ∀ c : Individual,
    (IsBorn ω (c ++ [k]) ↔ k < offspring ω [] ∧ IsBorn (shift k ω) c) ∧
      birthTime a ω (c ++ [k]) = lifetime a ω [] + birthTime a (shift k ω) c
  | [] => by simp [IsBorn, birthTime]
  | j :: c => by
    have ih := isBorn_birthTime_append (a := a) ω k c
    simp only [List.cons_append, IsBorn, birthTime, ih.1, ih.2]
    refine ⟨?_, ?_⟩
    · simp only [offspring, shift]
      tauto
    · simp only [lifetime, shift]
      ring

/-! ### Integrals over the noise of one individual -/

/-- The lifetime `-ln U / a` read off one individual's noise. -/
private noncomputable def life (a : ℝ) (x : IndividualNoise) : ℝ := -log (x.1 : ℝ) / a

private lemma measurable_life (a : ℝ) : Measurable (life a) := by
  unfold life
  fun_prop

private lemma life_nonneg {a : ℝ} (ha : 0 < a) (x : IndividualNoise) : 0 ≤ life a x :=
  div_nonneg (neg_nonneg.2 (log_nonpos x.1.2.1 x.1.2.2)) ha.le

private lemma measurePreserving_offspring (u : PMF ℕ) :
    MeasurePreserving (fun x : IndividualNoise ↦ x.2.1) (individualLaw u) u.toMeasure :=
  measurePreserving_fst.comp measurePreserving_snd

private lemma integrable_pmf_of_summable {u : PMF ℕ} {f : ℕ → ℝ}
    (hs : Summable fun k ↦ |f k| * (u k).toReal) : Integrable f u.toMeasure := by
  refine ⟨measurable_from_nat.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_countable']
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have heq (k : ℕ) : ‖f k‖ₑ * u k = ENNReal.ofReal (|f k| * (u k).toReal) := by
    rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_toReal (u.apply_ne_top k),
      ← Real.eNorm_eq_ofReal_abs]
  simp_rw [heq]
  exact lt_top_iff_ne_top.2 hs.tsum_ofReal_ne_top

private lemma summable_offspring {u : PMF ℕ} (hm : 1 < offspringMean u) :
    Summable fun k : ℕ ↦ (k : ℝ) * (u k).toReal := by
  by_contra h
  rw [offspringMean, tsum_eq_zero_of_not_summable h] at hm
  exact (not_lt_of_ge zero_le_one) hm

private lemma integral_offspring {u : PMF ℕ} (hs : Summable fun k : ℕ ↦ (k : ℝ) * (u k).toReal) :
    ∫ k, (k : ℝ) ∂u.toMeasure = offspringMean u := by
  rw [PMF.integral_eq_tsum _ _ (integrable_pmf_of_summable (by simpa using hs)), offspringMean]
  congr with k
  rw [smul_eq_mul, mul_comm]

private lemma integral_offspring_mul {u : PMF ℕ}
    (hs : Summable fun k : ℕ ↦ (k : ℝ) * (u k).toReal) (g : I → ℝ) :
    ∫ x : IndividualNoise, (x.2.1 : ℝ) * g x.1 ∂individualLaw u =
      offspringMean u * ∫ x : IndividualNoise, g x.1 ∂individualLaw u := by
  have h := integral_prod_mul (μ := (volume : Measure I))
    (ν := u.toMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))
    g (fun z ↦ (z.1 : ℝ))
  have h2 := integral_prod_mul (μ := u.toMeasure)
    (ν := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)) (fun k : ℕ ↦ (k : ℝ))
    (fun _ ↦ (1 : ℝ))
  have h3 := integral_prod_mul (μ := (volume : Measure I))
    (ν := u.toMeasure.prod (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)))
    g (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h2 h3
  rw [individualLaw, h3]
  simp_rw [mul_comm (_ : ℝ) (g _)]
  rw [h, h2, integral_offspring hs, mul_comm]

private lemma integral_uniform (u : PMF ℕ) {G : ℝ → ℝ} (hG : Measurable G) :
    ∫ x : IndividualNoise, G (x.1 : ℝ) ∂individualLaw u = ∫ y in Ioo (0 : ℝ) 1, G y := by
  have hmp : MeasurePreserving (fun x : IndividualNoise ↦ x.1) (individualLaw u) volume :=
    measurePreserving_fst
  have hmap := integral_map (μ := individualLaw u) hmp.measurable.aemeasurable
    (f := fun y : I ↦ G y)
    (hG.comp measurable_subtype_coe).aestronglyMeasurable
  rw [hmp.map_eq] at hmap
  rw [← hmap, unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    G, integral_Icc_eq_integral_Ioo]

private lemma integral_Ioo_rpow {r θ : ℝ} (hr : 0 ≤ r) (hθ : 0 ≤ θ) :
    ∫ y in Ioo (0 : ℝ) θ, y ^ r = θ ^ (r + 1) / (r + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hθ,
    integral_rpow (Or.inl (by linarith))]
  simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]

private lemma exp_mul_life {a r y : ℝ} (ha : 0 < a) (hy : 0 < y) :
    exp (-(a * r * (-log y / a))) = y ^ r := by
  rw [rpow_def_of_pos hy]
  congr 1
  field_simp

private lemma integral_exp_life (u : PMF ℕ) {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∫ x, exp (-(a * r * life a x)) ∂individualLaw u = 1 / (r + 1) := by
  change ∫ x : IndividualNoise, (fun y : ℝ ↦ exp (-(a * r * (-log y / a)))) (x.1 : ℝ)
    ∂individualLaw u = _
  rw [integral_uniform u (G := fun y : ℝ ↦ exp (-(a * r * (-log y / a)))) (by fun_prop),
    setIntegral_congr_fun measurableSet_Ioo
    (g := fun y ↦ y ^ r) (fun y hy ↦ exp_mul_life ha hy.1), integral_Ioo_rpow hr zero_le_one]
  simp

private lemma integral_exp_life_lt (u : PMF ℕ) {a r s : ℝ} (ha : 0 < a) (hr : 0 ≤ r)
    (hs : 0 ≤ s) :
    ∫ x, exp (-(a * r * life a x)) * (if s < life a x then 1 else 0) ∂individualLaw u =
      exp (-(a * s)) ^ (r + 1) / (r + 1) := by
  set θ := exp (-(a * s)) with hθdef
  have hθ0 : 0 < θ := exp_pos _
  have hθ1 : θ ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  change ∫ x : IndividualNoise, (fun y : ℝ ↦ exp (-(a * r * (-log y / a))) *
    (if s < -log y / a then 1 else 0)) (x.1 : ℝ) ∂individualLaw u = _
  have hGm : Measurable fun y : ℝ ↦ exp (-(a * r * (-log y / a))) *
      (if s < -log y / a then (1 : ℝ) else 0) :=
    (by fun_prop : Measurable fun y : ℝ ↦ exp (-(a * r * (-log y / a)))).mul
      (Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
        measurable_const)
  rw [integral_uniform u hGm, setIntegral_congr_fun measurableSet_Ioo
    (g := (Ioo 0 θ).indicator fun y ↦ y ^ r), setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.2 (Ioo_subset_Ioo_right hθ1), integral_Ioo_rpow hr hθ0.le]
  intro y hy
  have hy0 := hy.1
  have key : s < -log y / a ↔ y < θ := by
    rw [lt_div_iff₀ ha, hθdef, ← Real.log_lt_iff_lt_exp hy0]
    constructor <;> intro h <;> linarith
  by_cases h : y < θ
  · simp only [key.2 h, ite_true, mul_one, Set.indicator_of_mem (show y ∈ Ioo 0 θ from ⟨hy0, h⟩)]
    exact exp_mul_life ha hy0
  · have hn : y ∉ Ioo 0 θ := fun hm ↦ h hm.2
    simp [mt key.1 h, hn]

private lemma integral_life_le (u : PMF ℕ) {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    ∫ x, (if life a x ≤ s then (1 : ℝ) else 0) ∂individualLaw u = 1 - exp (-(a * s)) := by
  have h := integral_exp_life_lt u ha le_rfl hs
  simp only [mul_zero, zero_mul, neg_zero, exp_zero, one_mul, zero_add, rpow_one,
    div_one] at h
  have hint : Integrable (fun x ↦ if s < life a x then (1 : ℝ) else 0) (individualLaw u) :=
    (integrable_const (1 : ℝ)).mono
      (Measurable.ite (measurableSet_lt measurable_const (measurable_life a)) measurable_const
        measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by split_ifs <;> simp)
  have heq : (fun x ↦ if life a x ≤ s then (1 : ℝ) else 0) =
      fun x ↦ 1 - if s < life a x then (1 : ℝ) else 0 := by
    funext x
    by_cases hx : life a x ≤ s
    · simp [hx, not_lt.2 hx]
    · simp [hx, lt_of_not_ge hx]
  rw [heq, integral_sub (integrable_const 1) hint, h]
  simp

private lemma summable_sq_offspring {u : PMF ℕ}
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    Summable fun k : ℕ ↦ (1 + (k : ℝ)) ^ 2 * (u k).toReal := by
  have hu : Summable fun k ↦ (u k).toReal := ENNReal.summable_toReal (by simp [u.tsum_coe])
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) ((hu.add h3).mul_left 4)
  have hk : (1 + (k : ℝ)) ^ 2 ≤ 4 * (1 + (k : ℝ) ^ 3) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · have h0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : (k : ℝ) ≤ k ^ 2 := by nlinarith
      have h2 : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
      nlinarith
  calc (1 + (k : ℝ)) ^ 2 * (u k).toReal ≤ 4 * (1 + (k : ℝ) ^ 3) * (u k).toReal :=
        mul_le_mul_of_nonneg_right hk ENNReal.toReal_nonneg
    _ = _ := by ring

private lemma integrable_sq_offspring {u : PMF ℕ}
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    Integrable (fun x : IndividualNoise ↦ (1 + (x.2.1 : ℝ)) ^ 2) (individualLaw u) :=
  (measurePreserving_offspring u).integrable_comp_of_integrable
    (g := fun k : ℕ ↦ (1 + (k : ℝ)) ^ 2) (integrable_pmf_of_summable (by
      simpa [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 + _) ^ 2)] using
        summable_sq_offspring h3))

/-! ### Weights and orthogonal sums over the tree -/

private lemma birthTime_nonneg {a : ℝ} (ha : 0 < a) (ω : Noise) : ∀ c : Individual,
    0 ≤ birthTime a ω c
  | [] => le_rfl
  | _ :: c => add_nonneg (birthTime_nonneg ha ω c) (lifetime_nonneg ha ω c)

/-- The weight `e^{-a r L}` of one individual's lifetime `L`. -/
private noncomputable def wt (a r : ℝ) (x : IndividualNoise) : ℝ≥0∞ :=
  ENNReal.ofReal (exp (-(a * r * life a x)))

private lemma measurable_wt (a r : ℝ) : Measurable (wt a r) :=
  ENNReal.measurable_ofReal.comp (by have := measurable_life a; fun_prop)

private lemma birthWeight_wt (a r : ℝ) (ω : Noise) : ∀ c : Individual,
    birthWeight (wt a r) ω c =
      if IsBorn ω c then ENNReal.ofReal (exp (-(a * r * birthTime a ω c))) else 0
  | [] => by simp [birthWeight, IsBorn, birthTime]
  | k :: c => by
    rw [birthWeight, birthWeight_wt a r ω c, edgeWeight]
    by_cases hc : IsBorn ω c
    · by_cases hk : k < (ω c).2.1
      · have hb : IsBorn ω (k :: c) := ⟨hc, hk⟩
        simp only [hk, hc, hb, ↓reduceIte]
        rw [wt, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, birthTime]
        congr 2
        simp only [life, lifetime]
        ring
      · have hb : ¬ IsBorn ω (k :: c) := fun h ↦ hk h.2
        simp [hk, hb]
    · have hb : ¬ IsBorn ω (k :: c) := fun h ↦ hc h.1
      simp [hc, hb]

private lemma integrable_offspring {u : PMF ℕ}
    (hs : Summable fun k : ℕ ↦ (k : ℝ) * (u k).toReal) :
    Integrable (fun x : IndividualNoise ↦ (x.2.1 : ℝ)) (individualLaw u) :=
  (measurePreserving_offspring u).integrable_comp_of_integrable
    (g := fun k : ℕ ↦ (k : ℝ)) (integrable_pmf_of_summable (by simpa using hs))

private lemma lintegral_offspring_wt {a : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hs : Summable fun k : ℕ ↦ (k : ℝ) * (u k).toReal) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x, (x.2.1 : ℝ≥0∞) * wt a r x ∂individualLaw u =
      ENNReal.ofReal (offspringMean u / (r + 1)) := by
  have hint : Integrable (fun x : IndividualNoise ↦ (x.2.1 : ℝ) * exp (-(a * r * life a x)))
      (individualLaw u) := by
    refine (integrable_offspring hs).mono
      ((by fun_prop : Measurable fun x : IndividualNoise ↦ (x.2.1 : ℝ)).mul
        (by have := measurable_life a; fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    refine mul_le_of_le_one_right (norm_nonneg _) (exp_le_one_iff.2 ?_)
    have := life_nonneg ha x
    have : 0 ≤ a * r := mul_nonneg ha.le hr
    nlinarith
  have hcomp : ∫ x : IndividualNoise, (x.2.1 : ℝ) * exp (-(a * r * life a x)) ∂individualLaw u =
      offspringMean u / (r + 1) := by
    have h := integral_offspring_mul hs (fun y : I ↦ exp (-(a * r * (-log (y : ℝ) / a))))
    change _ = offspringMean u * ∫ x, exp (-(a * r * life a x)) ∂individualLaw u at h
    rw [show (fun x : IndividualNoise ↦ (x.2.1 : ℝ) * exp (-(a * r * life a x))) =
      fun x ↦ (x.2.1 : ℝ) * exp (-(a * r * (-log (x.1 : ℝ) / a))) from rfl, h,
      integral_exp_life u ha hr]
    ring
  rw [← hcomp, ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ by positivity)]
  congr with x
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, wt]

/-- The term `1_{c born} h(σ_c, ω_c)` of the individual `c` in an orthogonal sum. -/
private noncomputable def term (a : ℝ) (h : ℝ → IndividualNoise → ℝ) (c : Individual)
    (ω : Noise) : ℝ :=
  if IsBorn ω c then h (birthTime a ω c) (ω c) else 0

private lemma measurable_term (a : ℝ) {h : ℝ → IndividualNoise → ℝ}
    (hm : Measurable (Function.uncurry h)) (c : Individual) : Measurable (term a h c) :=
  Measurable.ite (measurableSet_isBorn c)
    (hm.comp ((measurable_birthTime a c).prodMk (measurable_pi_apply c))) measurable_const

private lemma term_congr {a : ℝ} {h : ℝ → IndividualNoise → ℝ} {c : Individual}
    {ω ω' : Noise} (hωω' : ∀ e, e <:+ c → ω e = ω' e) : term a h c ω = term a h c ω' := by
  have hc := isBorn_birthTime_congr (a := a) c (fun e he _ ↦ hωω' e he)
  simp only [term, hc.1, hc.2, hωω' c List.suffix_rfl]

private lemma integrable_sq_offspring_eval {u : PMF ℕ}
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) (c : Individual) :
    Integrable (fun ω : Noise ↦ (1 + ((ω c).2.1 : ℝ)) ^ 2) (noiseLaw u) :=
  (measurePreserving_eval_infinitePi (fun _ : Individual ↦ individualLaw u) c
    ).integrable_comp_of_integrable (g := fun x : IndividualNoise ↦ (1 + (x.2.1 : ℝ)) ^ 2)
    (integrable_sq_offspring h3)

private lemma sq_term_le {a r D : ℝ} (ha : 0 < a) (hr : 0 ≤ r) {h : ℝ → IndividualNoise → ℝ}
    (hb : ∀ y, 0 ≤ y → ∀ x, h y x ^ 2 ≤ D * (1 + (x.2.1 : ℝ)) ^ 2 * exp (-(a * r * y)))
    (c : Individual) (ω : Noise) :
    term a h c ω ^ 2 ≤ D * (1 + ((ω c).2.1 : ℝ)) ^ 2 * exp (-(a * r * birthTime a ω c)) ∧
      term a h c ω ^ 2 ≤ D * (1 + ((ω c).2.1 : ℝ)) ^ 2 := by
  have hy0 := birthTime_nonneg ha ω c
  have hD : 0 ≤ D := by
    have := (sq_nonneg (h 0 (ω c))).trans (hb 0 le_rfl (ω c))
    simp only [mul_zero, neg_zero, exp_zero, mul_one] at this
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have he : exp (-(a * r * birthTime a ω c)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (mul_nonneg ha.le hr) hy0))
  have h1 : term a h c ω ^ 2 ≤
      D * (1 + ((ω c).2.1 : ℝ)) ^ 2 * exp (-(a * r * birthTime a ω c)) := by
    unfold term
    split_ifs
    · exact hb _ hy0 _
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  exact ⟨h1, h1.trans (mul_le_of_le_one_right (by positivity) he)⟩

private lemma integrable_term_mul {a r D : ℝ} {u : PMF ℕ} (ha : 0 < a) (hr : 0 ≤ r)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) {h : ℝ → IndividualNoise → ℝ}
    (hm : Measurable (Function.uncurry h))
    (hb : ∀ y, 0 ≤ y → ∀ x, h y x ^ 2 ≤ D * (1 + (x.2.1 : ℝ)) ^ 2 * exp (-(a * r * y)))
    (c c' : Individual) :
    Integrable (fun ω ↦ term a h c ω * term a h c' ω) (noiseLaw u) := by
  refine (((integrable_sq_offspring_eval h3 c).add (integrable_sq_offspring_eval h3 c')).const_mul
    D).mono' ((measurable_term a hm c).mul (measurable_term a hm c')).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  have h1 := (sq_term_le ha hr hb c ω).2
  have h2 := (sq_term_le ha hr hb c' ω).2
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Pi.add_apply]
  have : |term a h c ω| * |term a h c' ω| ≤ term a h c ω ^ 2 + term a h c' ω ^ 2 := by
    nlinarith [abs_nonneg (term a h c ω), abs_nonneg (term a h c' ω), sq_abs (term a h c ω),
      sq_abs (term a h c' ω), sq_nonneg (|term a h c ω| - |term a h c' ω|)]
  linarith [mul_add D ((1 + ((ω c).2.1 : ℝ)) ^ 2) ((1 + ((ω c').2.1 : ℝ)) ^ 2)]

private lemma integral_term_mul_eq_zero {a r D : ℝ} {u : PMF ℕ} (ha : 0 < a) (hr : 0 ≤ r)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) {h : ℝ → IndividualNoise → ℝ}
    (hm : Measurable (Function.uncurry h))
    (h0 : ∀ y, 0 ≤ y → ∫ x, h y x ∂individualLaw u = 0)
    (hb : ∀ y, 0 ≤ y → ∀ x, h y x ^ 2 ≤ D * (1 + (x.2.1 : ℝ)) ^ 2 * exp (-(a * r * y)))
    {c c' : Individual} (hcc' : ¬ c <:+ c') :
    ∫ ω, term a h c ω * term a h c' ω ∂noiseLaw u = 0 := by
  let Φ : Noise → IndividualNoise → ℝ := fun ω x ↦
    (if IsBorn ω c then h (birthTime a ω c) x else 0) * term a h c' ω
  have hΦm : Measurable (Function.uncurry Φ) :=
    (Measurable.ite ((measurableSet_isBorn c).preimage measurable_fst)
      (hm.comp (((measurable_birthTime a c).comp measurable_fst).prodMk measurable_snd))
      measurable_const).mul ((measurable_term a hm c').comp measurable_fst)
  have hΦ : ∀ ω ω' : Noise, (∀ d ≠ c, ω d = ω' d) → ∀ x, Φ ω x = Φ ω' x := by
    intro ω ω' hωω' x
    have hc := isBorn_birthTime_congr (a := a) c fun e _ hl ↦ hωω' e (by rintro rfl; omega)
    have hc' : term a h c' ω = term a h c' ω' :=
      term_congr fun e he ↦ hωω' e (by rintro rfl; exact hcc' he)
    simp only [Φ, hc.1, hc.2, hc']
  have hio := integral_integrateOut u c hΦm hΦ (integrable_term_mul ha hr h3 hm hb c c')
  change ∫ ω, term a h c ω * term a h c' ω ∂noiseLaw u = _ at hio
  rw [hio]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [Φ, Pi.zero_apply]
  rw [integral_mul_const]
  split_ifs
  · rw [h0 _ (birthTime_nonneg ha ω c), zero_mul]
  · simp

private lemma integral_term_mul_eq_zero_of_ne {a r D : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hr : 0 ≤ r) (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal)
    {h : ℝ → IndividualNoise → ℝ} (hm : Measurable (Function.uncurry h))
    (h0 : ∀ y, 0 ≤ y → ∫ x, h y x ∂individualLaw u = 0)
    (hb : ∀ y, 0 ≤ y → ∀ x, h y x ^ 2 ≤ D * (1 + (x.2.1 : ℝ)) ^ 2 * exp (-(a * r * y)))
    {c c' : Individual} (hcc' : c ≠ c') :
    ∫ ω, term a h c ω * term a h c' ω ∂noiseLaw u = 0 := by
  by_cases hs : c <:+ c'
  · have hs' : ¬ c' <:+ c := fun h' ↦
      hcc' (hs.eq_of_length (le_antisymm hs.length_le h'.length_le))
    simp_rw [mul_comm (term a h c _)]
    exact integral_term_mul_eq_zero ha hr h3 hm h0 hb hs'
  · exact integral_term_mul_eq_zero ha hr h3 hm h0 hb hs

private lemma birthWeight_wt_congr {a r : ℝ} {c : Individual} {ω ω' : Noise}
    (hωω' : ∀ d ≠ c, ω d = ω' d) : birthWeight (wt a r) ω c = birthWeight (wt a r) ω' c := by
  have hc := isBorn_birthTime_congr (a := a) c fun e _ hl ↦ hωω' e (by rintro rfl; omega)
  simp only [birthWeight_wt, hc.1, hc.2]

private lemma lintegral_sq_sum_term_le {a r D : ℝ} {u : PMF ℕ} (ha : 0 < a) (hr : 0 ≤ r)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) {h : ℝ → IndividualNoise → ℝ}
    (hm : Measurable (Function.uncurry h))
    (h0 : ∀ y, 0 ≤ y → ∫ x, h y x ∂individualLaw u = 0)
    (hb : ∀ y, 0 ≤ y → ∀ x, h y x ^ 2 ≤ D * (1 + (x.2.1 : ℝ)) ^ 2 * exp (-(a * r * y)))
    (S : Finset Individual) :
    ∫⁻ ω, ENNReal.ofReal ((∑ c ∈ S, term a h c ω) ^ 2) ∂noiseLaw u ≤
      ENNReal.ofReal D * (∫⁻ x, ENNReal.ofReal ((1 + (x.2.1 : ℝ)) ^ 2) ∂individualLaw u) *
        ∑ c ∈ S, ∫⁻ ω, birthWeight (wt a r) ω c ∂noiseLaw u := by
  have hD : 0 ≤ D := by
    let x0 : IndividualNoise := (0, 0, fun _ ↦ 0)
    have := (sq_nonneg (h 0 x0)).trans (hb 0 le_rfl x0)
    simp only [mul_zero, neg_zero, exp_zero, mul_one] at this
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hexp : ∀ ω, (∑ c ∈ S, term a h c ω) ^ 2 =
      ∑ c ∈ S, ∑ c' ∈ S, term a h c ω * term a h c' ω := fun ω ↦ by
    rw [sq, Finset.sum_mul_sum]
  have hint2 : ∀ c, Integrable (fun ω ↦ term a h c ω ^ 2) (noiseLaw u) := fun c ↦
    (integrable_term_mul ha hr h3 hm hb c c).congr
      (Eventually.of_forall fun ω ↦ (sq (term a h c ω)).symm)
  have hint : Integrable (fun ω ↦ (∑ c ∈ S, term a h c ω) ^ 2) (noiseLaw u) := by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun c' _ ↦
      integrable_term_mul ha hr h3 hm hb c c'
  have hsq : ∫ ω, (∑ c ∈ S, term a h c ω) ^ 2 ∂noiseLaw u =
      ∑ c ∈ S, ∫ ω, term a h c ω ^ 2 ∂noiseLaw u := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun c' _ ↦
      integrable_term_mul ha hr h3 hm hb c c']
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [integral_finsetSum _ fun c' _ ↦ integrable_term_mul ha hr h3 hm hb c c',
      Finset.sum_eq_single c]
    · simp_rw [sq]
    · intro c' _ hne
      exact integral_term_mul_eq_zero_of_ne ha hr h3 hm h0 hb (Ne.symm hne)
    · intro hn
      exact absurd hc hn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω ↦ sq_nonneg _), hsq,
    ENNReal.ofReal_sum_of_nonneg (fun c _ ↦ integral_nonneg fun ω ↦ sq_nonneg _),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [ofReal_integral_eq_lintegral_ofReal (hint2 c) (Eventually.of_forall fun ω ↦ sq_nonneg _)]
  have hG : Measurable fun x : IndividualNoise ↦ ENNReal.ofReal ((1 + (x.2.1 : ℝ)) ^ 2) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  calc ∫⁻ ω, ENNReal.ofReal (term a h c ω ^ 2) ∂noiseLaw u
      ≤ ∫⁻ ω, ENNReal.ofReal D * (birthWeight (wt a r) ω c *
          ENNReal.ofReal ((1 + ((ω c).2.1 : ℝ)) ^ 2)) ∂noiseLaw u := by
        refine lintegral_mono fun ω ↦ ?_
        rw [birthWeight_wt]
        split_ifs with hc
        · rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul hD]
          refine ENNReal.ofReal_le_ofReal ((sq_term_le ha hr hb c ω).1.trans_eq ?_)
          ring
        · simp [term, hc]
    _ = ENNReal.ofReal D * (∫⁻ x, ENNReal.ofReal ((1 + (x.2.1 : ℝ)) ^ 2) ∂individualLaw u) *
          ∫⁻ ω, birthWeight (wt a r) ω c ∂noiseLaw u := by
        rw [lintegral_const_mul _ (f := fun ω ↦ birthWeight (wt a r) ω c *
          ENNReal.ofReal ((1 + ((ω c).2.1 : ℝ)) ^ 2))
          ((measurable_birthWeight (measurable_wt a r) c).mul (hG.comp (measurable_pi_apply c))),
          lintegral_mul_eval u c (measurable_birthWeight (measurable_wt a r) c) hG
            (fun ω ω' h ↦ birthWeight_wt_congr h)]
        ring

/-! ### The martingale differences of the counting processes -/

private lemma integrable_offspring_mul_bdd {u : PMF ℕ}
    (hs : Summable fun k : ℕ ↦ (k : ℝ) * (u k).toReal) {g : IndividualNoise → ℝ}
    (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    Integrable (fun x : IndividualNoise ↦ (x.2.1 : ℝ) * g x) (individualLaw u) :=
  (integrable_offspring hs).mono
    ((by fun_prop : Measurable fun x : IndividualNoise ↦ (x.2.1 : ℝ)).mul hg).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg1 x))

private lemma integral_offspring_exp {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hm : 1 < offspringMean u) :
    ∫ x, (x.2.1 : ℝ) * exp (-(a * (offspringMean u - 1) * life a x)) ∂individualLaw u = 1 := by
  have h := integral_offspring_mul (summable_offspring hm)
    (fun y : I ↦ exp (-(a * (offspringMean u - 1) * (-log (y : ℝ) / a))))
  change _ = offspringMean u * ∫ x, exp (-(a * (offspringMean u - 1) * life a x))
    ∂individualLaw u at h
  rw [show (fun x : IndividualNoise ↦ (x.2.1 : ℝ) * exp (-(a * (offspringMean u - 1) *
    life a x))) = fun x ↦ (x.2.1 : ℝ) * exp (-(a * (offspringMean u - 1) *
      (-log (x.1 : ℝ) / a))) from rfl, h, integral_exp_life u ha (by linarith)]
  field_simp
  ring

private lemma integral_offspring_exp_lt {a s : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) (hs : 0 ≤ s) :
    ∫ x, (x.2.1 : ℝ) * (exp (-(a * (offspringMean u - 1) * life a x)) *
      (if s < life a x then 1 else 0)) ∂individualLaw u =
        exp (-(a * s)) ^ offspringMean u := by
  have h := integral_offspring_mul (summable_offspring hm)
    (fun y : I ↦ exp (-(a * (offspringMean u - 1) * (-log (y : ℝ) / a))) *
      (if s < -log (y : ℝ) / a then 1 else 0))
  change _ = offspringMean u * ∫ x, exp (-(a * (offspringMean u - 1) * life a x)) *
      (if s < life a x then 1 else 0) ∂individualLaw u at h
  rw [show (fun x : IndividualNoise ↦ (x.2.1 : ℝ) * (exp (-(a * (offspringMean u - 1) *
    life a x)) * (if s < life a x then 1 else 0))) = fun x ↦ (x.2.1 : ℝ) *
      (exp (-(a * (offspringMean u - 1) * (-log (x.1 : ℝ) / a))) *
        (if s < -log (x.1 : ℝ) / a then 1 else 0)) from rfl, h,
    integral_exp_life_lt u ha (by linarith) hs]
  have hm0 : offspringMean u - 1 + 1 = offspringMean u := by ring
  rw [hm0]
  field_simp

private lemma integral_offspring_le {a s : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) (hs : 0 ≤ s) :
    ∫ x, (x.2.1 : ℝ) * (if life a x ≤ s then 1 else 0) ∂individualLaw u =
      offspringMean u * (1 - exp (-(a * s))) := by
  have h := integral_offspring_mul (summable_offspring hm)
    (fun y : I ↦ if -log (y : ℝ) / a ≤ s then (1 : ℝ) else 0)
  change _ = offspringMean u * ∫ x, (if life a x ≤ s then 1 else 0) ∂individualLaw u at h
  rw [show (fun x : IndividualNoise ↦ (x.2.1 : ℝ) * (if life a x ≤ s then 1 else 0)) =
    fun x ↦ (x.2.1 : ℝ) * (if -log (x.1 : ℝ) / a ≤ s then 1 else 0) from rfl, h,
    integral_life_le u ha hs]

/-- The compensator `α e^{-λ y}` (for `t < y`) or `β e^{-λ t}` (for `y ≤ t`). -/
private noncomputable def zeta (lam α β t y : ℝ) : ℝ :=
  if t < y then α * exp (-(lam * y)) else β * exp (-(lam * t))

private lemma measurable_zeta (lam α β t : ℝ) : Measurable (zeta lam α β t) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) (by fun_prop)

/-- The martingale difference of an individual born at time `y` for the counting process with
characteristic `c₁ 1_{s ≥ 0} + c₂ 1_{L ≤ s}`, normalized at time `t`. -/
private noncomputable def eta (a lam α β c₁ c₂ t y : ℝ) (x : IndividualNoise) : ℝ :=
  exp (-(lam * t)) * (c₁ * (if 0 ≤ t - y then 1 else 0) +
    c₂ * (if life a x ≤ t - y then 1 else 0)) + zeta lam α β t y -
      (x.2.1 : ℝ) * zeta lam α β t (y + life a x)

private lemma measurable_eta (a lam α β c₁ c₂ t : ℝ) :
    Measurable (Function.uncurry (eta a lam α β c₁ c₂ t)) := by
  have hL : Measurable fun p : ℝ × IndividualNoise ↦ life a p.2 :=
    (measurable_life a).comp measurable_snd
  have h1 : Measurable fun p : ℝ × IndividualNoise ↦ if 0 ≤ t - p.1 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_le measurable_const (by fun_prop)) measurable_const
      measurable_const
  have h2 : Measurable fun p : ℝ × IndividualNoise ↦
      if life a p.2 ≤ t - p.1 then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_le hL (by fun_prop)) measurable_const measurable_const
  have h3 : Measurable fun p : ℝ × IndividualNoise ↦ zeta lam α β t p.1 :=
    (measurable_zeta lam α β t).comp measurable_fst
  have h4 : Measurable fun p : ℝ × IndividualNoise ↦ zeta lam α β t (p.1 + life a p.2) :=
    (measurable_zeta lam α β t).comp (measurable_fst.add hL)
  have h5 : Measurable fun p : ℝ × IndividualNoise ↦ (p.2.2.1 : ℝ) := by fun_prop
  exact ((measurable_const.mul ((measurable_const.mul h1).add (measurable_const.mul h2))).add
    h3).sub (h5.mul h4)

private lemma integral_eta {a α β c₁ c₂ t y : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) (hβ : β * (offspringMean u - 1) = c₁ + c₂)
    (hαβ : β * offspringMean u - α = c₂) :
    ∫ x, eta a (a * (offspringMean u - 1)) α β c₁ c₂ t y x ∂individualLaw u = 0 := by
  have hs := summable_offspring hm
  have hlam : 0 ≤ a * (offspringMean u - 1) := mul_nonneg ha.le (by linarith)
  have hexp1 : ∀ x, |exp (-(a * (offspringMean u - 1) * life a x))| ≤ 1 := fun x ↦ by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam (life_nonneg ha x)))
  have hmL := measurable_life a
  have hKexp : Integrable (fun x : IndividualNoise ↦ (x.2.1 : ℝ) *
      exp (-(a * (offspringMean u - 1) * life a x))) (individualLaw u) :=
    integrable_offspring_mul_bdd hs (by fun_prop) hexp1
  by_cases hty : t < y
  · have hpt : (fun x ↦ eta a (a * (offspringMean u - 1)) α β c₁ c₂ t y x) = fun x ↦
        α * exp (-(a * (offspringMean u - 1) * y)) - α * exp (-(a * (offspringMean u - 1) * y)) *
          ((x.2.1 : ℝ) * exp (-(a * (offspringMean u - 1) * life a x))) := by
      funext x
      have hL := life_nonneg ha x
      have h1 : ¬ (0 ≤ t - y) := by linarith
      have h2 : ¬ (life a x ≤ t - y) := by linarith
      have h3 : t < y + life a x := by linarith
      simp only [eta, zeta, hty, h3, h1, h2, ↓reduceIte, mul_zero, add_zero]
      rw [mul_add (a * (offspringMean u - 1)), neg_add, exp_add]
      ring
    rw [hpt, integral_sub (integrable_const _) (hKexp.const_mul _), integral_const,
      integral_const_mul, integral_offspring_exp ha hm]
    simp
  · have hyt : y ≤ t := le_of_not_gt hty
    have hs0 : 0 ≤ t - y := by linarith
    have hpt : (fun x ↦ eta a (a * (offspringMean u - 1)) α β c₁ c₂ t y x) = fun x ↦
        exp (-(a * (offspringMean u - 1) * t)) * (c₁ + β) +
          c₂ * exp (-(a * (offspringMean u - 1) * t)) * (if life a x ≤ t - y then 1 else 0) -
          α * exp (-(a * (offspringMean u - 1) * y)) * ((x.2.1 : ℝ) *
            (exp (-(a * (offspringMean u - 1) * life a x)) *
              (if t - y < life a x then 1 else 0))) -
          β * exp (-(a * (offspringMean u - 1) * t)) *
            ((x.2.1 : ℝ) * (if life a x ≤ t - y then 1 else 0)) := by
      funext x
      by_cases hL : life a x ≤ t - y
      · have h3 : ¬ t < y + life a x := by linarith
        have h4 : ¬ t - y < life a x := not_lt.2 hL
        simp only [eta, zeta, hs0, hL, h3, h4, hty, ↓reduceIte]
        ring
      · have h3 : t < y + life a x := by linarith
        have h4 : t - y < life a x := lt_of_not_ge hL
        simp only [eta, zeta, hs0, hL, h3, h4, hty, ↓reduceIte]
        rw [mul_add (a * (offspringMean u - 1)), neg_add, exp_add]
        ring
    have hind : Measurable fun x : IndividualNoise ↦ if life a x ≤ t - y then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_le hmL measurable_const) measurable_const measurable_const
    have hind' : Measurable fun x : IndividualNoise ↦ if t - y < life a x then (1 : ℝ) else 0 :=
      Measurable.ite (measurableSet_lt measurable_const hmL) measurable_const measurable_const
    have hbd : ∀ x, |(if life a x ≤ t - y then (1 : ℝ) else 0)| ≤ 1 := fun x ↦ by
      split_ifs <;> simp
    have hi1 : Integrable (fun x : IndividualNoise ↦ if life a x ≤ t - y then (1 : ℝ) else 0)
        (individualLaw u) :=
      (integrable_const (1 : ℝ)).mono hind.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by simpa using hbd x)
    have hi2 : Integrable (fun x : IndividualNoise ↦ (x.2.1 : ℝ) *
        (exp (-(a * (offspringMean u - 1) * life a x)) *
          (if t - y < life a x then 1 else 0))) (individualLaw u) :=
      integrable_offspring_mul_bdd hs
      ((by fun_prop : Measurable fun x ↦ exp (-(a * (offspringMean u - 1) * life a x))).mul
        hind') (fun x ↦ by
          rw [abs_mul]
          exact (mul_le_mul (hexp1 x) (by split_ifs <;> simp) (abs_nonneg _) zero_le_one).trans_eq
            (one_mul 1))
    have hi3 := integrable_offspring_mul_bdd hs hind hbd
    have hj0 : Integrable (fun x : IndividualNoise ↦
        exp (-(a * (offspringMean u - 1) * t)) * (c₁ + β) +
          c₂ * exp (-(a * (offspringMean u - 1) * t)) * (if life a x ≤ t - y then 1 else 0))
        (individualLaw u) := (integrable_const _).add (hi1.const_mul _)
    have hj1 : Integrable (fun x : IndividualNoise ↦
        exp (-(a * (offspringMean u - 1) * t)) * (c₁ + β) +
          c₂ * exp (-(a * (offspringMean u - 1) * t)) * (if life a x ≤ t - y then 1 else 0) -
          α * exp (-(a * (offspringMean u - 1) * y)) * ((x.2.1 : ℝ) *
            (exp (-(a * (offspringMean u - 1) * life a x)) *
              (if t - y < life a x then 1 else 0)))) (individualLaw u) :=
      hj0.sub (hi2.const_mul _)
    rw [hpt, integral_sub hj1 (hi3.const_mul _), integral_sub hj0 (hi2.const_mul _),
      integral_add (integrable_const _) (hi1.const_mul _), integral_const,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_life_le u ha hs0,
      integral_offspring_exp_lt ha hm hs0, integral_offspring_le ha hm hs0]
    have hkey : exp (-(a * (offspringMean u - 1) * y)) * exp (-(a * (t - y))) ^ offspringMean u =
        exp (-(a * (offspringMean u - 1) * t)) * exp (-(a * (t - y))) := by
      rw [← Real.exp_mul, ← exp_add, ← exp_add]
      congr 1
      ring
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [show α * exp (-(a * (offspringMean u - 1) * y)) * exp (-(a * (t - y))) ^ offspringMean u
      = α * (exp (-(a * (offspringMean u - 1) * y)) * exp (-(a * (t - y))) ^ offspringMean u)
        by ring, hkey]
    linear_combination (-exp (-(a * (offspringMean u - 1) * t))) * hβ +
      (exp (-(a * (offspringMean u - 1) * t)) * exp (-(a * (t - y)))) * hαβ

private lemma abs_zeta_le {lam α β t y : ℝ} :
    |zeta lam α β t y| ≤ (|α| + |β|) * exp (-(lam * max t y)) := by
  unfold zeta
  split_ifs with h
  · rw [max_eq_right h.le, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) (exp_pos _).le
  · rw [max_eq_left (le_of_not_gt h), abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (exp_pos _).le

private lemma sq_eta_le {a α β c₁ c₂ t y lam : ℝ} (ha : 0 < a) (hlam : 0 < lam)
    (x : IndividualNoise) :
    eta a lam α β c₁ c₂ t y x ^ 2 ≤ ((|c₁| + |c₂| + |α| + |β|) ^ 2 * exp (-(lam * t / 2))) *
      (1 + (x.2.1 : ℝ)) ^ 2 * exp (-(3 / 2 * lam * y)) := by
  set C := |c₁| + |c₂| + |α| + |β|
  set E := exp (-(lam * max t y))
  have hL := life_nonneg ha x
  have hK : (0 : ℝ) ≤ x.2.1 := Nat.cast_nonneg _
  have hE : 0 < E := exp_pos _
  have h1 : |exp (-(lam * t)) * (c₁ * (if 0 ≤ t - y then 1 else 0) +
      c₂ * (if life a x ≤ t - y then 1 else 0))| ≤ (|c₁| + |c₂|) * E := by
    by_cases hty : y ≤ t
    · have hmax : max t y = t := max_eq_left hty
      rw [abs_mul, abs_of_pos (exp_pos _), mul_comm]
      simp only [E, hmax]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ?_ ?_))
        (exp_pos _).le
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> simp)
      · rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (by split_ifs <;> simp)
    · have h0 : ¬ (0 ≤ t - y) := by linarith
      have h0' : ¬ (life a x ≤ t - y) := by linarith
      simp only [h0, h0', ↓reduceIte, mul_zero, add_zero, abs_zero]
      positivity
  have h2 : |zeta lam α β t y| ≤ (|α| + |β|) * E := abs_zeta_le
  have h3 : |zeta lam α β t (y + life a x)| ≤ (|α| + |β|) * E := by
    refine abs_zeta_le.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
    have : max t y ≤ max t (y + life a x) := max_le_max le_rfl (by linarith)
    nlinarith
  have habs : |eta a lam α β c₁ c₂ t y x| ≤ C * (1 + (x.2.1 : ℝ)) * E := by
    unfold eta
    calc _ ≤ |exp (-(lam * t)) * (c₁ * (if 0 ≤ t - y then 1 else 0) +
          c₂ * (if life a x ≤ t - y then 1 else 0))| + |zeta lam α β t y| +
            (x.2.1 : ℝ) * |zeta lam α β t (y + life a x)| := by
          refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
          rw [abs_mul, abs_of_nonneg hK]
      _ ≤ (|c₁| + |c₂|) * E + (|α| + |β|) * E + (x.2.1 : ℝ) * ((|α| + |β|) * E) :=
          add_le_add (add_le_add h1 h2) (mul_le_mul_of_nonneg_left h3 hK)
      _ ≤ C * (1 + (x.2.1 : ℝ)) * E := by
          simp only [C]
          nlinarith [abs_nonneg c₁, abs_nonneg c₂, mul_nonneg hK hE.le,
            mul_nonneg (mul_nonneg hK hE.le) (add_nonneg (abs_nonneg c₁) (abs_nonneg c₂))]
  have hE2 : E ^ 2 ≤ exp (-(lam * t / 2)) * exp (-(3 / 2 * lam * y)) := by
    rw [← exp_add, sq, ← exp_add]
    refine exp_le_exp.2 ?_
    rcases le_total t y with h | h
    · simp only [max_eq_right h]
      nlinarith
    · simp only [max_eq_left h]
      nlinarith
  calc eta a lam α β c₁ c₂ t y x ^ 2 = |eta a lam α β c₁ c₂ t y x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * (1 + (x.2.1 : ℝ)) * E) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    _ = C ^ 2 * (1 + (x.2.1 : ℝ)) ^ 2 * E ^ 2 := by ring
    _ ≤ C ^ 2 * (1 + (x.2.1 : ℝ)) ^ 2 * (exp (-(lam * t / 2)) * exp (-(3 / 2 * lam * y))) :=
        mul_le_mul_of_nonneg_left hE2 (by positivity)
    _ = _ := by ring

/-- The increment `e^{-λ y} (K e^{-λ L} - 1)` of the generation martingale. -/
private noncomputable def hW (a lam y : ℝ) (x : IndividualNoise) : ℝ :=
  exp (-(lam * y)) * ((x.2.1 : ℝ) * exp (-(lam * life a x)) - 1)

private lemma measurable_hW (a lam : ℝ) : Measurable (Function.uncurry (hW a lam)) := by
  have hL : Measurable fun p : ℝ × IndividualNoise ↦ life a p.2 :=
    (measurable_life a).comp measurable_snd
  have h1 : Measurable fun p : ℝ × IndividualNoise ↦ exp (-(lam * p.1)) := by fun_prop
  have h2 : Measurable fun p : ℝ × IndividualNoise ↦ (p.2.2.1 : ℝ) := by fun_prop
  exact h1.mul ((h2.mul (Real.measurable_exp.comp (hL.const_mul lam).neg)).sub measurable_const)

private lemma integral_hW {a y : ℝ} {u : PMF ℕ} (ha : 0 < a) (hm : 1 < offspringMean u) :
    ∫ x, hW a (a * (offspringMean u - 1)) y x ∂individualLaw u = 0 := by
  have hs := summable_offspring hm
  have hlam : 0 ≤ a * (offspringMean u - 1) := mul_nonneg ha.le (by linarith)
  have hKexp : Integrable (fun x : IndividualNoise ↦ (x.2.1 : ℝ) *
      exp (-(a * (offspringMean u - 1) * life a x))) (individualLaw u) :=
    integrable_offspring_mul_bdd hs (by have := measurable_life a; fun_prop) fun x ↦ by
      rw [abs_of_pos (exp_pos _)]
      exact exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam (life_nonneg ha x)))
  unfold hW
  rw [integral_const_mul, integral_sub hKexp (integrable_const _), integral_offspring_exp ha hm]
  simp

private lemma sq_hW_le {a lam y : ℝ} (ha : 0 < a) (hlam : 0 < lam) (hy : 0 ≤ y)
    (x : IndividualNoise) :
    hW a lam y x ^ 2 ≤ 1 * (1 + (x.2.1 : ℝ)) ^ 2 * exp (-(3 / 2 * lam * y)) := by
  have hK : (0 : ℝ) ≤ x.2.1 := Nat.cast_nonneg _
  have he : exp (-(lam * life a x)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hlam.le (life_nonneg ha x)))
  have he0 := exp_pos (-(lam * life a x))
  have hb : |(x.2.1 : ℝ) * exp (-(lam * life a x)) - 1| ≤ 1 + x.2.1 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hy2 : exp (-(lam * y)) ^ 2 ≤ exp (-(3 / 2 * lam * y)) := by
    rw [sq, ← exp_add]
    exact exp_le_exp.2 (by nlinarith)
  unfold hW
  rw [mul_pow, one_mul, mul_comm]
  refine mul_le_mul ?_ hy2 (by positivity) (by positivity)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hb 2

/-! ### Sums over the generations of born individuals -/

private def bornBelow (ω : Noise) (N : ℕ) : Finset Individual :=
  (Finset.range N).biUnion (bornGen ω)

private def boxBelow (M N : ℕ) : Finset Individual :=
  (Finset.range N).biUnion (boxGen M)

private lemma mem_bornBelow {ω : Noise} {N : ℕ} {c : Individual} :
    c ∈ bornBelow ω N ↔ c.length < N ∧ IsBorn ω c := by
  simp only [bornBelow, Finset.mem_biUnion, Finset.mem_range, mem_bornGen]
  constructor
  · rintro ⟨n, hn, rfl, hb⟩
    exact ⟨hn, hb⟩
  · rintro ⟨hn, hb⟩
    exact ⟨c.length, hn, rfl, hb⟩

private lemma mem_boxBelow {M N : ℕ} {c : Individual} :
    c ∈ boxBelow M N ↔ c.length < N ∧ ∀ k ∈ c, k < M := by
  simp only [boxBelow, Finset.mem_biUnion, Finset.mem_range, mem_boxGen]
  constructor
  · rintro ⟨n, hn, rfl, hb⟩
    exact ⟨hn, hb⟩
  · rintro ⟨hn, hb⟩
    exact ⟨c.length, hn, rfl, hb⟩

private lemma sum_bornBelow (ω : Noise) (N : ℕ) (F : Individual → ℝ) :
    ∑ c ∈ bornBelow ω N, F c = ∑ n ∈ Finset.range N, ∑ c ∈ bornGen ω n, F c := by
  refine Finset.sum_biUnion fun n _ n' _ hnn' ↦ Finset.disjoint_left.2 fun c hc hc' ↦ ?_
  exact hnn' ((mem_bornGen.1 hc).1.symm.trans (mem_bornGen.1 hc').1)

private lemma sum_boxGen_eventually (ω : Noise) (n : ℕ) (F : Individual → ℝ) :
    ∀ᶠ M in atTop, ∑ c ∈ boxGen M n, (if IsBorn ω c then F c else 0) =
      ∑ c ∈ bornGen ω n, F c := by
  obtain ⟨M₀, hM₀⟩ := exists_bound_mem (F := bornGen ω n)
  filter_upwards [eventually_ge_atTop M₀] with M hM
  have hsub : bornGen ω n ⊆ boxGen M n := fun c hc ↦
    mem_boxGen.2 ⟨(mem_bornGen.1 hc).1, hM₀ M hM c hc⟩
  rw [← Finset.inter_eq_right.2 hsub, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hiff : IsBorn ω c ↔ c ∈ bornGen ω n := by
    rw [mem_bornGen]
    exact ⟨fun h ↦ ⟨(mem_boxGen.1 hc).1, h⟩, fun h ↦ h.2⟩
  simp only [hiff]

private lemma sum_boxBelow_eventually (ω : Noise) (N : ℕ) (F : Individual → ℝ) :
    ∀ᶠ M in atTop, ∑ c ∈ boxBelow M N, (if IsBorn ω c then F c else 0) =
      ∑ c ∈ bornBelow ω N, F c := by
  obtain ⟨M₀, hM₀⟩ := exists_bound_mem (F := bornBelow ω N)
  filter_upwards [eventually_ge_atTop M₀] with M hM
  have hsub : bornBelow ω N ⊆ boxBelow M N := fun c hc ↦
    mem_boxBelow.2 ⟨(mem_bornBelow.1 hc).1, hM₀ M hM c hc⟩
  rw [← Finset.inter_eq_right.2 hsub, ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  have hiff : IsBorn ω c ↔ c ∈ bornBelow ω N := by
    rw [mem_bornBelow]
    exact ⟨fun h ↦ ⟨(mem_boxBelow.1 hc).1, h⟩, fun h ↦ h.2⟩
  simp only [hiff]

private lemma measurable_sum_bornGen (n : ℕ) {F : Individual → Noise → ℝ}
    (hF : ∀ c, Measurable (F c)) : Measurable fun ω ↦ ∑ c ∈ bornGen ω n, F c ω :=
  measurable_of_tendsto_metrizable
    (f := fun M ω ↦ ∑ c ∈ boxGen M n, if IsBorn ω c then F c ω else 0)
    (fun _ ↦ Finset.measurable_sum _ fun c _ ↦
      Measurable.ite (measurableSet_isBorn c) (hF c) measurable_const)
    (tendsto_pi_nhds.2 fun ω ↦ tendsto_const_nhds.congr'
      ((sum_boxGen_eventually ω n fun c ↦ F c ω).mono fun _ hM ↦ hM.symm))

private lemma measurable_sum_bornBelow (N : ℕ) {F : Individual → Noise → ℝ}
    (hF : ∀ c, Measurable (F c)) : Measurable fun ω ↦ ∑ c ∈ bornBelow ω N, F c ω :=
  measurable_of_tendsto_metrizable
    (f := fun M ω ↦ ∑ c ∈ boxBelow M N, if IsBorn ω c then F c ω else 0)
    (fun _ ↦ Finset.measurable_sum _ fun c _ ↦
      Measurable.ite (measurableSet_isBorn c) (hF c) measurable_const)
    (tendsto_pi_nhds.2 fun ω ↦ tendsto_const_nhds.congr'
      ((sum_boxBelow_eventually ω N fun c ↦ F c ω).mono fun _ hM ↦ hM.symm))

private lemma sum_bornGen_succ (a : ℝ) (ω : Noise) (n : ℕ) (g : ℝ → ℝ) :
    ∑ c ∈ bornGen ω (n + 1), g (birthTime a ω c) =
      ∑ c ∈ bornGen ω n, (offspring ω c : ℝ) * g (birthTime a ω c + lifetime a ω c) := by
  rw [bornGen, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_image (fun k _ k' _ h ↦ (List.cons_eq_cons.1 h).1)]
    simp only [birthTime, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro c _ c' _ hcc'
    refine Finset.disjoint_left.2 fun d hd hd' ↦ ?_
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨k', _, hk'⟩ := Finset.mem_image.1 hd'
    exact hcc' (List.cons_eq_cons.1 hk').2.symm

private lemma ncard_eq_sum_bornBelow (ω : Noise) (N : ℕ) (P : Individual → Prop)
    [DecidablePred P] (hP : ∀ c, IsBorn ω c → P c → c.length < N) :
    ({c | IsBorn ω c ∧ P c}.ncard : ℝ) = ∑ c ∈ bornBelow ω N, if P c then 1 else 0 := by
  have hset : {c | IsBorn ω c ∧ P c} = ↑((bornBelow ω N).filter P) := by
    ext c
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, mem_bornBelow]
    exact ⟨fun h ↦ ⟨⟨hP c h.1 h.2, h.1⟩, h.2⟩, fun h ↦ ⟨h.1.2, h.2⟩⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_filter]
  push_cast
  rfl

/-! ### The generation martingale -/

private lemma lintegral_sq_le_of_tendsto {μ : Measure Noise} {X : ℕ → Noise → ℝ} {Y : Noise → ℝ}
    (hX : ∀ M, Measurable (X M)) (hlim : ∀ᵐ ω ∂μ, Tendsto (fun M ↦ X M ω) atTop (𝓝 (Y ω)))
    {B : ℝ≥0∞} (hB : ∀ M, ∫⁻ ω, ENNReal.ofReal (X M ω ^ 2) ∂μ ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂μ ≤ B := by
  calc ∫⁻ ω, ENNReal.ofReal (Y ω ^ 2) ∂μ
      = ∫⁻ ω, liminf (fun M ↦ ENNReal.ofReal (X M ω ^ 2)) atTop ∂μ := by
        refine lintegral_congr_ae (hlim.mono fun ω h ↦ ?_)
        exact (((ENNReal.continuous_ofReal.tendsto _).comp (h.pow 2)).liminf_eq).symm
    _ ≤ liminf (fun M ↦ ∫⁻ ω, ENNReal.ofReal (X M ω ^ 2) ∂μ) atTop :=
        lintegral_liminf_le fun M ↦ ENNReal.measurable_ofReal.comp ((hX M).pow_const 2)
    _ ≤ B := liminf_le_of_frequently_le' (Frequently.of_forall hB)

private lemma tsum_gen_eq_sum_bornGen {ω : Noise} {f : Individual → ℝ≥0∞}
    (hf : ∀ c, ¬ IsBorn ω c → f c = 0) (n : ℕ) :
    ∑' c : {c : Individual // c.length = n}, f c = ∑ c ∈ bornGen ω n, f c := by
  change ∑' c : ({c : Individual | c.length = n} : Set Individual), f c = _
  rw [tsum_subtype {c : Individual | c.length = n} f, tsum_eq_sum (s := bornGen ω n)]
  · refine Finset.sum_congr rfl fun c hc ↦ ?_
    exact Set.indicator_of_mem (show c ∈ {c : Individual | c.length = n} from
      (mem_bornGen.1 hc).1) f
  · intro c hc
    by_cases hl : c.length = n
    · rw [Set.indicator_of_mem (show c ∈ {c : Individual | c.length = n} from hl)]
      exact hf c fun hb ↦ hc (mem_bornGen.2 ⟨hl, hb⟩)
    · exact Set.indicator_of_notMem (show c ∉ {c : Individual | c.length = n} from hl) f

private lemma sum_le_tsum_gen {S : Finset Individual} {n : ℕ} (hS : ∀ c ∈ S, c.length = n)
    (f : Individual → ℝ≥0∞) :
    ∑ c ∈ S, f c ≤ ∑' c : {c : Individual // c.length = n}, f c := by
  rw [← Finset.sum_subtype_of_mem f hS]
  exact sum_le_tsum _

/-- The generation martingale `W_n = ∑_{|c| = n, c born} e^{-λ σ_c}`. -/
private noncomputable def genW (a lam : ℝ) (n : ℕ) (ω : Noise) : ℝ :=
  ∑ c ∈ bornGen ω n, exp (-(lam * birthTime a ω c))

private lemma genW_zero (a lam : ℝ) (ω : Noise) : genW a lam 0 ω = 1 := by
  simp [genW, bornGen, birthTime]

private lemma genW_nonneg (a lam : ℝ) (n : ℕ) (ω : Noise) : 0 ≤ genW a lam n ω :=
  Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le

private lemma measurable_genW (a lam : ℝ) (n : ℕ) : Measurable (genW a lam n) :=
  measurable_sum_bornGen n fun c ↦ (measurable_birthTime a c).const_mul lam |>.neg.exp

private lemma genW_succ_sub (a lam : ℝ) (n : ℕ) (ω : Noise) :
    genW a lam (n + 1) ω - genW a lam n ω =
      ∑ c ∈ bornGen ω n, hW a lam (birthTime a ω c) (ω c) := by
  rw [genW, genW, sum_bornGen_succ a ω n (fun y ↦ exp (-(lam * y))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [hW, offspring, lifetime, life]
  rw [mul_add, neg_add, exp_add]
  ring

private lemma sum_bornGen_eq_sum_term (a : ℝ) (h : ℝ → IndividualNoise → ℝ) (ω : Noise)
    (n : ℕ) : ∀ᶠ M in atTop, ∑ c ∈ boxGen M n, term a h c ω =
      ∑ c ∈ bornGen ω n, h (birthTime a ω c) (ω c) :=
  sum_boxGen_eventually ω n fun c ↦ h (birthTime a ω c) (ω c)

private lemma sum_bornBelow_eq_sum_term (a : ℝ) (h : ℝ → IndividualNoise → ℝ) (ω : Noise)
    (N : ℕ) : ∀ᶠ M in atTop, ∑ c ∈ boxBelow M N, term a h c ω =
      ∑ c ∈ bornBelow ω N, h (birthTime a ω c) (ω c) :=
  sum_boxBelow_eventually ω N fun c ↦ h (birthTime a ω c) (ω c)

/-- The second moment `E (1 + K)²` of one individual's offspring number. -/
private noncomputable def momentTwo (u : PMF ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((1 + (x.2.1 : ℝ)) ^ 2) ∂individualLaw u

private lemma momentTwo_ne_top {u : PMF ℕ}
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) : momentTwo u ≠ ⊤ :=
  (integrable_sq_offspring h3).lintegral_lt_top.ne

/-- The ratio `m / (3 (m - 1) / 2 + 1) < 1` of the generation moments with discount `3 λ / 2`. -/
private noncomputable def ratio (u : PMF ℕ) : ℝ :=
  offspringMean u / (3 / 2 * (offspringMean u - 1) + 1)

private lemma ratio_pos {u : PMF ℕ} (hm : 1 < offspringMean u) : 0 < ratio u :=
  div_pos (by linarith) (by linarith)

private lemma ratio_lt_one {u : PMF ℕ} (hm : 1 < offspringMean u) : ratio u < 1 :=
  (div_lt_one (by linarith)).2 (by linarith)

private lemma sum_lintegral_birthWeight_le {a : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) {S : Finset Individual} {n : ℕ} (hS : ∀ c ∈ S, c.length = n) :
    ∑ c ∈ S, ∫⁻ ω, birthWeight (wt a (3 / 2 * (offspringMean u - 1))) ω c ∂noiseLaw u ≤
      ENNReal.ofReal (ratio u) ^ n := by
  refine (sum_le_tsum_gen hS _).trans_eq ?_
  rw [tsum_gen_lintegral_birthWeight (measurable_wt _ _) u n,
    lintegral_offspring_wt ha (summable_offspring hm) (by nlinarith), ratio]

private lemma tsum_lintegral_birthWeight_eq {a : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) :
    ∑' c : Individual, ∫⁻ ω, birthWeight (wt a (3 / 2 * (offspringMean u - 1))) ω c
      ∂noiseLaw u = (1 - ENNReal.ofReal (ratio u))⁻¹ := by
  rw [tsum_lintegral_birthWeight (measurable_wt _ _) u,
    lintegral_offspring_wt ha (summable_offspring hm) (by nlinarith), ← ratio,
    ENNReal.tsum_geometric]

private lemma lintegral_sq_dW_le {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hm : 1 < offspringMean u)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal ((genW a (a * (offspringMean u - 1)) (n + 1) ω -
      genW a (a * (offspringMean u - 1)) n ω) ^ 2) ∂noiseLaw u ≤
        momentTwo u * ENNReal.ofReal (ratio u) ^ n := by
  have hlam : 0 < a * (offspringMean u - 1) := mul_pos ha (by linarith)
  have hr : 0 ≤ 3 / 2 * (offspringMean u - 1) := by nlinarith
  refine lintegral_sq_le_of_tendsto
    (X := fun M ω ↦ ∑ c ∈ boxGen M n, term a (hW a (a * (offspringMean u - 1))) c ω)
    (fun M ↦ Finset.measurable_sum _ fun c _ ↦ measurable_term a (measurable_hW _ _) c)
    (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr' ?_) fun M ↦ ?_
  · filter_upwards [sum_bornGen_eq_sum_term a (hW a (a * (offspringMean u - 1))) ω n] with M hM
    rw [hM, genW_succ_sub]
  · refine (lintegral_sq_sum_term_le (D := 1) ha hr h3 (measurable_hW _ _)
      (fun y _ ↦ integral_hW ha hm) (fun y hy x ↦ ?_) (boxGen M n)).trans ?_
    · have := sq_hW_le ha hlam hy x
      convert this using 3
      ring
    · rw [ENNReal.ofReal_one, one_mul, momentTwo]
      exact mul_le_mul_right (sum_lintegral_birthWeight_le ha hm
        fun c hc ↦ (mem_boxGen.1 hc).1) _

private lemma abs_le_sq_div_add {x δ : ℝ} (hδ : 0 < δ) : |x| ≤ x ^ 2 / δ + δ := by
  rcases le_or_gt |x| δ with h | h
  · exact h.trans (le_add_of_nonneg_left (by positivity))
  · have : |x| ≤ x ^ 2 / δ := by
      rw [le_div_iff₀ hδ, ← sq_abs]
      nlinarith [abs_nonneg x]
    linarith

private lemma lintegral_abs_dW_le {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hm : 1 < offspringMean u)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal |genW a (a * (offspringMean u - 1)) (n + 1) ω -
      genW a (a * (offspringMean u - 1)) n ω| ∂noiseLaw u ≤
        (momentTwo u + 1) * ENNReal.ofReal (√(ratio u)) ^ n := by
  set q := ratio u
  set δ := √q ^ n
  have hq := ratio_pos hm
  have hδ : 0 < δ := pow_pos (Real.sqrt_pos.2 hq) n
  have hmeas : Measurable fun ω ↦ genW a (a * (offspringMean u - 1)) (n + 1) ω -
      genW a (a * (offspringMean u - 1)) n ω :=
    (measurable_genW _ _ _).sub (measurable_genW _ _ _)
  calc ∫⁻ ω, ENNReal.ofReal |genW a (a * (offspringMean u - 1)) (n + 1) ω -
        genW a (a * (offspringMean u - 1)) n ω| ∂noiseLaw u
      ≤ ∫⁻ ω, (ENNReal.ofReal (1 / δ) * ENNReal.ofReal ((genW a (a * (offspringMean u - 1))
          (n + 1) ω - genW a (a * (offspringMean u - 1)) n ω) ^ 2) + ENNReal.ofReal δ)
          ∂noiseLaw u := by
        refine lintegral_mono fun ω ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hδ.le]
        refine ENNReal.ofReal_le_ofReal ((abs_le_sq_div_add hδ).trans_eq ?_)
        ring
    _ = ENNReal.ofReal (1 / δ) * ∫⁻ ω, ENNReal.ofReal ((genW a (a * (offspringMean u - 1))
          (n + 1) ω - genW a (a * (offspringMean u - 1)) n ω) ^ 2) ∂noiseLaw u +
            ENNReal.ofReal δ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _
          (f := fun ω ↦ ENNReal.ofReal ((genW a (a * (offspringMean u - 1)) (n + 1) ω -
            genW a (a * (offspringMean u - 1)) n ω) ^ 2))
          (ENNReal.measurable_ofReal.comp (hmeas.pow_const 2))]
        simp
    _ ≤ ENNReal.ofReal (1 / δ) * (momentTwo u * ENNReal.ofReal q ^ n) + ENNReal.ofReal δ := by
        gcongr
        exact lintegral_sq_dW_le ha hm h3 n
    _ = (momentTwo u + 1) * ENNReal.ofReal (√q) ^ n := by
        have hqn : ENNReal.ofReal (1 / δ) * ENNReal.ofReal q ^ n = ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_pow hq.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have : q ^ n = δ ^ 2 := by
            calc q ^ n = (√q ^ 2) ^ n := by rw [Real.sq_sqrt hq.le]
              _ = (√q ^ n) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
          rw [this]
          field_simp
        rw [ENNReal.ofReal_pow (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
        calc ENNReal.ofReal (1 / δ) * (momentTwo u * ENNReal.ofReal q ^ n) + ENNReal.ofReal δ
            = momentTwo u * (ENNReal.ofReal (1 / δ) * ENNReal.ofReal q ^ n) +
              ENNReal.ofReal δ := by ring
          _ = _ := by rw [hqn]; ring

private lemma tsum_lintegral_abs_dW_ne_top {a : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ∑' n, ∫⁻ ω, ENNReal.ofReal |genW a (a * (offspringMean u - 1)) (n + 1) ω -
      genW a (a * (offspringMean u - 1)) n ω| ∂noiseLaw u ≠ ⊤ := by
  have hs1 : ENNReal.ofReal (√(ratio u)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact ratio_lt_one hm)
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum fun n ↦ lintegral_abs_dW_le ha hm h3 n)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (by simpa using momentTwo_ne_top h3)
    (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hs1).ne')

/-- The limit `W_∞ = liminf_n W_n` of the generation martingale. -/
private noncomputable def genWinf (a lam : ℝ) (ω : Noise) : ℝ :=
  liminf (fun n ↦ genW a lam n ω) atTop

private lemma measurable_genWinf (a lam : ℝ) : Measurable (genWinf a lam) :=
  Measurable.liminf fun n ↦ measurable_genW a lam n

private lemma ae_tendsto_genW {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hm : 1 < offspringMean u)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ∀ᵐ ω ∂noiseLaw u,
      Tendsto (fun n ↦ genW a (a * (offspringMean u - 1)) n ω) atTop
          (𝓝 (genWinf a (a * (offspringMean u - 1)) ω)) ∧
        ∀ n, ENNReal.ofReal |genW a (a * (offspringMean u - 1)) n ω -
          genWinf a (a * (offspringMean u - 1)) ω| ≤
            ∑' k, ENNReal.ofReal |genW a (a * (offspringMean u - 1)) (k + n + 1) ω -
              genW a (a * (offspringMean u - 1)) (k + n) ω| := by
  set lam := a * (offspringMean u - 1)
  set d : ℕ → Noise → ℝ := fun n ω ↦ genW a lam (n + 1) ω - genW a lam n ω
  have hdm : ∀ n, Measurable (d n) := fun n ↦ (measurable_genW _ _ _).sub (measurable_genW _ _ _)
  have hG : Measurable fun ω ↦ ∑' n, ENNReal.ofReal |d n ω| :=
    Measurable.tsum fun n ↦ ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hdm n))
  have hfin : ∫⁻ ω, ∑' n, ENNReal.ofReal |d n ω| ∂noiseLaw u ≠ ⊤ := by
    rw [lintegral_tsum (f := fun n ω ↦ ENNReal.ofReal |d n ω|) fun n ↦
      (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hdm n))).aemeasurable]
    exact tsum_lintegral_abs_dW_ne_top ha hm h3
  filter_upwards [ae_lt_top hG hfin] with ω hω
  have hsa : Summable fun n ↦ |d n ω| := by
    have := ENNReal.summable_toReal hω.ne
    simpa [ENNReal.toReal_ofReal (abs_nonneg _)] using this
  have hs : Summable fun n ↦ d n ω := hsa.of_abs
  have hW : ∀ n, genW a lam n ω = 1 + ∑ i ∈ Finset.range n, d i ω := fun n ↦ by
    rw [Finset.sum_range_sub (fun i ↦ genW a lam i ω), genW_zero]
    ring
  have hlim : Tendsto (fun n ↦ genW a lam n ω) atTop (𝓝 (1 + ∑' n, d n ω)) := by
    simp_rw [hW]
    exact tendsto_const_nhds.add hs.hasSum.tendsto_sum_nat
  have hinf : genWinf a lam ω = 1 + ∑' n, d n ω := hlim.liminf_eq
  refine ⟨hinf ▸ hlim, fun n ↦ ?_⟩
  have htail : genWinf a lam ω - genW a lam n ω = ∑' k, d (k + n) ω := by
    rw [hinf, hW, (hasSum_nat_add_iff' n).2 hs.hasSum |>.tsum_eq]
    ring
  have hsa' : Summable fun k ↦ |d (k + n) ω| := (summable_nat_add_iff n).2 hsa
  rw [abs_sub_comm, htail, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) hsa']
  refine ENNReal.ofReal_le_ofReal ?_
  have := norm_tsum_le_tsum_norm (f := fun k ↦ d (k + n) ω) (by simpa using hsa')
  simpa only [Real.norm_eq_abs] using this

private lemma lintegral_genW {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hm : 1 < offspringMean u)
    (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (genW a (a * (offspringMean u - 1)) n ω) ∂noiseLaw u = 1 := by
  have hpt : ∀ ω, ENNReal.ofReal (genW a (a * (offspringMean u - 1)) n ω) =
      ∑' c : {c : Individual // c.length = n},
        birthWeight (wt a (offspringMean u - 1)) ω c := fun ω ↦ by
    rw [tsum_gen_eq_sum_bornGen (ω := ω) (fun c hc ↦ by simp [birthWeight_wt, hc]), genW,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ (exp_pos _).le]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    simp [birthWeight_wt, (mem_bornGen.1 hc).2]
  simp_rw [hpt]
  rw [lintegral_tsum fun c ↦ (measurable_birthWeight (measurable_wt _ _) _).aemeasurable,
    tsum_gen_lintegral_birthWeight (measurable_wt _ _) u n,
    lintegral_offspring_wt ha (summable_offspring hm) (by linarith)]
  rw [show offspringMean u - 1 + 1 = offspringMean u by ring, div_self (by linarith)]
  simp

private lemma not_ae_genWinf_eq_zero {a : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ¬ ∀ᵐ ω ∂noiseLaw u, genWinf a (a * (offspringMean u - 1)) ω = 0 := by
  intro h0
  set lam := a * (offspringMean u - 1)
  set f : ℕ → ℝ≥0∞ := fun k ↦ ∫⁻ ω, ENNReal.ofReal |genW a lam (k + 1) ω - genW a lam k ω|
    ∂noiseLaw u
  have htend := ENNReal.tendsto_sum_nat_add f (tsum_lintegral_abs_dW_ne_top ha hm h3)
  obtain ⟨n, hn⟩ := (htend.eventually_lt_const zero_lt_one).exists
  refine (lt_irrefl (1 : ℝ≥0∞)) (lt_of_le_of_lt ?_ hn)
  rw [← lintegral_genW ha hm n]
  calc ∫⁻ ω, ENNReal.ofReal (genW a lam n ω) ∂noiseLaw u
      ≤ ∫⁻ ω, ∑' k, ENNReal.ofReal |genW a lam (k + n + 1) ω - genW a lam (k + n) ω|
          ∂noiseLaw u := by
        refine lintegral_mono_ae ?_
        filter_upwards [h0, ae_tendsto_genW ha hm h3] with ω hω hω'
        have := hω'.2 n
        rw [hω, sub_zero, abs_of_nonneg (genW_nonneg _ _ _ _)] at this
        exact this
    _ = ∑' k, f (k + n) := by
        rw [lintegral_tsum (f := fun k ω ↦ ENNReal.ofReal |genW a lam (k + n + 1) ω -
          genW a lam (k + n) ω|) fun k ↦ (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp
              ((measurable_genW _ _ _).sub (measurable_genW _ _ _)))).aemeasurable]

/-! ### The normalized counting processes -/

/-- The number of individuals born by time `t`. -/
private noncomputable def bornCount (a : ℝ) (ω : Noise) (t : ℝ) : ℕ :=
  {c | IsBorn ω c ∧ birthTime a ω c ≤ t}.ncard

/-- The number of individuals dead by time `t`. -/
private noncomputable def deadCount (a : ℝ) (ω : Noise) (t : ℝ) : ℕ :=
  {c | IsBorn ω c ∧ birthTime a ω c + lifetime a ω c ≤ t}.ncard

/-- The partial martingale sum over the generations below `N`. -/
private noncomputable def partialSum (a lam α β c₁ c₂ t : ℝ) (N : ℕ) (ω : Noise) : ℝ :=
  ∑ c ∈ bornBelow ω N, eta a lam α β c₁ c₂ t (birthTime a ω c) (ω c)

private lemma partialSum_eq (a lam α β c₁ c₂ t : ℝ) (N : ℕ) (ω : Noise) :
    partialSum a lam α β c₁ c₂ t N ω = exp (-(lam * t)) * ∑ c ∈ bornBelow ω N,
        (c₁ * (if 0 ≤ t - birthTime a ω c then 1 else 0) +
          c₂ * (if lifetime a ω c ≤ t - birthTime a ω c then 1 else 0)) -
      ∑ c ∈ bornGen ω N, zeta lam α β t (birthTime a ω c) + zeta lam α β t 0 := by
  induction N with
  | zero => simp [partialSum, bornBelow, bornGen, birthTime]
  | succ N ih =>
    have hsplit : ∀ F : Individual → ℝ, ∑ c ∈ bornBelow ω (N + 1), F c =
        ∑ c ∈ bornBelow ω N, F c + ∑ c ∈ bornGen ω N, F c := fun F ↦ by
      rw [sum_bornBelow, sum_bornBelow, Finset.sum_range_succ]
    have key : ∑ c ∈ bornGen ω N, eta a lam α β c₁ c₂ t (birthTime a ω c) (ω c) =
        exp (-(lam * t)) * ∑ c ∈ bornGen ω N,
          (c₁ * (if 0 ≤ t - birthTime a ω c then 1 else 0) +
            c₂ * (if lifetime a ω c ≤ t - birthTime a ω c then 1 else 0)) +
        ∑ c ∈ bornGen ω N, zeta lam α β t (birthTime a ω c) -
        ∑ c ∈ bornGen ω N, (offspring ω c : ℝ) *
          zeta lam α β t (birthTime a ω c + lifetime a ω c) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ ↦ rfl
    rw [partialSum, hsplit, ← partialSum, ih, key, hsplit,
      sum_bornGen_succ a ω N (zeta lam α β t)]
    ring

private lemma exists_length_bound {a t : ℝ} {ω : Noise}
    (hfin : {c | IsBorn ω c ∧ birthTime a ω c ≤ t}.Finite) :
    ∃ N₀ : ℕ, ∀ c, IsBorn ω c → birthTime a ω c ≤ t → c.length < N₀ := by
  refine ⟨hfin.toFinset.sup List.length + 1, fun c hb ht ↦ ?_⟩
  have := Finset.le_sup (f := List.length) (hfin.mem_toFinset.2 ⟨hb, ht⟩)
  omega

private lemma tendsto_partialSum {a lam α β c₁ c₂ t : ℝ} (ha : 0 < a) {ω : Noise}
    (hfin : {c | IsBorn ω c ∧ birthTime a ω c ≤ t}.Finite) {w : ℝ}
    (hW : Tendsto (fun n ↦ genW a lam n ω) atTop (𝓝 w)) :
    Tendsto (fun N ↦ partialSum a lam α β c₁ c₂ t N ω) atTop
      (𝓝 (exp (-(lam * t)) * (c₁ * bornCount a ω t + c₂ * deadCount a ω t) - α * w +
        zeta lam α β t 0)) := by
  obtain ⟨N₀, hN₀⟩ := exists_length_bound hfin
  refine Tendsto.congr' ?_ (((tendsto_const_nhds (x := exp (-(lam * t)) *
    (c₁ * bornCount a ω t + c₂ * deadCount a ω t))).sub (hW.const_mul α)).add
      (tendsto_const_nhds (x := zeta lam α β t 0)))
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [partialSum_eq]
  have hA : (bornCount a ω t : ℝ) = ∑ c ∈ bornBelow ω N,
      (if 0 ≤ t - birthTime a ω c then 1 else 0) := by
    rw [bornCount, ncard_eq_sum_bornBelow ω N (fun c ↦ birthTime a ω c ≤ t)
      (fun c hb ht ↦ (hN₀ c hb ht).trans_le hN)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp only [sub_nonneg]
  have hD : (deadCount a ω t : ℝ) = ∑ c ∈ bornBelow ω N,
      (if lifetime a ω c ≤ t - birthTime a ω c then 1 else 0) := by
    rw [deadCount, ncard_eq_sum_bornBelow ω N (fun c ↦ birthTime a ω c + lifetime a ω c ≤ t)
      (fun c hb ht ↦ (hN₀ c hb (by linarith [lifetime_nonneg ha ω c])).trans_le hN)]
    exact Finset.sum_congr rfl fun c _ ↦ by simp only [le_sub_iff_add_le']
  have hZ : ∑ c ∈ bornGen ω N, zeta lam α β t (birthTime a ω c) = α * genW a lam N ω := by
    rw [genW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hlt : t < birthTime a ω c := by
      by_contra h
      have := hN₀ c (mem_bornGen.1 hc).2 (le_of_not_gt h)
      rw [(mem_bornGen.1 hc).1] at this
      omega
    simp [zeta, hlt]
  rw [hZ, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hA, ← hD]

private lemma lintegral_sq_partialSum_le {a α β c₁ c₂ t : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal)
    (hβ : β * (offspringMean u - 1) = c₁ + c₂) (hαβ : β * offspringMean u - α = c₂) (N : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (partialSum a (a * (offspringMean u - 1)) α β c₁ c₂ t N ω ^ 2)
      ∂noiseLaw u ≤ ENNReal.ofReal ((|c₁| + |c₂| + |α| + |β|) ^ 2 *
        exp (-(a * (offspringMean u - 1) * t / 2))) * momentTwo u *
          (1 - ENNReal.ofReal (ratio u))⁻¹ := by
  have hlam : 0 < a * (offspringMean u - 1) := mul_pos ha (by linarith)
  have hr : 0 ≤ 3 / 2 * (offspringMean u - 1) := by nlinarith
  refine lintegral_sq_le_of_tendsto
    (X := fun M ω ↦ ∑ c ∈ boxBelow M N,
      term a (eta a (a * (offspringMean u - 1)) α β c₁ c₂ t) c ω)
    (fun M ↦ Finset.measurable_sum _ fun c _ ↦ measurable_term a (measurable_eta _ _ _ _ _ _ _) c)
    (Eventually.of_forall fun ω ↦ tendsto_const_nhds.congr'
      ((sum_bornBelow_eq_sum_term a _ ω N).mono fun _ hM ↦ hM.symm)) fun M ↦ ?_
  refine (lintegral_sq_sum_term_le (D := (|c₁| + |c₂| + |α| + |β|) ^ 2 *
    exp (-(a * (offspringMean u - 1) * t / 2))) ha hr h3 (measurable_eta _ _ _ _ _ _ _)
    (fun y _ ↦ integral_eta ha hm hβ hαβ) (fun y _ x ↦ ?_) (boxBelow M N)).trans ?_
  · have := sq_eta_le (α := α) (β := β) (c₁ := c₁) (c₂ := c₂) (t := t) (y := y) ha hlam x
    convert this using 3
    ring
  · rw [momentTwo, ← tsum_lintegral_birthWeight_eq ha hm]
    exact mul_le_mul_right (sum_le_tsum _) _

private lemma measurable_partialSum (a lam α β c₁ c₂ t : ℝ) (N : ℕ) :
    Measurable (partialSum a lam α β c₁ c₂ t N) := by
  unfold partialSum
  refine measurable_sum_bornBelow N
    (F := fun c ω ↦ eta a lam α β c₁ c₂ t (birthTime a ω c) (ω c)) fun c ↦ ?_
  have h := (measurable_eta a lam α β c₁ c₂ t).comp
    ((measurable_birthTime a c).prodMk (measurable_pi_apply c))
  exact h

private lemma tendsto_of_tendsto_ofReal_sq {Y : ℕ → ℝ}
    (h : Tendsto (fun i ↦ ENNReal.ofReal (Y i ^ 2)) atTop (𝓝 0)) : Tendsto Y atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simp only [Function.comp_def, ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_zero] at h1
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa only [Real.norm_eq_abs] using h2)

private lemma ae_tendsto_lattice {a α β c₁ c₂ : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal)
    (hβ : β * (offspringMean u - 1) = c₁ + c₂) (hαβ : β * offspringMean u - α = c₂) :
    ∀ᵐ ω ∂noiseLaw u, ∀ j : ℕ, 0 < j → Tendsto (fun i : ℕ ↦
      exp (-(a * (offspringMean u - 1) * ((i : ℝ) / j))) *
        (c₁ * bornCount a ω ((i : ℝ) / j) + c₂ * deadCount a ω ((i : ℝ) / j))) atTop
      (𝓝 (α * genWinf a (a * (offspringMean u - 1)) ω)) := by
  set lam := a * (offspringMean u - 1) with hlamdef
  have hlam : 0 < lam := mul_pos ha (by linarith)
  set K0 : ℝ≥0∞ := ENNReal.ofReal ((|c₁| + |c₂| + |α| + |β|) ^ 2) * momentTwo u *
    (1 - ENNReal.ofReal (ratio u))⁻¹
  have hK0 : K0 ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (momentTwo_ne_top h3))
      (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 ?_).ne')
    rw [ENNReal.ofReal_lt_one]
    exact ratio_lt_one hm
  have hgood := (ae_finite_births_le ha (summable_offspring hm)).and (ae_tendsto_genW ha hm h3)
  rw [ae_all_iff]
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Eventually.of_forall fun ω h ↦ absurd h (lt_irrefl 0)
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  set G : ℕ → Noise → ℝ≥0∞ := fun i ω ↦
    liminf (fun N ↦ ENNReal.ofReal (partialSum a lam α β c₁ c₂ ((i : ℝ) / j) N ω ^ 2)) atTop
  have hGm : ∀ i, Measurable (G i) := fun i ↦ Measurable.liminf fun N ↦
    ENNReal.measurable_ofReal.comp ((measurable_partialSum _ _ _ _ _ _ _ N).pow_const 2)
  have hρ : ENNReal.ofReal (exp (-(lam / (2 * j)))) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact exp_lt_one_iff.2 (neg_neg_of_pos (by positivity))
  have hGi : ∀ i, ∫⁻ ω, G i ω ∂noiseLaw u ≤ K0 * ENNReal.ofReal (exp (-(lam / (2 * j)))) ^ i := by
    intro i
    refine (lintegral_liminf_le fun N ↦ ENNReal.measurable_ofReal.comp
      ((measurable_partialSum _ _ _ _ _ _ _ N).pow_const 2)).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun N ↦ ?_)
    refine (lintegral_sq_partialSum_le ha hm h3 hβ hαβ N).trans_eq ?_
    have hexp : exp (-(lam * ((i : ℝ) / j) / 2)) = exp (-(lam / (2 * j))) ^ i := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp
    rw [ENNReal.ofReal_mul (sq_nonneg _), hexp, ENNReal.ofReal_pow (exp_pos _).le]
    simp only [K0]
    ring
  have hsum : ∫⁻ ω, ∑' i, G i ω ∂noiseLaw u ≠ ⊤ := by
    rw [lintegral_tsum fun i ↦ (hGm i).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hGi)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top hK0 (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hρ).ne')
  filter_upwards [hgood, ae_lt_top (Measurable.tsum hGm) hsum] with ω hω hω' _
  obtain ⟨hfin, hW⟩ := hω
  have hG0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω'.ne
  set Y : ℕ → ℝ := fun i ↦ exp (-(lam * ((i : ℝ) / j))) * (c₁ * bornCount a ω ((i : ℝ) / j) +
    c₂ * deadCount a ω ((i : ℝ) / j)) - α * genWinf a lam ω + zeta lam α β ((i : ℝ) / j) 0
  have hGY : ∀ i, G i ω = ENNReal.ofReal (Y i ^ 2) := fun i ↦
    ((ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_partialSum ha (hfin _) hW.1).pow 2)).liminf_eq
  have hY : Tendsto Y atTop (𝓝 0) := tendsto_of_tendsto_ofReal_sq (by simpa only [hGY] using hG0)
  have hζ : Tendsto (fun i : ℕ ↦ zeta lam α β ((i : ℝ) / j) 0) atTop (𝓝 0) := by
    have harg : Tendsto (fun i : ℕ ↦ lam * ((i : ℝ) / j)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hj').const_mul_atTop hlam
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp harg).const_mul β
    rw [mul_zero] at h
    refine h.congr fun i ↦ ?_
    have : ¬ ((i : ℝ) / j < 0) := not_lt.2 (by positivity)
    simp [zeta, this]
  have h := (hY.sub hζ).add (tendsto_const_nhds (x := α * genWinf a lam ω))
  rw [sub_zero, zero_add] at h
  refine h.congr fun i ↦ ?_
  simp only [Y]
  ring

private lemma tendsto_of_lattice {f : ℝ → ℝ} (hmono : Monotone f) (hf0 : ∀ t, 0 ≤ f t)
    {lam ℓ : ℝ} (hlam : 0 < lam)
    (h : ∀ j : ℕ, 0 < j → Tendsto (fun i : ℕ ↦ exp (-(lam * ((i : ℝ) / j))) * f ((i : ℝ) / j))
      atTop (𝓝 ℓ)) :
    Tendsto (fun t ↦ exp (-(lam * t)) * f t) atTop (𝓝 ℓ) := by
  have hg0 : ∀ t, 0 ≤ exp (-(lam * t)) * f t := fun t ↦ mul_nonneg (exp_pos _).le (hf0 t)
  have hJ : Tendsto (fun j : ℕ ↦ lam / ((j : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · rcases lt_or_ge b 0 with hb0 | hb0
    · exact Eventually.of_forall fun t ↦ hb0.trans_le (hg0 t)
    have hc : Tendsto (fun j : ℕ ↦ exp (-(lam / ((j : ℝ) + 1))) * ℓ) atTop (𝓝 ℓ) := by
      have hJn : Tendsto (fun j : ℕ ↦ -(lam / ((j : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using hJ.neg
      simpa using ((continuous_exp.tendsto 0).comp hJn).mul_const ℓ
    obtain ⟨j₀, hj₀⟩ := (hc.eventually (lt_mem_nhds hb)).exists
    set J : ℕ := j₀ + 1
    have hJpos : (0 : ℝ) < J := by positivity
    have hJcast : (J : ℝ) = (j₀ : ℝ) + 1 := by push_cast [J]; ring
    have hb' : b * exp (lam / J) < ℓ := by
      rw [hJcast]
      have := mul_lt_mul_of_pos_right hj₀ (exp_pos (lam / ((j₀ : ℝ) + 1)))
      rwa [mul_right_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul] at this
    obtain ⟨I₀, hI⟩ := eventually_atTop.1 ((h J (Nat.succ_pos _)).eventually (lt_mem_nhds hb'))
    refine eventually_atTop.2 ⟨(I₀ : ℝ) / J, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (by positivity : (0 : ℝ) ≤ (I₀ : ℝ) / J).trans ht
    set i := ⌊t * J⌋₊
    have hi1 : (i : ℝ) ≤ t * J := Nat.floor_le (by positivity)
    have hi2 : t * J < i + 1 := Nat.lt_floor_add_one _
    have hIi : I₀ ≤ i := Nat.le_floor (by rwa [div_le_iff₀ hJpos] at ht)
    have hiJ : (i : ℝ) / J ≤ t := by rwa [div_le_iff₀ hJpos]
    have hdist : t - (i : ℝ) / J ≤ 1 / J := by
      have : t ≤ ((i : ℝ) + 1) / J := by rw [le_div_iff₀ hJpos]; linarith
      rw [add_div] at this
      linarith
    have hgi := hI i hIi
    calc b = exp (-(lam / J)) * (b * exp (lam / J)) := by
          rw [mul_left_comm, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      _ < exp (-(lam / J)) * (exp (-(lam * ((i : ℝ) / J))) * f ((i : ℝ) / J)) :=
          mul_lt_mul_of_pos_left hgi (exp_pos _)
      _ ≤ exp (-(lam * (t - (i : ℝ) / J))) * (exp (-(lam * ((i : ℝ) / J))) * f ((i : ℝ) / J)) := by
          refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (hg0 _)
          have := mul_le_mul_of_nonneg_left hdist hlam.le
          rw [mul_one_div] at this
          linarith
      _ = exp (-(lam * t)) * f ((i : ℝ) / J) := by
          rw [← mul_assoc, ← exp_add]
          congr 2
          ring
      _ ≤ exp (-(lam * t)) * f t := mul_le_mul_of_nonneg_left (hmono hiJ) (exp_pos _).le
  · have hc : Tendsto (fun j : ℕ ↦ exp (lam / ((j : ℝ) + 1)) * ℓ) atTop (𝓝 ℓ) := by
      simpa using ((continuous_exp.tendsto 0).comp hJ).mul_const ℓ
    obtain ⟨j₀, hj₀⟩ := (hc.eventually (gt_mem_nhds hb)).exists
    set J : ℕ := j₀ + 1
    have hJpos : (0 : ℝ) < J := by positivity
    have hJcast : (J : ℝ) = (j₀ : ℝ) + 1 := by push_cast [J]; ring
    have hb' : ℓ < b * exp (-(lam / J)) := by
      rw [hJcast]
      have := mul_lt_mul_of_pos_right hj₀ (exp_pos (-(lam / ((j₀ : ℝ) + 1))))
      rwa [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul] at this
    obtain ⟨I₀, hI⟩ := eventually_atTop.1 ((h J (Nat.succ_pos _)).eventually (gt_mem_nhds hb'))
    refine eventually_atTop.2 ⟨(I₀ : ℝ) / J, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (by positivity : (0 : ℝ) ≤ (I₀ : ℝ) / J).trans ht
    set i := ⌊t * J⌋₊ + 1
    have hi1 : ((i : ℕ) : ℝ) - 1 ≤ t * J := by
      simp only [i, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact Nat.floor_le (by positivity)
    have hi2 : t * J < i := by
      simp only [i, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hIi : I₀ ≤ i := by
      have : I₀ ≤ ⌊t * J⌋₊ := Nat.le_floor (by rwa [div_le_iff₀ hJpos] at ht)
      omega
    have hiJ : t ≤ (i : ℝ) / J := by rw [le_div_iff₀ hJpos]; exact hi2.le
    have hdist : (i : ℝ) / J - t ≤ 1 / J := by
      rw [sub_le_iff_le_add, div_le_iff₀ hJpos, add_mul, one_div_mul_cancel hJpos.ne']
      linarith
    have hgi := hI i hIi
    calc exp (-(lam * t)) * f t ≤ exp (-(lam * t)) * f ((i : ℝ) / J) :=
          mul_le_mul_of_nonneg_left (hmono hiJ) (exp_pos _).le
      _ = exp (lam * ((i : ℝ) / J - t)) * (exp (-(lam * ((i : ℝ) / J))) * f ((i : ℝ) / J)) := by
          rw [← mul_assoc, ← exp_add]
          congr 2
          ring
      _ ≤ exp (lam / J) * (exp (-(lam * ((i : ℝ) / J))) * f ((i : ℝ) / J)) := by
          refine mul_le_mul_of_nonneg_right (exp_le_exp.2 ?_) (hg0 _)
          have := mul_le_mul_of_nonneg_left hdist hlam.le
          rwa [mul_one_div] at this
      _ < exp (lam / J) * (b * exp (-(lam / J))) := mul_lt_mul_of_pos_left hgi (exp_pos _)
      _ = b := by rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]

private lemma popSize_eq_sub {a t : ℝ} (ha : 0 < a) {ω : Noise}
    (hfin : {c | IsBorn ω c ∧ birthTime a ω c ≤ t}.Finite) :
    (popSize a ω t : ℝ) = bornCount a ω t - deadCount a ω t := by
  have hsub : {c | IsBorn ω c ∧ birthTime a ω c + lifetime a ω c ≤ t} ⊆
      {c | IsBorn ω c ∧ birthTime a ω c ≤ t} := fun c hc ↦
    ⟨hc.1, by linarith [hc.2, lifetime_nonneg ha ω c]⟩
  have hset : {c | IsAlive a ω t c} =
      ({c | IsBorn ω c ∧ birthTime a ω c ≤ t} : Set Individual) \
        {c | IsBorn ω c ∧ birthTime a ω c + lifetime a ω c ≤ t} := by
    ext c
    simp only [IsAlive, Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_le]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.1⟩, fun _ ↦ h.2.2⟩, fun h ↦ ⟨h.1.1, h.1.2, h.2 h.1.1⟩⟩
  rw [popSize, bornCount, deadCount, hset, Set.ncard_sdiff hsub (hfin.subset hsub),
    Nat.cast_sub (Set.ncard_le_ncard hsub hfin)]

private lemma ae_tendsto_popSize {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hm : 1 < offspringMean u)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ∀ᵐ ω ∂noiseLaw u, Tendsto (fun t ↦ exp (-(growthRate a u * t)) * (popSize a ω t : ℝ)) atTop
      (𝓝 (genWinf a (a * (offspringMean u - 1)) ω)) := by
  have hm1 : offspringMean u - 1 ≠ 0 := by linarith
  have hlam : 0 < a * (offspringMean u - 1) := mul_pos ha (by linarith)
  have hA := ae_tendsto_lattice (c₁ := 1) (c₂ := 0) (α := offspringMean u / (offspringMean u - 1))
    (β := 1 / (offspringMean u - 1)) ha hm h3 (by field_simp; ring) (by field_simp; ring)
  have hD := ae_tendsto_lattice (c₁ := 0) (c₂ := 1) (α := 1 / (offspringMean u - 1))
    (β := 1 / (offspringMean u - 1)) ha hm h3 (by field_simp; ring) (by field_simp)
  filter_upwards [hA, hD, ae_finite_births_le ha (summable_offspring hm)] with ω hA hD hfin
  simp only [one_mul, zero_mul, add_zero, zero_add] at hA hD
  have hmonoA : Monotone fun t ↦ (bornCount a ω t : ℝ) := fun t t' htt' ↦ by
    change (bornCount a ω t : ℝ) ≤ bornCount a ω t'
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun c hc ↦ ?_) (hfin t'))
    exact ⟨hc.1, hc.2.trans htt'⟩
  have hmonoD : Monotone fun t ↦ (deadCount a ω t : ℝ) := fun t t' htt' ↦ by
    change (deadCount a ω t : ℝ) ≤ deadCount a ω t'
    refine Nat.cast_le.2 (Set.ncard_le_ncard (fun c hc ↦ ?_) ((hfin t').subset fun c hc ↦ ?_))
    · exact ⟨hc.1, hc.2.trans htt'⟩
    · exact ⟨hc.1, by linarith [hc.2, lifetime_nonneg ha ω c]⟩
  have hA' := tendsto_of_lattice hmonoA (fun t ↦ Nat.cast_nonneg _) hlam hA
  have hD' := tendsto_of_lattice hmonoD (fun t ↦ Nat.cast_nonneg _) hlam hD
  have h := hA'.sub hD'
  rw [← sub_mul, show offspringMean u / (offspringMean u - 1) - 1 / (offspringMean u - 1) = 1 by
    field_simp, one_mul] at h
  refine h.congr fun t ↦ ?_
  rw [popSize_eq_sub ha (hfin t), growthRate]
  ring

/-! ### The fixed points of the offspring generating function -/

private lemma summable_pmf_toReal (u : PMF ℕ) : Summable fun j ↦ (u j).toReal :=
  ENNReal.summable_toReal (by simp [u.tsum_coe])

private lemma tsum_pmf_toReal (u : PMF ℕ) : ∑' j, (u j).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun j ↦ u.apply_ne_top j), u.tsum_coe, ENNReal.toReal_one]

private lemma summable_pmf_mul_pow (u : PMF ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable fun j ↦ (u j).toReal * s ^ j :=
  (summable_pmf_toReal u).of_nonneg_of_le (fun j ↦ by positivity)
    fun j ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ hs0 hs1)

private lemma exists_offspring_ge_two {u : PMF ℕ} (hm : 1 < offspringMean u) :
    ∃ j, 2 ≤ j ∧ 0 < (u j).toReal := by
  by_contra h
  push Not at h
  have hzero : ∀ k : ℕ, k ≠ 1 → (k : ℝ) * (u k).toReal = 0 := fun k hk ↦ by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have : k = 0 := by omega
      simp [this]
    · rw [le_antisymm (h k hk2) ENNReal.toReal_nonneg, mul_zero]
  have hm1 : offspringMean u = (u 1).toReal := by
    rw [offspringMean, tsum_eq_single 1 hzero]
    simp
  have : (u 1).toReal ≤ 1 := by
    rw [← tsum_pmf_toReal u]
    exact (summable_pmf_toReal u).le_tsum 1 fun j _ ↦ ENNReal.toReal_nonneg
  linarith

private lemma summable_mul_geom (u : PMF ℕ) (hs : Summable fun k : ℕ ↦ (k : ℝ) * (u k).toReal)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Summable fun j ↦ (u j).toReal * ∑ i ∈ Finset.range j, s ^ i :=
  hs.of_nonneg_of_le (fun j ↦ mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun i _ ↦ pow_nonneg hs0 i)) fun j ↦ by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
      calc ∑ i ∈ Finset.range j, s ^ i ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hs0 hs1
        _ = j := by simp

private lemma pgf_sub_self (u : PMF ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∑' j, (u j).toReal * s ^ j - s =
      (1 - s) * (1 - ∑' j, (u j).toReal * ∑ i ∈ Finset.range j, s ^ i) := by
  have hsub : ∑' j, ((u j).toReal - (u j).toReal * s ^ j) = 1 - ∑' j, (u j).toReal * s ^ j := by
    rw [(summable_pmf_toReal u).tsum_sub (summable_pmf_mul_pow u hs0 hs1), tsum_pmf_toReal]
  have hcongr : ∑' j, ((u j).toReal - (u j).toReal * s ^ j) =
      ∑' j, (1 - s) * ((u j).toReal * ∑ i ∈ Finset.range j, s ^ i) := by
    refine tsum_congr fun j ↦ ?_
    have := geom_sum_mul_neg s j
    linear_combination -(u j).toReal * this
  have h1 : 1 - ∑' j, (u j).toReal * s ^ j =
      (1 - s) * ∑' j, (u j).toReal * ∑ i ∈ Finset.range j, s ^ i := by
    rw [← hsub, hcongr, tsum_mul_left]
  linear_combination -h1

private lemma geomPgf_lt (u : PMF ℕ) (hm : 1 < offspringMean u) {s s' : ℝ} (hs0 : 0 ≤ s)
    (hss' : s < s') (hs'1 : s' ≤ 1) :
    ∑' j, (u j).toReal * ∑ i ∈ Finset.range j, s ^ i <
      ∑' j, (u j).toReal * ∑ i ∈ Finset.range j, s' ^ i := by
  have hs := summable_offspring hm
  obtain ⟨j₀, hj₀, hu₀⟩ := exists_offspring_ge_two hm
  refine Summable.tsum_lt_tsum (i := j₀) (fun j ↦ ?_) ?_ (summable_mul_geom u hs hs0 (by linarith))
    (summable_mul_geom u hs (by linarith) hs'1)
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      pow_le_pow_left₀ hs0 hss'.le i) ENNReal.toReal_nonneg
  · refine mul_lt_mul_of_pos_left ?_ hu₀
    refine Finset.sum_lt_sum (fun i _ ↦ pow_le_pow_left₀ hs0 hss'.le i)
      ⟨1, Finset.mem_range.2 (by omega), ?_⟩
    simpa using hss'

private lemma geomPgf_mono (u : PMF ℕ) (hm : 1 < offspringMean u) {s s' : ℝ} (hs0 : 0 ≤ s)
    (hss' : s ≤ s') (hs'1 : s' ≤ 1) :
    ∑' j, (u j).toReal * ∑ i ∈ Finset.range j, s ^ i ≤
      ∑' j, (u j).toReal * ∑ i ∈ Finset.range j, s' ^ i := by
  rcases hss'.lt_or_eq with h | h
  · exact (geomPgf_lt u hm hs0 h hs'1).le
  · rw [h]

private lemma tendsto_iterate_pgf {u : PMF ℕ} (hm : 1 < offspringMean u) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hq : ∑' j, (u j).toReal * q ^ j = q) {e : ℕ → ℝ} (he0 : e 0 = 0)
    (he : ∀ n, e (n + 1) = ∑' j, (u j).toReal * e n ^ j) : Tendsto e atTop (𝓝 q) := by
  set F : ℝ → ℝ := fun s ↦ ∑' j, (u j).toReal * s ^ j
  set G : ℝ → ℝ := fun s ↦ ∑' j, (u j).toReal * ∑ i ∈ Finset.range j, s ^ i
  have hFmono : ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ 1 → F s ≤ F s' := fun s s' h0 h h1 ↦
    (summable_pmf_mul_pow u h0 (h.trans h1)).tsum_le_tsum
      (fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h j) ENNReal.toReal_nonneg)
      (summable_pmf_mul_pow u (h0.trans h) h1)
  have hbd : ∀ n, 0 ≤ e n ∧ e n ≤ q := by
    intro n
    induction n with
    | zero => exact ⟨he0.ge, he0 ▸ hq0⟩
    | succ n ih =>
      rw [he]
      exact ⟨tsum_nonneg fun j ↦ mul_nonneg ENNReal.toReal_nonneg (pow_nonneg ih.1 j),
        (hFmono _ _ ih.1 ih.2 hq1.le).trans_eq hq⟩
  have hmono : Monotone e := by
    refine monotone_nat_of_le_succ fun n ↦ ?_
    induction n with
    | zero => rw [he0]; exact (hbd 1).1
    | succ n ih =>
      calc e (n + 1) = F (e n) := he n
        _ ≤ F (e (n + 1)) := hFmono _ _ (hbd n).1 ih ((hbd (n + 1)).2.trans hq1.le)
        _ = e (n + 1 + 1) := (he (n + 1)).symm
  have hB : BddAbove (Set.range e) := ⟨q, by rintro _ ⟨n, rfl⟩; exact (hbd n).2⟩
  have hlim := tendsto_atTop_ciSup hmono hB
  have hLq : (⨆ n, e n) ≤ q := ciSup_le fun n ↦ (hbd n).2
  have hle : ∀ n, e n ≤ ⨆ n, e n := fun n ↦ le_ciSup hB n
  rcases hLq.lt_or_eq with hlt | heq
  · exfalso
    set L := ⨆ n, e n
    have hL0 : 0 ≤ L := (hbd 0).1.trans (hle 0)
    have hGq : G q = 1 := by
      have := pgf_sub_self u hq0 hq1.le
      rw [hq, sub_self] at this
      have h1q : (1 - q) ≠ 0 := by linarith
      have := (mul_eq_zero.1 this.symm).resolve_left h1q
      linarith
    have hGL : G L < 1 := hGq ▸ geomPgf_lt u hm hL0 hlt hq1.le
    set δ := (1 - q) * (1 - G L)
    have hδ : 0 < δ := mul_pos (by linarith) (by linarith)
    have hstep : ∀ n, e n + δ ≤ e (n + 1) := by
      intro n
      have h := pgf_sub_self u (hbd n).1 ((hbd n).2.trans hq1.le)
      have hG : G (e n) ≤ G L := geomPgf_mono u hm (hbd n).1 (hle n) (hLq.trans hq1.le)
      rw [he n]
      change F (e n) - e n = (1 - e n) * (1 - G (e n)) at h
      have : δ ≤ (1 - e n) * (1 - G (e n)) :=
        mul_le_mul (by linarith [(hbd n).2]) (by linarith) (by linarith) (by linarith [(hbd n).2])
      linarith
    have hgrow : ∀ n : ℕ, (n : ℝ) * δ ≤ e n := by
      intro n
      induction n with
      | zero => simp [he0]
      | succ n ih => push_cast; linarith [hstep n]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have := hgrow n
    have h1 : 1 < (n : ℝ) * δ := by rwa [div_lt_iff₀ hδ] at hn
    linarith [(hbd n).2]
  · exact heq ▸ hlim

/-! ### The subtrees of the ancestor's children -/

private lemma isBorn_of_suffix {ω : Noise} : ∀ {c : Individual}, IsBorn ω c →
    ∀ {e : Individual}, e <:+ c → IsBorn ω e
  | [], _, e, he => by rw [List.suffix_nil.1 he]; trivial
  | k :: c, hc, e, he => by
    rcases List.suffix_cons_iff.1 he with rfl | he'
    · exact hc
    · exact isBorn_of_suffix hc.1 he'

private lemma mem_bornGen_succ_shift {ω : Noise} {n : ℕ} {c : Individual} :
    c ∈ bornGen ω (n + 1) ↔
      ∃ k < offspring ω [], ∃ d ∈ bornGen (shift k ω) n, c = d ++ [k] := by
  rw [mem_bornGen]
  constructor
  · rintro ⟨hl, hb⟩
    rcases List.eq_nil_or_concat c with rfl | ⟨d, k, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at hl hb ⊢
      have h := (isBorn_birthTime_append (a := 0) ω k d).1.1 hb
      refine ⟨k, h.1, d, mem_bornGen.2 ⟨by simpa using hl, h.2⟩, rfl⟩
  · rintro ⟨k, hk, d, hd, rfl⟩
    rw [mem_bornGen] at hd
    exact ⟨by simp [hd.1], (isBorn_birthTime_append (a := 0) ω k d).1.2 ⟨hk, hd.2⟩⟩

private lemma bornGen_succ_eq (ω : Noise) (n : ℕ) :
    bornGen ω (n + 1) = (Finset.range (offspring ω [])).biUnion fun k ↦
      (bornGen (shift k ω) n).image (· ++ [k]) := by
  ext c
  rw [mem_bornGen_succ_shift]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, d, hd, rfl⟩
    exact ⟨k, hk, d, hd, rfl⟩
  · rintro ⟨k, hk, d, hd, rfl⟩
    exact ⟨k, hk, d, hd, rfl⟩

private lemma genW_succ_shift (a lam : ℝ) (n : ℕ) (ω : Noise) :
    genW a lam (n + 1) ω = exp (-(lam * lifetime a ω [])) *
      ∑ k ∈ Finset.range (offspring ω []), genW a lam n (shift k ω) := by
  rw [genW, bornGen_succ_eq, Finset.sum_biUnion, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_image (fun d _ d' _ h ↦ List.append_cancel_right h), genW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [(isBorn_birthTime_append ω k d).2, mul_add, neg_add, exp_add]
  · intro k _ k' _ hkk'
    refine Finset.disjoint_left.2 fun c hc hc' ↦ ?_
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨d', _, hd'⟩ := Finset.mem_image.1 hc'
    have := congrArg List.getLast? hd'
    simp at this
    exact hkk' this.symm

private lemma bornGen_succ_eq_empty {ω : Noise} {n : ℕ} :
    bornGen ω (n + 1) = ∅ ↔ ∀ k < offspring ω [], bornGen (shift k ω) n = ∅ := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_bornGen_succ_shift]
  constructor
  · intro h k hk d hd
    exact h (d ++ [k]) ⟨k, hk, d, hd, rfl⟩
  · rintro h c ⟨k, hk, d, hd, rfl⟩
    exact h k hk d hd

private lemma bornGen_eq_empty_of_le {ω : Noise} {n m : ℕ} (hnm : n ≤ m)
    (h : bornGen ω n = ∅) : bornGen ω m = ∅ := by
  induction m, hnm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => rw [bornGen, ih, Finset.biUnion_empty]

private lemma genWinf_eq_zero_of_empty {a lam : ℝ} {ω : Noise} {n : ℕ}
    (h : bornGen ω n = ∅) : genWinf a lam ω = 0 := by
  refine Tendsto.liminf_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [genW, bornGen_eq_empty_of_le hm h, Finset.sum_empty]

private lemma not_survives_of_empty {a : ℝ} {ω : Noise} {n : ℕ} (h : bornGen ω n = ∅) :
    ¬ Survives a ω := by
  have hlen : ∀ c, IsBorn ω c → c.length < n := by
    intro c hc
    by_contra hcn
    have hsuf : c.drop (c.length - n) <:+ c := List.drop_suffix _ _
    have hmem : c.drop (c.length - n) ∈ bornGen ω n :=
      mem_bornGen.2 ⟨by simp; omega, isBorn_of_suffix hc hsuf⟩
    simp [h] at hmem
  set T := 1 + ∑ c ∈ bornBelow ω n, |birthTime a ω c + lifetime a ω c|
  have hT : 0 < T := by positivity
  intro hs
  obtain ⟨c, hc⟩ := hs T hT
  have hmem : c ∈ bornBelow ω n := mem_bornBelow.2 ⟨hlen c hc.1, hc.1⟩
  have hle : birthTime a ω c + lifetime a ω c ≤
      ∑ c ∈ bornBelow ω n, |birthTime a ω c + lifetime a ω c| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun c ↦ |birthTime a ω c +
      lifetime a ω c|) (fun _ _ ↦ abs_nonneg _) hmem)
  linarith [hc.2.2]

private lemma measurable_shift (k : ℕ) : Measurable (shift k) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma measurableSet_shift_block {E : Set IndividualNoise} (hE : MeasurableSet E)
    {A : Set Noise} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet {ω : Noise | ω [] ∈ E ∧ ∀ k < n, shift k ω ∈ A} := by
  have : {ω : Noise | ω [] ∈ E ∧ ∀ k < n, shift k ω ∈ A} =
      (fun ω : Noise ↦ ω []) ⁻¹' E ∩ ⋂ k ∈ Finset.range n, shift k ⁻¹' A := by
    ext ω
    simp
  rw [this]
  exact (measurable_pi_apply [] hE).inter
    (Finset.measurableSet_biInter _ fun k _ ↦ measurable_shift k hA)

private lemma last_eq_of_append_eq {e e' : Individual} {k n : ℕ} (h : e ++ [k] = e' ++ [n]) :
    k = n := by
  have := congrArg List.getLast? h
  simpa using this

private lemma measure_shift_block (u : PMF ℕ) {E : Set IndividualNoise} (hE : MeasurableSet E)
    {A : Set Noise} (hA : MeasurableSet A) (n : ℕ) :
    noiseLaw u {ω : Noise | ω [] ∈ E ∧ ∀ k < n, shift k ω ∈ A} =
      individualLaw u E * noiseLaw u A ^ n := by
  induction n with
  | zero =>
    have hset : {ω : Noise | ω [] ∈ E ∧ ∀ k < 0, shift k ω ∈ A} =
        (fun ω : Noise ↦ ω []) ⁻¹' E := by
      ext ω
      simp
    rw [hset, pow_zero, mul_one]
    exact (measurePreserving_eval_infinitePi (fun _ : Individual ↦ individualLaw u) []
      ).measure_preimage hE.nullMeasurableSet
  | succ n ih =>
    have hset : {ω : Noise | ω [] ∈ E ∧ ∀ k < n + 1, shift k ω ∈ A} =
        {ω : Noise | ω [] ∈ E ∧ ∀ k < n, shift k ω ∈ A} ∩ shift n ⁻¹' A := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, fun k hk ↦ h2 k (by omega)⟩, h2 n (by omega)⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun k hk ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h2 k hk
        · exact h3
    rw [hset, measure_inter_eq_mul_of_split u {d | ∃ e, d = e ++ [n]}
      (measurableSet_shift_block hE hA n) (measurable_shift n hA), ih,
      (measurePreserving_shift u n).measure_preimage hA.nullMeasurableSet, pow_succ, mul_assoc]
    · intro ω ω' hωω'
      have h0 : ω [] = ω' [] := hωω' [] (by rintro ⟨e, he⟩; simp at he)
      have hk : ∀ k < n, shift k ω = shift k ω' := fun k hk ↦ funext fun e ↦
        hωω' (e ++ [k]) (by
          intro hmem
          obtain ⟨e', he'⟩ := hmem
          exact absurd (last_eq_of_append_eq he') (by omega))
      simp only [Set.mem_ofPred_eq, h0]
      exact and_congr_right fun _ ↦ forall₂_congr fun k hk' ↦ by rw [hk k hk']
    · intro ω ω' hωω'
      have : shift n ω = shift n ω' := funext fun e ↦ hωω' (e ++ [n]) ⟨e, rfl⟩
      simp only [Set.mem_preimage, this]

private lemma measure_forall_shift (u : PMF ℕ) {A : Set Noise} (hA : MeasurableSet A) :
    noiseLaw u {ω : Noise | ∀ k < offspring ω [], shift k ω ∈ A} =
      ∑' j, u j * noiseLaw u A ^ j := by
  have hset : {ω : Noise | ∀ k < offspring ω [], shift k ω ∈ A} =
      ⋃ j, {ω : Noise | ω [] ∈ {x : IndividualNoise | x.2.1 = j} ∧ ∀ k < j, shift k ω ∈ A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, offspring]
    exact ⟨fun h ↦ ⟨_, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩
  have hmj : ∀ j : ℕ, MeasurableSet {x : IndividualNoise | x.2.1 = j} := fun j ↦
    (measurable_fst.comp measurable_snd) (measurableSet_singleton j)
  rw [hset, measure_iUnion]
  · refine tsum_congr fun j ↦ ?_
    rw [measure_shift_block u (hmj j) hA j]
    congr 1
    have := (measurePreserving_offspring u).measure_preimage
      (measurableSet_singleton j).nullMeasurableSet
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j)] at this
    exact this
  · intro j j' hjj'
    refine Set.disjoint_left.2 fun ω hω hω' ↦ hjj' ?_
    exact hω.1.symm.trans hω'.1
  · exact fun j ↦ measurableSet_shift_block (hmj j) hA j

private lemma measurableSet_bornGen_empty (n : ℕ) :
    MeasurableSet {ω : Noise | bornGen ω n = ∅} := by
  have hset : {ω : Noise | bornGen ω n = ∅} =
      ⋂ c : Individual, {ω : Noise | c.length = n → ¬ IsBorn ω c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.eq_empty_iff_forall_notMem, mem_bornGen,
      not_and]
  rw [hset]
  refine MeasurableSet.iInter fun c ↦ ?_
  by_cases hc : c.length = n
  · have : {ω : Noise | c.length = n → ¬ IsBorn ω c} = {ω | IsBorn ω c}ᶜ := by
      ext ω
      simp [hc]
    rw [this]
    exact (measurableSet_isBorn c).compl
  · have : {ω : Noise | c.length = n → ¬ IsBorn ω c} = Set.univ := by
      ext ω
      simp [hc]
    rw [this]
    exact MeasurableSet.univ

private lemma toReal_tsum_pmf_mul_pow (u : PMF ℕ) (B : Set Noise) :
    (∑' j, u j * noiseLaw u B ^ j).toReal =
      ∑' j, (u j).toReal * (noiseLaw u B).toReal ^ j := by
  rw [ENNReal.tsum_toReal_eq fun j ↦ ENNReal.mul_ne_top (u.apply_ne_top j)
    (ENNReal.pow_ne_top (measure_ne_top _ _))]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow]

private lemma genWinf_eq_zero_iff_shift {a lam : ℝ} {ω : Noise}
    (hω : Tendsto (fun n ↦ genW a lam n ω) atTop (𝓝 (genWinf a lam ω)))
    (hωk : ∀ k, Tendsto (fun n ↦ genW a lam n (shift k ω)) atTop (𝓝 (genWinf a lam (shift k ω)))) :
    genWinf a lam ω = 0 ↔ ∀ k < offspring ω [], genWinf a lam (shift k ω) = 0 := by
  have h2 : Tendsto (fun n ↦ genW a lam (n + 1) ω) atTop (𝓝 (exp (-(lam * lifetime a ω [])) *
      ∑ k ∈ Finset.range (offspring ω []), genWinf a lam (shift k ω))) := by
    simp_rw [genW_succ_shift]
    exact tendsto_const_nhds.mul (tendsto_finsetSum _ fun k _ ↦ hωk k)
  have hrec := tendsto_nhds_unique (hω.comp (tendsto_add_atTop_nat 1)) h2
  have hnn : ∀ k, 0 ≤ genWinf a lam (shift k ω) := fun k ↦
    ge_of_tendsto' (hωk k) fun n ↦ genW_nonneg _ _ _ _
  rw [hrec, mul_eq_zero, or_iff_right (exp_pos _).ne',
    Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnn k]
  simp only [Finset.mem_range]

private lemma ae_genWinf_pos {a : ℝ} {u : PMF ℕ} (ha : 0 < a) (hm : 1 < offspringMean u)
    (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω → 0 < genWinf a (a * (offspringMean u - 1)) ω := by
  set lam := a * (offspringMean u - 1)
  set A := {ω : Noise | genWinf a lam ω = 0}
  have hAm : MeasurableSet A := measurable_genWinf a lam (measurableSet_singleton 0)
  set E : ℕ → Set Noise := fun n ↦ {ω | bornGen ω n = ∅}
  have hconv := ae_tendsto_genW ha hm h3
  have hshift : ∀ᵐ ω ∂noiseLaw u, ∀ k, Tendsto (fun n ↦ genW a lam n (shift k ω)) atTop
      (𝓝 (genWinf a lam (shift k ω))) := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_shift u k).quasiMeasurePreserving.ae
      (p := fun ω ↦ Tendsto (fun n ↦ genW a lam n ω) atTop (𝓝 (genWinf a lam ω)))
      (hconv.mono fun ω h ↦ h.1)
  have hAeq : A =ᵐ[noiseLaw u] {ω | ∀ k < offspring ω [], shift k ω ∈ A} := by
    filter_upwards [hconv, hshift] with ω hω hωk
    exact genWinf_eq_zero_iff_shift hω.1 hωk
  have hq_fix : noiseLaw u A = ∑' j, u j * noiseLaw u A ^ j := by
    conv_lhs => rw [measure_congr hAeq]
    rw [measure_forall_shift u hAm]
  have hE0 : E 0 = ∅ := by
    ext ω
    simp [E, bornGen]
  have hE_succ : ∀ n, E (n + 1) = {ω | ∀ k < offspring ω [], shift k ω ∈ E n} := by
    intro n
    ext ω
    simp only [E, Set.mem_ofPred_eq, bornGen_succ_eq_empty]
  set q := (noiseLaw u A).toReal
  set e : ℕ → ℝ := fun n ↦ (noiseLaw u (E n)).toReal
  have hq : ∑' j, (u j).toReal * q ^ j = q := by
    rw [← toReal_tsum_pmf_mul_pow, ← hq_fix]
  have he : ∀ n, e (n + 1) = ∑' j, (u j).toReal * e n ^ j := fun n ↦ by
    simp only [e]
    rw [hE_succ, measure_forall_shift u (measurableSet_bornGen_empty n),
      toReal_tsum_pmf_mul_pow]
  have he0 : e 0 = 0 := by simp [e, hE0]
  have hq1 : q < 1 := by
    have hne : noiseLaw u A ≠ 1 := by
      intro h1
      apply not_ae_genWinf_eq_zero ha hm h3
      rw [ae_iff]
      have : {ω | ¬ genWinf a lam ω = 0} = Aᶜ := rfl
      rw [this, measure_compl hAm (measure_ne_top _ _), h1, measure_univ, tsub_self]
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_strict_mono ENNReal.one_ne_top (lt_of_le_of_ne prob_le_one hne)
  have htend := tendsto_iterate_pgf hm ENNReal.toReal_nonneg hq1 hq he0 he
  have hbad : noiseLaw u {ω | Survives a ω ∧ genWinf a lam ω = 0} = 0 := by
    have hle : ∀ n, noiseLaw u {ω | Survives a ω ∧ genWinf a lam ω = 0} ≤
        ENNReal.ofReal (q - e n) := by
      intro n
      calc noiseLaw u {ω | Survives a ω ∧ genWinf a lam ω = 0} ≤ noiseLaw u (A \ E n) :=
            measure_mono fun ω hω ↦ ⟨hω.2, fun h ↦ not_survives_of_empty h hω.1⟩
        _ = noiseLaw u A - noiseLaw u (E n) :=
            measure_sdiff (fun ω hω ↦ genWinf_eq_zero_of_empty hω)
              (measurableSet_bornGen_empty n).nullMeasurableSet (measure_ne_top _ _)
        _ = ENNReal.ofReal (q - e n) := by
            rw [ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
              (measure_ne_top _ _), ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal (q - e n)) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto (q - q)).comp
        ((tendsto_const_nhds (x := q)).sub htend)
      rw [sub_self, ENNReal.ofReal_zero] at this
      exact this
    exact le_antisymm (ge_of_tendsto' hlim hle) zero_le
  have hgood : ∀ᵐ ω ∂noiseLaw u, ¬ (Survives a ω ∧ genWinf a lam ω = 0) :=
    ae_iff.2 (by simpa using hbad)
  filter_upwards [hconv, hgood] with ω hω hgω hs
  exact lt_of_le_of_ne (ge_of_tendsto' hω.1 fun n ↦ genW_nonneg _ _ _ _)
    fun h ↦ hgω ⟨hs, h.symm⟩

/-! ### The theorem -/

/-- **The hitting time of a large size is the deterministic approximation up to `o(1)`.** Let
`a > 0` be the rate of the exponential lifetimes and `u` an offspring law with mean
`m = offspringMean u > 1` and finite third moment (`∑_k k³ u_k` summable), and let
`λ = growthRate a u = a (m - 1)` and `Y = martingaleLimit a u ω`. Then for `noiseLaw u`-almost
every `ω` that survives,
`τ_N - λ⁻¹ ln(N / Y) → 0` as `N → ∞`, where `λ⁻¹ ln(N / Y)` is the time `t_N` at which
`Y e^{λ t} = N`.

Source: E. B. Gunnarsson, K. Leder and X. Zhang, Stoch. Process. Appl. 182 (2025) 104565,
arXiv:2307.03346, Eq. (4) and Proposition 1, Eq. (8). -/
public theorem hittingTime_sub_log_tendsto {a : ℝ} {u : PMF ℕ} (ha : 0 < a)
    (hm : 1 < offspringMean u) (h3 : Summable fun k : ℕ ↦ (k : ℝ) ^ 3 * (u k).toReal) :
    ∀ᵐ ω ∂noiseLaw u, Survives a ω →
      Tendsto (fun N : ℕ ↦
          hittingTime a ω N - Real.log (N / martingaleLimit a u ω) / growthRate a u) atTop
        (𝓝 0) := by
  filter_upwards [ae_finite_births_le ha (summable_offspring hm), ae_tendsto_popSize ha hm h3,
    ae_genWinf_pos ha hm h3] with ω hfin hlim hpos hsurv
  have hbound (T : ℝ) : ∃ M : ℕ, ∀ t, 0 ≤ t → t ≤ T → popSize a ω t ≤ M := by
    refine ⟨{c : Individual | IsBorn ω c ∧ birthTime a ω c ≤ T}.ncard, fun t _ ht ↦ ?_⟩
    unfold popSize
    exact Set.ncard_le_ncard (fun _ hc ↦ ⟨hc.1, hc.2.1.trans ht⟩) (hfin T)
  exact hittingTime_sub_log_tendsto_of_tendsto (mul_pos ha (sub_pos.2 hm)) (hpos hsurv) hbound
    hlim

end WantedExt.Biology.CancerGenomics.ExponentialPopulationSFSWanted
