/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.StochasticCRNRegeneration

/-!
# Non-explosion from a finite invariant measure of the jump chain

Let `S` be countable, let `P : S → PMF S` be a jump kernel and `q > 0` holding rates, and run the
jump–hold chain `StochasticCRNNonExplosion.JumpHold` (jump times `T n = ∑_{k < n} E k / q (Y k)`).
If the jump chain has a **finite invariant measure** `μ` (`∑_x μ x P x y = μ y`, `∑ μ < ∞`), then
from every state `x₀` with `μ x₀ ≠ 0` the chain is non-explosive: almost surely `T n → ∞`
(`JumpHold.ae_tendsto_jumpTime_of_invariant`). No condition on the rates `q` beyond positivity is
needed.

Two consequences (Anderson–Cappelletti–Koyama–Kurtz 2018):

* `ae_tendsto_jumpTime_of_stationary` (in
  `WantedExt.Biology.Biophysics.ComplexBalancedNonExplosionWanted`): if a probability `π` is a
  constant solution of the forward equation of the rates `q(x, y)` and `∑ π(x) q(x) < ∞`, the
  chain is non-explosive from every state in the support of `π` (Theorem 2). The invariant
  measure is `π(x) · holdRate(x)`, where the holding rate is the total rate `q(x)` padded to `1`
  at absorbing states.
* `ae_tendsto_jumpTime_of_isComplexBalanced` (same file): complex-balanced stochastic
  mass-action systems are non-explosive from every state (Theorem 3). The invariant measure is
  the product-form Poisson weight times the holding rate
  (`StochasticCRNRegeneration.tsum_poissonWeight_mul_holdRate_mul_jumpPMF`), positive
  everywhere.

## Proof outline

Let `u_n(x) = E_x[e^{-T_n}]`. The first-step decomposition and the Laplace transform of the
`Exp(1)` clock give `u_{n+1}(x) = a(x) · ∑_y P x y u_n(y)` with `a = q / (q + 1) < 1`. The
limit `w = inf_n u_n = E_x[e^{-sup T_n}]` (monotone convergence) satisfies `w = a · P w`. Pairing
with `μ`: invariance gives `μ(P w) = μ(w) = μ(a · P w)`, so `μ((1 - a) · P w) = 0` (all terms
are finite since `w ≤ 1` and `μ` is finite). At `x₀`, `μ x₀ ≠ 0` and `a x₀ < 1` force
`P w (x₀) = 0`, hence `w(x₀) = 0`: `e^{-sup T_n} = 0` almost surely.

This route differs from the source's (which bounds the expected number of jumps of the
stationary process in finite time); it is the potential-theoretic form of the classical fact
that a jump chain with a finite invariant measure returns infinitely often.

## References

* D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, *Non-explosivity of stochastically
  modeled reaction networks that are complex balanced*, Bull. Math. Biol. 80 (2018) 2561–2579,
  Theorems 2 and 3.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §2.7 (explosion and the
  equation `w = (q / (q + 1)) P w`).
-/

@[expose] public section

open Finset MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Biology.Dynamics.StochasticCRNStationaryNonExplosion

open MathlibExt.Biology.Dynamics
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

namespace JumpHold

open StochasticCRNNonExplosion.JumpHold

variable {S : Type*}

/-- The discount `e^{-T_n}` of the chain started at `x`, as the stopped discounted process with
`V = 1`, `c = 1` and no stopping set. -/
noncomputable def discount (q : S → ℝ) (n : ℕ) (x : S) (ω : ℕ → (S → S) × ℝ) : ℝ≥0∞ :=
  discountedStop q 1 1 ∅ n x ω

theorem discount_eq (q : S → ℝ) (n : ℕ) (x : S) (ω : ℕ → (S → S) × ℝ) :
    discount q n x ω = ENNReal.ofReal (Real.exp (-jumpTime q x ω n)) := by
  rw [discount, discountedStop_eq_of_forall_notMem n x ω fun j _ => Set.notMem_empty _]
  simp

variable [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] {P : S → PMF S}
  {q : S → ℝ}

theorem measurable_discount (n : ℕ) (x : S) : Measurable fun ω => discount q n x ω :=
  measurable_discountedStop n x

/-- **First-step recursion of the Laplace functional**: `u_{n+1}(x) = (∑_y P x y u_n(y)) · q(x) /
(q(x) + 1)`, where `u_n(x) = E_x[e^{-T_n}]`. -/
theorem lintegral_discount_succ (hq : ∀ x, 0 < q x) (n : ℕ) (x : S) :
    ∫⁻ ω, discount q (n + 1) x ω ∂inputMeasure P =
      (∫⁻ y, (∫⁻ ω, discount q n y ω ∂inputMeasure P) ∂(P x).toMeasure) *
        ENNReal.ofReal (q x / (q x + 1)) := by
  classical
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  set U : S → ℝ≥0∞ := fun y => ∫⁻ ω, discount q n y ω ∂inputMeasure P with hU
  set g : ℝ → ℝ≥0∞ := fun e => ENNReal.ofReal (Real.exp (-(1 * (e / q x)))) with hg_def
  set F : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) → ℝ≥0∞ :=
    fun p => g p.1.2 * discount q n (p.1.1 x) p.2 with hF_def
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    (((measurable_id.div_const _).const_mul 1).neg))
  have hFm : Measurable F := by
    have hD : Measurable fun p : S × (ℕ → (S → S) × ℝ) => discount q n p.1 p.2 :=
      measurable_from_prod_countable_right fun y => measurable_discount n y
    refine (hgm.comp (measurable_fst.snd)).mul (hD.comp (Measurable.prodMk ?_ measurable_snd))
    exact (measurable_pi_apply x).comp measurable_fst.fst
  have hmap : Measurable fun ω : ℕ → (S → S) × ℝ => (ω 0, ctmcShift 1 ω) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (1 + j))
  have heq : ∫⁻ ω, discount q (n + 1) x ω ∂inputMeasure P =
      ∫⁻ p, F p ∂(stepMeasure P).prod (inputMeasure P) := by
    rw [← inputMeasure_map_first, lintegral_map hFm hmap]
    exact lintegral_congr fun ω => by simp [discount, discountedStop, F, g]
  rw [heq, lintegral_prod _ hFm.aemeasurable]
  have hstep : ∀ a : (S → S) × ℝ, ∫⁻ ω', F (a, ω') ∂inputMeasure P = U (a.1 x) * g a.2 := by
    intro a
    simp only [F, U]
    rw [lintegral_const_mul _ (measurable_discount n _), mul_comm]
  calc ∫⁻ a, ∫⁻ ω', F (a, ω') ∂inputMeasure P ∂stepMeasure P
      = ∫⁻ a, U (a.1 x) * g a.2 ∂stepMeasure P := lintegral_congr hstep
    _ = (∫⁻ f, U (f x) ∂Measure.infinitePi fun y => (P y).toMeasure) *
          ∫⁻ e, g e ∂expMeasure 1 :=
        lintegral_prod_mul (f := fun f : S → S => U (f x))
          ((measurable_of_countable U).comp
            (measurable_pi_apply x : Measurable fun f : S → S => f x)).aemeasurable
          hgm.aemeasurable
    _ = (∫⁻ y, U y ∂(P x).toMeasure) * ENNReal.ofReal (q x / (q x + 1)) := by
        congr 1
        · rw [← Measure.infinitePi_map_eval (fun y => (P y).toMeasure) x,
            lintegral_map (measurable_of_countable U) (measurable_pi_apply x)]
        · have hqx := hq x
          have h := lintegral_exp_neg_mul_expMeasure_one (div_nonneg zero_le_one hqx.le)
          have hg' : g = fun e => ENNReal.ofReal (Real.exp (-(1 / q x * e))) := by
            funext e; simp only [g]; ring_nf
          rw [hg', h]
          congr 1
          field_simp

/-- **Non-explosion from a finite invariant measure of the jump chain.** Let `S` be countable
with measurable singletons, `q > 0`, and let `μ` be an invariant measure of the jump kernel `P`
(`∑_x μ x P x y = μ y` for every `y`) of finite total mass. Then from every `x₀` with
`μ x₀ ≠ 0`, almost surely the jump times of the jump–hold chain tend to `∞`. -/
theorem ae_tendsto_jumpTime_of_invariant (hq : ∀ x, 0 < q x) {μ : S → ℝ≥0∞}
    (hμ : ∀ y, ∑' x, μ x * P x y = μ y) (hfin : ∑' x, μ x ≠ ∞) {x₀ : S} (hx₀ : μ x₀ ≠ 0) :
    ∀ᵐ ω ∂inputMeasure P, Tendsto (jumpTime q x₀ ω) atTop atTop := by
  classical
  set U : ℕ → S → ℝ≥0∞ := fun n y => ∫⁻ ω, discount q n y ω ∂inputMeasure P with hU
  set a : S → ℝ≥0∞ := fun x => ENNReal.ofReal (q x / (q x + 1)) with ha
  -- monotonicity of the jump times
  have hmono : ∀ y ω, (∀ k, 0 ≤ (ω k).2) → Monotone (jumpTime q y ω) := by
    intro y ω hω
    refine monotone_nat_of_le_succ fun n => ?_
    rw [jumpTime, jumpTime, sum_range_succ]
    have : 0 ≤ holdingTime q y ω n := div_nonneg (hω n) (hq _).le
    linarith
  have hmono_ae : ∀ y, ∀ᵐ ω ∂inputMeasure P, ∀ n, discount q (n + 1) y ω ≤ discount q n y ω := by
    intro y
    filter_upwards [ae_clock_nonneg P] with ω hω n
    rw [discount_eq, discount_eq]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hmono y ω hω n.le_succ)))
  have hle_one : ∀ n y, U n y ≤ 1 := by
    intro n y
    calc U n y ≤ ∫⁻ _, 1 ∂inputMeasure P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_clock_nonneg P] with ω hω
          rw [discount_eq]
          refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
          linarith [jumpTime_nonneg hq hω (x := y) (n := n)]
      _ = 1 := by simp
  have hU_anti : Antitone U := by
    refine antitone_nat_of_succ_le fun n y => ?_
    exact lintegral_mono_ae ((hmono_ae y).mono fun ω h => h n)
  -- the limit `w = inf_n u_n`
  set w : S → ℝ≥0∞ := fun y => ⨅ n, U n y with hw
  have hw_int : ∀ y, ∫⁻ ω, ⨅ n, discount q n y ω ∂inputMeasure P = w y := fun y =>
    lintegral_iInf_ae (fun n => measurable_discount n y)
      (fun n => (hmono_ae y).mono fun ω h => h n) ((hle_one 0 y).trans_lt ENNReal.one_lt_top).ne
  have hw_le : ∀ y, w y ≤ 1 := fun y => (iInf_le _ 0).trans (hle_one 0 y)
  set Pw : S → ℝ≥0∞ := fun y => ∫⁻ z, w z ∂(P y).toMeasure with hPw
  have hPw_tsum : ∀ y, Pw y = ∑' z, w z * P y z := by
    intro y
    simp only [Pw]
    rw [lintegral_countable']
    congr 1 with z
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]
  have hw_eq : ∀ y, w y = Pw y * a y := by
    intro y
    have h1 : w y = ⨅ n, U (n + 1) y :=
      le_antisymm (le_iInf fun n => iInf_le _ (n + 1))
        (le_iInf fun n => iInf_le_of_le n (hU_anti n.le_succ y))
    have hrec : ∀ n, U (n + 1) y = (∫⁻ z, U n z ∂(P y).toMeasure) * a y := fun n =>
      lintegral_discount_succ hq n y
    have ha0 : a y ≠ 0 := by
      simp only [a, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have := hq y
      positivity
    rw [h1, funext hrec, ← ENNReal.iInf_mul_of_ne ha0 ENNReal.ofReal_ne_top]
    congr 1
    simp only [Pw, w]
    rw [lintegral_iInf (fun n => measurable_of_countable _) hU_anti]
    exact ((lintegral_mono fun z => hle_one 0 z).trans_lt (by simp)).ne
  -- pairing with the invariant measure
  have ha_le : ∀ y, a y ≤ 1 := fun y => by
    simp only [a]
    refine ENNReal.ofReal_le_one.2 ?_
    have := hq y
    rw [div_le_one (by linarith)]
    linarith
  have ha_lt : a x₀ < 1 := by
    simp only [a]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    have := hq x₀
    rw [div_lt_one (by linarith)]
    linarith
  have hinv : ∑' y, μ y * Pw y = ∑' z, μ z * w z := by
    simp_rw [hPw_tsum, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    congr 1 with z
    rw [← hμ z, ← ENNReal.tsum_mul_right]
    congr 1 with y
    ring
  have hsplit : ∑' y, μ y * Pw y = ∑' y, μ y * Pw y * a y + ∑' y, μ y * Pw y * (1 - a y) := by
    rw [← tsum_add]
    congr 1 with y
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add (Pw y), add_tsub_cancel_of_le (ha_le y), mul_one]
  have hX : ∑' y, μ y * Pw y * a y = ∑' z, μ z * w z := by
    congr 1 with y
    rw [hw_eq y, mul_assoc]
  have hfin' : ∑' z, μ z * w z ≠ ∞ :=
    ne_top_of_le_ne_top hfin (tsum_le_tsum fun z => mul_le_of_le_one_right' (hw_le z))
  have hY : ∑' y, μ y * Pw y * (1 - a y) = 0 := by
    rw [hinv, hX] at hsplit
    have h2 : ∑' z, μ z * w z + ∑' y, μ y * Pw y * (1 - a y) = ∑' z, μ z * w z + 0 := by
      rw [add_zero]; exact hsplit.symm
    exact (ENNReal.add_right_inj hfin').1 h2
  have hPw0 : Pw x₀ = 0 := by
    have h := tsum_eq_zero_iff.1 hY x₀
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hx₀
      · exact h
    · exact absurd (tsub_eq_zero_iff_le.1 h) (not_le.2 ha_lt)
  have hw0 : w x₀ = 0 := by rw [hw_eq, hPw0, zero_mul]
  -- conclusion
  have hae : ∀ᵐ ω ∂inputMeasure P, ⨅ n, discount q n x₀ ω = 0 := by
    rw [← hw_int, lintegral_eq_zero_iff (Measurable.iInf fun n => measurable_discount n x₀)]
      at hw0
    exact hw0
  filter_upwards [hae, ae_clock_nonneg P] with ω hω hE
  refine tendsto_atTop_atTop_of_monotone (hmono x₀ ω hE) fun b => ?_
  have : ⨅ n, discount q n x₀ ω < ENNReal.ofReal (Real.exp (-b)) := by
    rw [hω, ENNReal.ofReal_pos]
    exact Real.exp_pos _
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 this
  rw [discount_eq, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at hn
  exact ⟨n, by linarith⟩

end JumpHold

open ComplexBalanced StochasticCRNRegeneration

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Complex-balanced stochastic mass-action systems are non-explosive** (Anderson–Cappelletti–
Koyama–Kurtz 2018, Theorem 3). If all rate constants are positive and the deterministic
mass-action system is complex balanced at some positive `c`, then the stochastic mass-action
chain is non-explosive from every initial state: the product-form Poisson weight times the
holding rate is a finite invariant measure of its jump kernel, positive everywhere. -/
theorem ae_tendsto_jumpTime_of_isComplexBalanced (N : ReactionNetwork S ρ)
    {κ : ρ → ℝ} (hκ : ∀ r, 0 < κ r) {c : S → ℝ} (hc : ∀ s, 0 < c s)
    (hcb : N.IsComplexBalanced κ c) (x₀ : S → ℕ) :
    ∀ᵐ ω ∂(massAction N κ fun r => (hκ r).le).inputMeasure,
      Tendsto ((massAction N κ fun r => (hκ r).le).jumpTime x₀ ω) atTop atTop := by
  set M := massAction N κ fun r => (hκ r).le
  have hc0 : ∀ s, 0 ≤ c s := fun s => (hc s).le
  exact JumpHold.ae_tendsto_jumpTime_of_invariant (P := M.jumpPMF) (q := M.holdRate)
    M.holdRate_pos
    (μ := fun x => ENNReal.ofReal (SystemsBiology.poissonWeight c x) *
      ENNReal.ofReal (M.holdRate x))
    (tsum_poissonWeight_mul_holdRate_mul_jumpPMF N _ hcb hc0)
    (tsum_ofReal_poissonWeight_mul_holdRate_ne_top N _ hc0)
    (mul_ne_zero (ENNReal.ofReal_pos.2 (StochasticCRNErgodicity.poissonWeight_pos hc x₀)).ne'
      (ENNReal.ofReal_pos.2 (M.holdRate_pos x₀)).ne')

end MathlibExt.Biology.Dynamics.StochasticCRNStationaryNonExplosion
