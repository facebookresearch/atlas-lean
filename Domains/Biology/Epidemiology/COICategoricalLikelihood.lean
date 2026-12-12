/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Categorical likelihood for complexity of infection and allele frequencies

At a biallelic locus the lineages within a host are independent draws from one population.
Their true call is minor-only, mixed, or major-only. A second, conditional law describes errors
in reading that call. Marginalizing over the true call gives the likelihood factor for one
host and one locus; independent hosts and loci give a product of such factors.

The likelihood is a sampling law on call panels for fixed parameters, not a posterior on the
parameters. The identifiability result compares exact laws, not individual observations.

Source: H.-H. Chang et al., *THE REAL McCOIL: A method for the concurrent estimation of the
complexity of infection and SNP allele frequency for malaria parasites*, PLoS Comput. Biol. 13
(2017), e1005348, Materials and methods, “Categorical method”, Eqs. (1)–(2) and Table 1.
-/

@[expose] public section

namespace Domains.Biology.Epidemiology.COICategoricalLikelihood

/-- The categorical calls `0` (minor only), `0.5` (both alleles) and `1` (major only)
from Chang et al., “Categorical method”. -/
inductive Call where
  | minor | mixed | major
  deriving DecidableEq

instance instFintypeCall : Fintype Call where
  elems := {.minor, .mixed, .major}
  complete c := by cases c <;> simp

private theorem sum_call {R : Type*} [AddCommMonoid R] (f : Call → R) :
    ∑ c, f c = f .minor + f .mixed + f .major := by
  change ∑ c ∈ ({.minor, .mixed, .major} : Finset Call), f c = _
  simp [add_assoc]

/-- For `m ≥ 1` independent lineages and major-allele frequency `p ∈ [0,1]`, the true
minor-only, mixed and major-only calls have masses `(1-p)^m`, `1-p^m-(1-p)^m` and `p^m`,
respectively (Chang et al., Eq. (2)). -/
noncomputable def trueProb (m : ℕ+) (p : ℝ) : Call → ℝ
  | .minor => (1 - p) ^ (m : ℕ)
  | .mixed => 1 - p ^ (m : ℕ) - (1 - p) ^ (m : ℕ)
  | .major => p ^ (m : ℕ)

/-- `callError e₁ e₂ truth observed` is Table 1 of Chang et al. A true homozygote is reported
as itself with probability `1-e₁` and as mixed with probability `e₁`, never as the opposite
homozygote. A true mixed call remains mixed with probability `1-e₂` and becomes each homozygote
with probability `e₂/2`. The two error rates each range independently over `[0,1]`. -/
noncomputable def callError (e₁ e₂ : ℝ) : Call → Call → ℝ
  | .minor, .minor | .major, .major => 1 - e₁
  | .minor, .mixed | .major, .mixed => e₁
  | .mixed, .minor | .mixed, .major => e₂ / 2
  | .mixed, .mixed => 1 - e₂
  | .minor, .major | .major, .minor => 0

/-- The probability of observed call `o` is `∑ b, P(o | b) P(b | m,p)` over the three
true calls `b`, for positive COI `m` and `p,e₁,e₂ ∈ [0,1]` (Chang et al., Eq. (1)). -/
noncomputable def observedProb (m : ℕ+) (p e₁ e₂ : ℝ) (o : Call) : ℝ :=
  ∑ b, callError e₁ e₂ b o * trueProb m p b

/-- The categorical likelihood `L(M,P | B)` is `∏ i, ∏ j, ∑ b, P(Bᵢⱼ | b) P(b | Mᵢ,Pⱼ)`.
Here `Mᵢ ≥ 1` counts lineages in host `i`, `Pⱼ` is the major-allele frequency at locus `j`,
and `Bᵢⱼ` is the observed call. Hosts, loci and within-host draws are independent; frequencies
and error rates lie in `[0,1]`. An empty host or locus panel has likelihood one.
Source: Chang et al., “Categorical method”, Eqs. (1)–(2) and Table 1. -/
noncomputable def likelihood {n k : ℕ} (M : Fin n → ℕ+) (P : Fin k → ℝ) (e₁ e₂ : ℝ)
    (B : Fin n → Fin k → Call) : ℝ :=
  ∏ i, ∏ j, observedProb (M i) (P j) e₁ e₂ (B i j)

theorem trueProb_nonneg (m : ℕ+) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (b : Call) :
    0 ≤ trueProb m p b := by
  have hq := sub_nonneg.mpr hp.2
  cases b with
  | minor => exact pow_nonneg hq _
  | major => exact pow_nonneg hp.1 _
  | mixed =>
    have ha := pow_le_of_le_one hp.1 hp.2 m.pos.ne'
    have hb := pow_le_of_le_one hq (sub_le_self 1 hp.1) m.pos.ne'
    dsimp [trueProb]
    linarith

@[simp] theorem sum_trueProb (m : ℕ+) (p : ℝ) : ∑ b, trueProb m p b = 1 := by
  rw [sum_call]
  dsimp [trueProb]
  ring

theorem callError_nonneg {e₁ e₂ : ℝ} (h₁ : e₁ ∈ Set.Icc 0 1) (h₂ : e₂ ∈ Set.Icc 0 1)
    (b o : Call) : 0 ≤ callError e₁ e₂ b o := by
  cases b <;> cases o <;> dsimp [callError] <;>
    first | exact sub_nonneg.mpr h₁.2 | exact sub_nonneg.mpr h₂.2 | exact h₁.1
          | exact div_nonneg h₂.1 (by norm_num) | exact le_rfl

@[simp] theorem sum_callError (e₁ e₂ : ℝ) (b : Call) : ∑ o, callError e₁ e₂ b o = 1 := by
  rw [sum_call]
  cases b <;> dsimp [callError] <;> ring

/-- The three observed masses written without the sum over latent calls. If `a,h,b` are the
true minor, mixed and major masses, they are `(1-e₁)a+e₂h/2`, `e₁(a+b)+(1-e₂)h`,
and `(1-e₁)b+e₂h/2`, respectively (derived from Chang et al., Eqs. (1)–(2), Table 1). -/
theorem observedProb_eq (m : ℕ+) (p e₁ e₂ : ℝ) (o : Call) :
    observedProb m p e₁ e₂ o = match o with
      | .minor => (1 - e₁) * trueProb m p .minor + e₂ / 2 * trueProb m p .mixed
      | .mixed => e₁ * (trueProb m p .minor + trueProb m p .major) +
          (1 - e₂) * trueProb m p .mixed
      | .major => (1 - e₁) * trueProb m p .major + e₂ / 2 * trueProb m p .mixed := by
  rw [observedProb, sum_call]
  cases o <;> simp [callError] <;> ring

theorem observedProb_nonneg (m : ℕ+) {p e₁ e₂ : ℝ} (hp : p ∈ Set.Icc 0 1)
    (h₁ : e₁ ∈ Set.Icc 0 1) (h₂ : e₂ ∈ Set.Icc 0 1) (o : Call) :
    0 ≤ observedProb m p e₁ e₂ o :=
  Finset.sum_nonneg fun b _ => mul_nonneg (callError_nonneg h₁ h₂ b o) (trueProb_nonneg m hp b)

@[simp] theorem sum_observedProb (m : ℕ+) (p e₁ e₂ : ℝ) : ∑ o, observedProb m p e₁ e₂ o = 1 := by
  simp only [observedProb, Finset.sum_comm (f := fun o b : Call =>
    callError e₁ e₂ b o * trueProb m p b), ← Finset.sum_mul, sum_callError, one_mul, sum_trueProb]

theorem likelihood_nonneg {n k : ℕ} (M : Fin n → ℕ+) {P : Fin k → ℝ} {e₁ e₂ : ℝ}
    (hP : ∀ j, P j ∈ Set.Icc 0 1) (h₁ : e₁ ∈ Set.Icc 0 1) (h₂ : e₂ ∈ Set.Icc 0 1)
    (B : Fin n → Fin k → Call) : 0 ≤ likelihood M P e₁ e₂ B :=
  Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
    observedProb_nonneg (M i) (hP j) h₁ h₂ (B i j)

/-- Summing the likelihood over every categorical call panel gives one (derived here). -/
@[simp] theorem sum_likelihood {n k : ℕ} (M : Fin n → ℕ+) (P : Fin k → ℝ) (e₁ e₂ : ℝ) :
    ∑ B, likelihood M P e₁ e₂ B = 1 := by
  classical
  unfold likelihood
  rw [← Fintype.prod_sum (fun i (row : Fin k → Call) =>
    ∏ j, observedProb (M i) (P j) e₁ e₂ (row j))]
  have row_sum (i : Fin n) : (∑ row : Fin k → Call,
      ∏ j, observedProb (M i) (P j) e₁ e₂ (row j)) = 1 := by
    rw [← Fintype.prod_sum (fun j b => observedProb (M i) (P j) e₁ e₂ b)]
    simp
  simp [row_sum]

@[simp] theorem observedProb_zero_errors (m : ℕ+) (p : ℝ) (o : Call) :
    observedProb m p 0 0 o = trueProb m p o := by
  rw [observedProb_eq]
  cases o <;> simp

theorem observedProb_one_lineage (p e₁ e₂ : ℝ) (o : Call) :
    observedProb 1 p e₁ e₂ o = match o with
      | .minor => (1 - e₁) * (1 - p)
      | .mixed => e₁
      | .major => (1 - e₁) * p := by
  rw [observedProb_eq]
  cases o <;> simp [trueProb]

@[simp] theorem observedProb_freq_zero (m : ℕ+) (e₁ e₂ : ℝ) (o : Call) :
    observedProb m 0 e₁ e₂ o = callError e₁ e₂ .minor o := by
  rw [observedProb, sum_call]
  simp [trueProb, zero_pow m.pos.ne']

@[simp] theorem observedProb_freq_one (m : ℕ+) (e₁ e₂ : ℝ) (o : Call) :
    observedProb m 1 e₁ e₂ o = callError e₁ e₂ .major o := by
  rw [observedProb, sum_call]
  simp [trueProb, zero_pow m.pos.ne']

/-- At a fixed polymorphic locus (`0 < p < 1`), true heterozygosity strictly increases with
positive COI. This follows from the strict decrease of both homozygote powers in Eq. (2). -/
theorem trueProb_mixed_strictMono {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    StrictMono (fun m => trueProb m p .mixed) := by
  intro m n hmn
  have h : (m : ℕ) < (n : ℕ) := hmn
  have ha := pow_right_strictAnti₀ hp.1 hp.2 h
  have hb := pow_right_strictAnti₀ (sub_pos.mpr hp.2) (sub_lt_self 1 hp.1) h
  dsimp [trueProb]
  linarith

theorem observedProb_mixed (m : ℕ+) (p e₁ e₂ : ℝ) :
    observedProb m p e₁ e₂ .mixed = e₁ + (1 - e₁ - e₂) * trueProb m p .mixed := by
  rw [observedProb_eq]
  dsimp [trueProb]
  ring

/-- For `0 < p < 1`, a larger COI increases the observed mixed-call probability exactly when
`e₁ + e₂ < 1` (derived here). No such restriction is needed for probability normalization. -/
theorem observedProb_mixed_lt_iff {m n : ℕ+} (hmn : m < n) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (e₁ e₂ : ℝ) : observedProb m p e₁ e₂ .mixed < observedProb n p e₁ e₂ .mixed ↔
      e₁ + e₂ < 1 := by
  rw [observedProb_mixed, observedProb_mixed, add_lt_add_iff_left]
  have h := trueProb_mixed_strictMono hp hmn
  constructor
  · intro hlt
    by_contra! hn
    exact (not_lt_of_ge (mul_le_mul_of_nonpos_left h.le (by linarith))) hlt
  · intro hs
    exact mul_lt_mul_of_pos_left h (by linarith)

private theorem not_lt_coi_of_equal_powers {m n : ℕ+} {p q : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (ha : p ^ (m : ℕ) = q ^ (n : ℕ)) (hb : (1 - p) ^ (m : ℕ) = (1 - q) ^ (n : ℕ)) :
    ¬ m < n := by
  intro hmn
  have h : (m : ℕ) < (n : ℕ) := hmn
  have hq' : 1 - q ∈ Set.Ioo 0 1 := ⟨sub_pos.mpr hq.2, sub_lt_self 1 hq.1⟩
  have h₁ := lt_of_pow_lt_pow_left₀ (m : ℕ) hq.1.le
    (ha.trans_lt (pow_right_strictAnti₀ hq.1 hq.2 h))
  have h₂ := lt_of_pow_lt_pow_left₀ (m : ℕ) hq'.1.le
    (hb.trans_lt (pow_right_strictAnti₀ hq'.1 hq'.2 h))
  linarith

/-- **Identifiability from the categorical law.** For the same known error rates with `e₁ ≠ 1`
and `e₁ + e₂ ≠ 1`, equality of all three labeled observed masses at two positive COIs and
interior frequencies forces both the COIs and the frequencies to agree. Derived here from the
marginal formula; this does not assert exact recovery from a finite sample. -/
theorem identifiable_of_observedProb_eq {m n : ℕ+} {p q e₁ e₂ : ℝ}
    (hp : p ∈ Set.Ioo 0 1) (hq : q ∈ Set.Ioo 0 1) (h₁ : e₁ ≠ 1) (hs : e₁ + e₂ ≠ 1)
    (h : observedProb m p e₁ e₂ = observedProb n q e₁ e₂) : m = n ∧ p = q := by
  have hmix := congrFun h .mixed
  simp only [observedProb_mixed, add_right_inj] at hmix
  have hnz : 1 - e₁ - e₂ ≠ 0 := by intro he; apply hs; linarith
  have ht := mul_left_cancel₀ hnz hmix
  have hmaj := congrFun h .major
  simp only [observedProb_eq, ht, add_left_inj] at hmaj
  have ha := mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm h₁)) hmaj
  change p ^ (m : ℕ) = q ^ (n : ℕ) at ha
  have hb : (1 - p) ^ (m : ℕ) = (1 - q) ^ (n : ℕ) := by
    dsimp [trueProb] at ht
    linarith only [ht, ha]
  have hmn := le_antisymm (le_of_not_gt (not_lt_coi_of_equal_powers hp ha.symm hb.symm))
    (le_of_not_gt (not_lt_coi_of_equal_powers hq ha hb))
  subst n
  exact ⟨rfl, (pow_left_inj₀ hp.1.le hq.1.le m.pos.ne').mp ha⟩

/-! ## Uniform-prior posterior and coordinatewise Metropolis–Hastings updates -/

/-- A proposed parameter vector `(M, P, e₁, e₂)`: one lineage count per host, one frequency
per locus and two readout error rates. Proposals outside the prior support are representable;
in particular, decrementing a count of one proposes zero rather than one. -/
structure Parameters (n k : ℕ) where
  coi : Fin n → ℕ
  freq : Fin k → ℝ
  homoError : ℝ
  mixedError : ℝ

/-- The support in Chang et al., S1 File, Text A: `1 ≤ Mᵢ ≤ cap` for every host, and every
`Pⱼ`, `e₁` and `e₂` in `[0,1]`. Fixed errors restrict the model to a slice of this support. -/
def Parameters.InPriorSupport {n k : ℕ} (x : Parameters n k) (cap : ℕ+) : Prop :=
  (∀ i, 0 < x.coi i ∧ x.coi i ≤ (cap : ℕ)) ∧ (∀ j, x.freq j ∈ Set.Icc 0 1) ∧
    x.homoError ∈ Set.Icc 0 1 ∧ x.mixedError ∈ Set.Icc 0 1

/-- The unnormalized posterior weight relative to counting measure for COIs and Lebesgue
measure for the continuous parameters is `L(M,P | B; e₁,e₂) / cap^n` on the prior support,
zero outside. Each of the `n` independent uniform counts contributes `1/cap`; each uniform
unit-interval density contributes one. This is not divided by the data evidence.
Source: Chang et al., S1 File, Text A, “Sampling procedure for categorical method”. -/
noncomputable def posteriorWeight {n k : ℕ} (cap : ℕ+)
    (B : Fin n → Fin k → Call) (x : Parameters n k) : ℝ := by
  classical
  exact if x.InPriorSupport cap then
    likelihood (fun i => (x.coi i).toPNat') x.freq x.homoError x.mixedError B / (cap : ℝ) ^ n
  else 0

theorem posteriorWeight_nonneg {n k : ℕ} (cap : ℕ+)
    (B : Fin n → Fin k → Call) (x : Parameters n k) :
    0 ≤ posteriorWeight cap B x := by
  unfold posteriorWeight
  split
  · rename_i hx
    exact div_nonneg (likelihood_nonneg _ hx.2.1 hx.2.2.1 hx.2.2.2 B) (by positivity)
  · exact le_rfl

/-- The acceptance probability for a symmetric proposal from `x` to `y`. In Chang et al.,
S1 File, Text A, Eqs. (s2)–(s4), one coordinate changes at a time: an equiprobable `±1` COI
step, or a centered normal increment (variance `0.1` for a frequency, `0.0001` for an error).
Given such a proposal and positive current weight, the probability is `min(1, w(y)/w(x))`.
Zero-weight proposals are rejected; from zero weight we use the convention of accepting a
positive-weight proposal. This defines acceptance conditional on a proposal, not its generation. -/
noncomputable def mhAcceptance {n k : ℕ} (cap : ℕ+)
    (B : Fin n → Fin k → Call) (x y : Parameters n k) : ℝ :=
  if posteriorWeight cap B y = 0 then 0
  else if posteriorWeight cap B x ≤ posteriorWeight cap B y then 1
  else posteriorWeight cap B y / posteriorWeight cap B x

theorem mhAcceptance_eq_min {n k : ℕ} (cap : ℕ+)
    (B : Fin n → Fin k → Call) (x y : Parameters n k)
    (hx : 0 < posteriorWeight cap B x) : mhAcceptance cap B x y =
      min 1 (posteriorWeight cap B y / posteriorWeight cap B x) := by
  by_cases hy : posteriorWeight cap B y = 0
  · simp [mhAcceptance, hy]
  by_cases hxy : posteriorWeight cap B x ≤ posteriorWeight cap B y
  · simp [mhAcceptance, hy, hxy, min_eq_left ((one_le_div hx).mpr hxy)]
  · simp [mhAcceptance, hy, hxy, min_eq_right ((div_le_one hx).mpr (le_of_not_ge hxy))]

/-- On support the prior constants cancel, so the acceptance probability is the ratio of the
proposed and current *likelihoods*, capped at one, when the current weight is positive. -/
theorem mhAcceptance_eq_likelihood_ratio {n k : ℕ} (cap : ℕ+)
    (B : Fin n → Fin k → Call)
    {x y : Parameters n k} (hx : x.InPriorSupport cap) (hy : y.InPriorSupport cap)
    (hw : 0 < posteriorWeight cap B x) : mhAcceptance cap B x y = min 1
      (likelihood (fun i => (y.coi i).toPNat') y.freq y.homoError y.mixedError B /
        likelihood (fun i => (x.coi i).toPNat') x.freq x.homoError x.mixedError B) := by
  rw [mhAcceptance_eq_min cap B x y hw]
  simp only [posteriorWeight, ite_eq_left hx, ite_eq_left hy]
  rw [div_div_div_cancel_right₀ (show (cap : ℝ) ^ n ≠ 0 by positivity)]

@[simp] theorem mhAcceptance_of_outside {n k : ℕ} (cap : ℕ+)
    (B : Fin n → Fin k → Call)
    (x : Parameters n k) {y : Parameters n k} (hy : ¬ y.InPriorSupport cap) :
    mhAcceptance cap B x y = 0 := by simp [mhAcceptance, posteriorWeight, hy]

theorem mhAcceptance_mem_Icc {n k : ℕ} (cap : ℕ+)
    (B : Fin n → Fin k → Call) (x y : Parameters n k) :
    mhAcceptance cap B x y ∈ Set.Icc 0 1 := by
  unfold mhAcceptance
  split
  · exact ⟨le_rfl, zero_le_one⟩
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · rename_i hxy
    have hlt := lt_of_not_ge hxy
    have hpos := (posteriorWeight_nonneg cap B y).trans_lt hlt
    exact ⟨div_nonneg (posteriorWeight_nonneg cap B y) hpos.le, (div_le_one hpos).mpr hlt.le⟩

/-- For the symmetric coordinate proposals, the accepted forward and reverse target weights
agree: `w(x) α(x,y) = w(y) α(y,x)`. Multiplying both sides by their common proposal mass or
density yields the pointwise detailed-balance identity (derived here). -/
theorem mhAcceptance_balance {n k : ℕ} (cap : ℕ+)
    (B : Fin n → Fin k → Call) (x y : Parameters n k) :
    posteriorWeight cap B x * mhAcceptance cap B x y =
      posteriorWeight cap B y * mhAcceptance cap B y x := by
  have flow (u v : Parameters n k) : posteriorWeight cap B u * mhAcceptance cap B u v =
      min (posteriorWeight cap B u) (posteriorWeight cap B v) := by
    rcases (posteriorWeight_nonneg cap B u).eq_or_lt with hu | hu
    · simp [← hu, min_eq_left (posteriorWeight_nonneg cap B v)]
    · rw [mhAcceptance_eq_min cap B u v hu, mul_min_of_nonneg _ _ hu.le, mul_one,
        mul_comm (posteriorWeight cap B u) (_ / _), div_mul_cancel₀ _ hu.ne']
  rw [flow, flow, min_comm]

/-! ## Coordinate proposal and transition kernels -/

open MeasureTheory ProbabilityTheory
open scoped unitInterval NNReal

instance instMeasurableSpaceParameters {n k : ℕ} : MeasurableSpace (Parameters n k) :=
  MeasurableSpace.comap (fun x : Parameters n k => (x.coi, x.freq, x.homoError, x.mixedError))
    inferInstance

private theorem measurable_fields {n k : ℕ} :
    Measurable (fun x : Parameters n k => (x.coi, x.freq, x.homoError, x.mixedError)) :=
  comap_measurable _

@[fun_prop] theorem measurable_coi {n k : ℕ} : Measurable (@Parameters.coi n k) :=
  measurable_fields.fst

@[fun_prop] theorem measurable_freq {n k : ℕ} : Measurable (@Parameters.freq n k) :=
  measurable_fields.snd.fst

@[fun_prop] theorem measurable_homoError {n k : ℕ} :
    Measurable (@Parameters.homoError n k) := measurable_fields.snd.snd.fst

@[fun_prop] theorem measurable_mixedError {n k : ℕ} :
    Measurable (@Parameters.mixedError n k) := measurable_fields.snd.snd.snd

@[fun_prop] theorem measurable_mk {n k : ℕ} {T : Type*} [MeasurableSpace T]
    {m : T → Fin n → ℕ} {p : T → Fin k → ℝ} {a b : T → ℝ}
    (hm : Measurable m) (hp : Measurable p) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun t => (⟨m t, p t, a t, b t⟩ : Parameters n k)) :=
  measurable_comap_iff.mpr (hm.prodMk (hp.prodMk (ha.prodMk hb)))

private theorem measurableSet_support {n k : ℕ} (cap : ℕ+) :
    MeasurableSet {x : Parameters n k | x.InPriorSupport cap} := by
  change MeasurableSet ({x : Parameters n k | ∀ i, 0 < x.coi i ∧ x.coi i ≤ (cap : ℕ)} ∩
    ({x | ∀ j, x.freq j ∈ Set.Icc 0 1} ∩
      ({x | x.homoError ∈ Set.Icc 0 1} ∩ {x | x.mixedError ∈ Set.Icc 0 1})))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_
    ((measurable_homoError measurableSet_Icc).inter (measurable_mixedError measurableSet_Icc)))
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => ((measurableSet_lt measurable_const
      ((measurable_pi_apply i).comp measurable_coi))).inter (measurableSet_le
        ((measurable_pi_apply i).comp measurable_coi) measurable_const)
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j =>
      ((measurable_pi_apply j).comp measurable_freq) measurableSet_Icc

@[fun_prop] theorem measurable_posteriorWeight {n k : ℕ} (cap : ℕ+)
    (B : Fin n → Fin k → Call) : Measurable (posteriorWeight cap B) := by
  classical
  unfold posteriorWeight
  refine Measurable.ite (measurableSet_support cap) (Measurable.div_const ?_ _) measurable_const
  unfold likelihood observedProb
  refine Finset.measurable_prod _ fun i _ => Finset.measurable_prod _ fun j _ =>
    Finset.measurable_sum _ fun b _ => Measurable.mul ?_ ?_
  · cases b <;> cases B i j <;> dsimp [callError] <;> fun_prop
  · have h : Measurable (fun z : ℝ × ℕ => trueProb z.2.toPNat' z.1 b) := by
      apply measurable_from_prod_countable_left
      intro t
      cases b <;> dsimp [trueProb] <;> fun_prop
    exact h.comp (((measurable_pi_apply j).comp measurable_freq).prodMk
      ((measurable_pi_apply i).comp measurable_coi))

private theorem measurable_acceptance {n k : ℕ} (cap : ℕ+) (B : Fin n → Fin k → Call) :
    Measurable (fun z : Parameters n k × Parameters n k => mhAcceptance cap B z.1 z.2) := by
  have hx : Measurable (fun z : Parameters n k × Parameters n k => posteriorWeight cap B z.1) :=
    (measurable_posteriorWeight cap B).comp measurable_fst
  have hy : Measurable (fun z : Parameters n k × Parameters n k => posteriorWeight cap B z.2) :=
    (measurable_posteriorWeight cap B).comp measurable_snd
  exact Measurable.ite (measurableSet_eq_fun hy measurable_const) measurable_const
    (Measurable.ite (measurableSet_le hx hy) measurable_const (hy.div hx))

/-- The COI proposal from `m ≥ 1` gives probability `1/2` to each of `m+1` and `m-1`,
including an out-of-support neighbor at a boundary (Chang et al., S1 File, Eq. (s2)). On the
extra state `m=0`, natural subtraction denotes zero; it is not a prior-supported COI. -/
noncomputable def coiProposal : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun m =>
    bernoulliMeasure (m + 1) (m - 1) ⟨1 / 2, by constructor <;> norm_num⟩

instance instMarkovCoiProposal : IsMarkovKernel coiProposal :=
  ⟨fun m => (inferInstance : IsProbabilityMeasure (bernoulliMeasure (m + 1) (m - 1) _))⟩

/-- The centered random-walk proposal from `r` is `N(r,v)` on the entire real line. The
frequency update uses variance `1/10`; the optional error updates use `1/10000` (Chang et al.,
S1 File, Eqs. (s3)–(s4)). There is no truncation and renormalization at the endpoints. -/
noncomputable def gaussianProposal (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun r := gaussianReal r v
  measurable' := measurable_gaussianReal.comp (measurable_id.prodMk measurable_const)

instance instMarkovGaussianProposal (v : ℝ≥0) : IsMarkovKernel (gaussianProposal v) :=
  ⟨fun r => (inferInstance : IsProbabilityMeasure (gaussianReal r v))⟩

theorem gaussianProposal_density_symm (v : ℝ≥0) (x y : ℝ) :
    gaussianPDFReal x v y = gaussianPDFReal y v x := by
  unfold gaussianPDFReal
  rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]

/-- The coordinates are the count at host `i`, the frequency at locus `j`, or either of the two
error rates. One update changes only the selected coordinate. -/
inductive Coordinate (n k : ℕ) where
  | count (i : Fin n)
  | frequency (j : Fin k)
  | homoError
  | mixedError

/-- On the parameter vector, replace just the selected `mᵢ` by a fair `±1` proposal, the
selected `pⱼ` by `N(pⱼ,1/10)`, or the selected error `e` by `N(e,1/10000)`. All other
coordinates stay fixed, as in the sequential updates in Chang et al., S1 File, Text A. -/
noncomputable def proposalKernel {n k : ℕ} :
    Coordinate n k → Kernel (Parameters n k) (Parameters n k)
  | .count i =>
    Kernel.deterministic (fun z : Parameters n k × ℕ =>
        {z.1 with coi := Function.update z.1.coi i z.2})
        (by apply measurable_mk <;> fun_prop) ∘ₖ
      (Kernel.id ×ₖ coiProposal.comap (fun x => x.coi i)
        ((measurable_pi_apply i).comp measurable_coi))
  | .frequency j =>
    Kernel.deterministic (fun z : Parameters n k × ℝ =>
        {z.1 with freq := Function.update z.1.freq j z.2})
        (by apply measurable_mk <;> fun_prop) ∘ₖ
      (Kernel.id ×ₖ (gaussianProposal (1 / 10)).comap (fun x => x.freq j)
        ((measurable_pi_apply j).comp measurable_freq))
  | .homoError =>
    Kernel.deterministic (fun z : Parameters n k × ℝ => {z.1 with homoError := z.2})
        (by apply measurable_mk <;> fun_prop) ∘ₖ
      (Kernel.id ×ₖ (gaussianProposal (1 / 10000)).comap Parameters.homoError measurable_homoError)
  | .mixedError =>
    Kernel.deterministic (fun z : Parameters n k × ℝ => {z.1 with mixedError := z.2})
        (by apply measurable_mk <;> fun_prop) ∘ₖ
      (Kernel.id ×ₖ (gaussianProposal (1 / 10000)).comap Parameters.mixedError
        measurable_mixedError)

instance instMarkovProposalKernel {n k : ℕ} (c : Coordinate n k) :
    IsMarkovKernel (proposalKernel c) := by cases c <;> unfold proposalKernel <;> infer_instance

/-- Given current parameters `x`, proposed parameters `y`, and a uniform draw `u ∈ [0,1]`,
return `y` if `u < α(x,y)`, otherwise stay at `x`. The strict comparison rejects zero acceptance
for every draw; changing the decision at equality has no effect on a continuous uniform draw. -/
noncomputable def acceptOrStay {n k : ℕ} (cap : ℕ+) (B : Fin n → Fin k → Call)
    (x y : Parameters n k) (u : I) : Parameters n k :=
  if (u : ℝ) < mhAcceptance cap B x y then y else x

theorem acceptOrStay_inPriorSupport {n k : ℕ} (cap : ℕ+) (B : Fin n → Fin k → Call)
    {x : Parameters n k} (hx : x.InPriorSupport cap) (y : Parameters n k) (u : I) :
    (acceptOrStay cap B x y u).InPriorSupport cap := by
  by_cases hy : y.InPriorSupport cap
  · unfold acceptOrStay
    split <;> assumption
  · simpa [acceptOrStay, mhAcceptance_of_outside cap B x hy, not_lt.mpr u.2.1] using hx

/-- The one-coordinate Metropolis–Hastings transition from `x`: draw `y` from its coordinate
proposal, draw `u` independently and uniformly in `[0,1]`, and apply `acceptOrStay x y u`.
This is the transition in S1 File, Text A, Eqs. (s2)–(s4), including rejected proposals. -/
noncomputable def transitionKernel {n k : ℕ} (cap : ℕ+) (B : Fin n → Fin k → Call)
    (c : Coordinate n k) : Kernel (Parameters n k) (Parameters n k) :=
  (Kernel.deterministic (fun z : (Parameters n k × Parameters n k) × I =>
    acceptOrStay cap B z.1.1 z.1.2 z.2) (by
      exact Measurable.ite (measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
        ((measurable_acceptance cap B).comp measurable_fst)) measurable_fst.snd measurable_fst.fst))
    ∘ₖ ((Kernel.id ×ₖ proposalKernel c) ×ₖ Kernel.const _ (volume : Measure I))

instance instMarkovTransitionKernel {n k : ℕ} (cap : ℕ+) (B : Fin n → Fin k → Call)
    (c : Coordinate n k) : IsMarkovKernel (transitionKernel cap B c) := by
  unfold transitionKernel
  infer_instance

end Domains.Biology.Epidemiology.COICategoricalLikelihood
