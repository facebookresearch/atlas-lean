/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.GaussianBetaEnsemble
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Pi

/-! # One-dimensional beta ensembles with a confining potential -/

@[expose] public section

set_option autoImplicit false

open Bornology Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathlibExt.Probability.GeneralBetaEnsemble

/-- The logarithmic growth condition for a confining potential `V : ℝ → ℝ` at inverse temperature
`β`: $\liminf_{|x|\to\infty} V(x)/\log|x| > \max(2, 2/\beta)$. The limit inferior is taken as
`|x| → ∞` (the cobounded filter of `ℝ`) in the extended reals, so the condition also holds when
the quotient tends to `+∞`, as it does for potentials growing faster than any multiple of
`log |x|`. -/
def Confines (β : ℝ) (V : ℝ → ℝ) : Prop :=
  ((max 2 (2 / β) : ℝ) : EReal) <
    liminf (fun x : ℝ => ((V x / Real.log |x| : ℝ) : EReal)) (cobounded ℝ)

/-- The real-valued unnormalized density of the `N`-particle beta ensemble at inverse temperature
`β` with potential `V : ℝ → ℝ`. At a configuration `x : Fin N → ℝ` it is
$\prod_{i<j} |x_i - x_j|^\beta \exp\bigl(-\frac{\beta N}{2}\sum_i V(x_i)\bigr)$, with the product
over the pairs `i < j` of indices in `Fin N` (empty, hence `1`, for one particle) and real
powers. It is nonnegative. -/
noncomputable def weightReal (β : ℝ) (N : ℕ) (V : ℝ → ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x i - x j| ^ β) *
    Real.exp (-(β * N / 2) * ∑ i, V (x i))

/-- The unnormalized weight of the `N`-particle one-dimensional `β`-ensemble with potential
`V : ℝ → ℝ`, as an extended nonnegative real. At a configuration `x : Fin N → ℝ` it is
$\prod_{i<j} |x_i - x_j|^\beta \exp\bigl(-\frac{\beta N}{2}\sum_i V(x_i)\bigr)$, the value of
`weightReal β N V x`. The Vandermonde product is over unordered pairs (written `i < j`), and is
`1` for one particle. The coefficient in the exponential is `-β * N / 2`. -/
noncomputable def weight (β : ℝ) (N : ℕ) (V : ℝ → ℝ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (weightReal β N V x)

/-- For inverse temperature `β : ℝ`, particle count `N : ℕ`, and potential `V : ℝ → ℝ`, the
partition function is the nonnegative Lebesgue integral of
$\prod_{i<j} |x_i - x_j|^\beta \exp\bigl(-\frac{\beta N}{2}\sum_i V(x_i)\bigr)$
over the whole configuration space `Fin N → ℝ` (all of `ℝ^N`, not an ordered chamber) against
product Lebesgue measure. Its value is an extended nonnegative real. -/
noncomputable def partition (β : ℝ) (N : ℕ) (V : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, weight β N V x

/-- **General one-dimensional beta-ensemble with confining potential.** Let `β : ℝ`, `N : ℕ`,
and `V : ℝ → ℝ`. For a configuration $x\in\mathbb R^N$ the unnormalized weight is
$w(x)=\prod_{i<j} |x_i - x_j|^\beta \exp\bigl(-\frac{\beta N}{2}\sum_i V(x_i)\bigr)$.
The product is over unordered pairs of coordinates, and an empty product is one. Let $Z$ be the
nonnegative Lebesgue integral of $w$ over all of $\mathbb R^N$ against product Lebesgue measure.
For any measurable set $A\subseteq\mathbb R^N$, this measure assigns mass
$Z^{-1}\int_A w(x)\,dx$, using the nonnegative Lebesgue integral and extended nonnegative real
arithmetic.

If `N ≥ 1`, `β > 0`, `V` is continuous, and
$\liminf_{|x|\to\infty} V(x)/\log|x| > \max(2, 2/\beta)$ (with an extended-real limit inferior),
then $0<Z<\infty$ and this probability measure has density $w(x)/Z$ with respect to product
Lebesgue measure. For `β > 0` the choice `V x = x^2 / 2` gives the existing Gaussian beta ensemble.

Source: G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*,
Cambridge University Press, 2010, §2.6, Eqs. (2.6.1)–(2.6.3) in the authors' copy. Their
potential is `β / 2` times the potential used here. The normalization proof is derived here. -/
noncomputable def betaEnsembleWithPotential (β : ℝ) (N : ℕ) (V : ℝ → ℝ) :
    Measure (Fin N → ℝ) :=
  (partition β N V)⁻¹ • volume.withDensity (weight β N V)

private theorem weightReal_nonneg (β : ℝ) (N : ℕ) (V : ℝ → ℝ) (x : Fin N → ℝ) :
    0 ≤ weightReal β N V x := by
  unfold weightReal
  positivity

private theorem continuous_weightReal {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) {V : ℝ → ℝ}
    (hV : Continuous V) : Continuous (weightReal β N V) := by
  unfold weightReal
  have hg : Continuous fun x : Fin N → ℝ => ∑ i, V (x i) :=
    continuous_finsetSum _ fun i _ => hV.comp (continuous_apply i)
  refine (continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_).mul
    (Real.continuous_exp.comp (continuous_const.mul hg))
  exact (Real.continuous_rpow_const hβ).comp
    ((continuous_apply i).sub (continuous_apply j)).abs

/-- For `β > 0` and a continuous potential `V`, the partition function `partition β N V` is
positive, for every number `N` of particles. Derived here. -/
theorem partition_pos {β : ℝ} (hβ : 0 < β) (N : ℕ) {V : ℝ → ℝ} (hV : Continuous V) :
    0 < partition β N V := by
  have hc := continuous_weightReal hβ.le N hV
  have hm : Measurable (weight β N V) := hc.measurable.ennreal_ofReal
  rw [partition, lintegral_pos_iff_support hm]
  have hset : Function.support (weight β N V) = {x | 0 < weightReal β N V x} := by
    ext x
    simp [weight]
  rw [hset]
  apply (isOpen_lt continuous_const hc).measure_pos volume
  refine ⟨fun i => (i.val : ℝ), ?_⟩
  change 0 < weightReal β N V (fun i => (i.val : ℝ))
  refine mul_pos (Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_) (Real.exp_pos _)
  have hij : i < j := (Finset.mem_filter.mp hj).2
  apply Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr ?_))
  change (i.val : ℝ) ≠ (j.val : ℝ)
  have hval : i.val < j.val := hij
  exact_mod_cast (ne_of_lt hval)

private theorem tails_integrable {a p c : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hc : 1 < a * c - p)
    {V : ℝ → ℝ} (hV : Continuous V)
    (htail : ∀ᶠ x : ℝ in cobounded ℝ, c < V x / Real.log |x|) :
    Integrable (fun x : ℝ => (1 + |x|) ^ p * Real.exp (-a * V x)) := by
  have hpos : ∀ x : ℝ, 0 < 1 + |x| := fun x => by positivity
  have hf : Continuous (fun x : ℝ => (1 + |x|) ^ p * Real.exp (-a * V x)) :=
    ((Real.continuous_rpow_const hp).comp (continuous_const.add continuous_abs)).mul
      (Real.continuous_exp.comp (continuous_const.mul hV))
  have hg : Integrable (fun x : ℝ => (1 + |x|) ^ (-(a * c - p))) := by
    simpa [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := a * c - p) (by simpa using hc))
  refine hf.locallyIntegrable.integrable_of_isBigO_cocompact ?_ (hg.integrableAtFilter _)
  rw [← Metric.cobounded_eq_cocompact]
  refine Asymptotics.isBigO_iff.mpr ⟨Real.exp (a * c * Real.log 2), ?_⟩
  filter_upwards [htail, eventually_cobounded_le_norm (E := ℝ) 2] with x hx hn
  rw [Real.norm_eq_abs] at hn
  have h1 : 1 < |x| := by linarith
  have hVx := (lt_div_iff₀ (Real.log_pos h1)).mp hx
  have hl : Real.log (1 + |x|) ≤ Real.log 2 + Real.log |x| := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : |x| ≠ 0)]
    exact Real.log_le_log (hpos x) (by linarith)
  have haux₁ := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ a * c)
  have haux₂ := mul_le_mul_of_nonneg_left hVx.le ha.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ (1 + |x|) ^ p * Real.exp (-a * V x)),
    abs_of_nonneg (by positivity : 0 ≤ (1 + |x|) ^ (-(a * c - p))),
    Real.rpow_def_of_pos (hpos x), Real.rpow_def_of_pos (hpos x),
    ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith

private theorem pair_prod {N : ℕ} (f : Fin N → ℝ) :
    (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), f i * f j) =
      ∏ i, f i ^ (N - 1) := by
  classical
  simp_rw [Finset.prod_mul_distrib]
  have hswap : (∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), f j) =
      ∏ i, ∏ j ∈ Finset.univ.filter (fun j => j < i), f i := by
    simp_rw [Finset.prod_filter]
    rw [Finset.prod_comm]
  rw [hswap, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hd : Disjoint (Finset.univ.filter (fun j : Fin N => i < j))
      (Finset.univ.filter (fun j : Fin N => j < i)) := by
    rw [Finset.disjoint_left]
    intro j h₁ h₂
    exact (lt_asymm (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2)
  have hu : (Finset.univ.filter (fun j : Fin N => i < j)) ∪
      (Finset.univ.filter (fun j : Fin N => j < i)) = Finset.univ.erase i := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      and_true]
    omega
  rw [← Finset.prod_union hd, hu, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin]

private theorem weightReal_le {β : ℝ} (hβ : 0 ≤ β) (N : ℕ) (V : ℝ → ℝ) (x : Fin N → ℝ) :
    weightReal β N V x ≤
      ∏ i, (1 + |x i|) ^ (β * ((N - 1 : ℕ) : ℝ)) * Real.exp (-(β * N / 2) * V (x i)) := by
  unfold weightReal
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ ∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j),
        (1 + |x i|) ^ β * (1 + |x j|) ^ β := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro j _
      rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + |x i|) (by positivity : 0 ≤ 1 + |x j|)]
      apply Real.rpow_le_rpow (abs_nonneg _) _ hβ
      have h := abs_sub (x i) (x j)
      nlinarith [abs_nonneg (x i), abs_nonneg (x j),
        mul_nonneg (abs_nonneg (x i)) (abs_nonneg (x j))]
    _ = _ := by
      rw [pair_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.rpow_mul (by positivity : 0 ≤ 1 + |x i|), Real.rpow_natCast]

/-- For `N ≥ 1`, `β > 0` and a continuous potential `V` with
$\liminf_{|x|\to\infty} V(x)/\log|x| > \max(2, 2/\beta)$ (`Confines β V`, an extended-real limit
inferior), the partition function `partition β N V` is finite. Derived here. -/
theorem partition_lt_top {β : ℝ} (hβ : 0 < β) {N : ℕ} (hN : 0 < N) {V : ℝ → ℝ}
    (hV : Continuous V) (hg : Confines β V) : partition β N V < ∞ := by
  obtain ⟨c, hc, hlim⟩ := EReal.exists_between_coe_real hg
  have hc' := EReal.coe_lt_coe_iff.mp hc
  have htail := (eventually_lt_of_lt_liminf hlim).mono fun x hx => EReal.coe_lt_coe_iff.mp hx
  let a : ℝ := β * N / 2
  let p : ℝ := β * ((N - 1 : ℕ) : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hpc : 1 < a * c - p := by
    have hs : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN, Nat.cast_one]
    dsimp [p]
    rw [hs]
    rcases le_total β 1 with h | h
    · have ht := mul_lt_mul_of_pos_left ((le_max_right 2 (2 / β)).trans_lt hc') ha
      have he : a * (2 / β) = N := by dsimp [a]; field_simp [hβ.ne']
      rw [he] at ht
      nlinarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hN')]
    · have ht := mul_lt_mul_of_pos_left ((le_max_left 2 (2 / β)).trans_lt hc') ha
      dsimp [a] at ht ⊢
      nlinarith
  have hi := tails_integrable ha hp hpc hV htail
  have hprod : Integrable (fun x : Fin N → ℝ =>
      ∏ i, (1 + |x i|) ^ p * Real.exp (-a * V (x i))) :=
    Integrable.fintype_prod (fun (_ : Fin N) => hi)
  have hweight := hprod.mono' (continuous_weightReal hβ.le N hV).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (weightReal_nonneg β N V x)]
      exact weightReal_le hβ.le N V x)
  exact (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall (weightReal_nonneg β N V))).mp hweight.2

/-- Under the page's four hypotheses, `N ≥ 1`, `β > 0`, `V` continuous and
$\liminf_{|x|\to\infty} V(x)/\log|x| > \max(2, 2/\beta)$ (`Confines β V`, an extended-real limit
inferior), the beta ensemble `betaEnsembleWithPotential β N V` is a probability measure.
Derived here. -/
theorem isProbabilityMeasure_betaEnsembleWithPotential {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : 0 < N) {V : ℝ → ℝ} (hV : Continuous V) (hg : Confines β V) :
    IsProbabilityMeasure (betaEnsembleWithPotential β N V) := by
  rw [isProbabilityMeasure_iff, betaEnsembleWithPotential, smul_apply, withDensity_apply _
    MeasurableSet.univ, Measure.restrict_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (partition_pos hβ N hV).ne' (partition_lt_top hβ hN hV hg).ne

/-- The potential `V x = x^2 / 2` yields the existing Gaussian unnormalized density. -/
theorem weight_quadratic (β : ℝ) (N : ℕ) :
    weight β N (fun x => x ^ 2 / 2) =
      MathlibExt.Probability.BenArousGuionnetWanted.betaEnsembleWeight β N := by
  funext x
  unfold weight weightReal MathlibExt.Probability.BenArousGuionnetWanted.betaEnsembleWeight
  have h : -(β * (N : ℝ) / 2) * (∑ i, x i ^ 2 / 2) = -(β * N / 4) * ∑ i, x i ^ 2 := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    ring
  rw [h]

/-- At the quadratic potential `V x = x^2 / 2`, the normalized law is the existing Gaussian
beta ensemble, with the same full-space normalization. -/
theorem betaEnsembleWithPotential_quadratic (β : ℝ) (hβ : 0 < β) (N : ℕ) :
    betaEnsembleWithPotential β N (fun x => x ^ 2 / 2) =
      MathlibExt.Probability.BenArousGuionnetWanted.betaEnsemble β hβ N := by
  simp only [betaEnsembleWithPotential, partition, weight_quadratic,
    MathlibExt.Probability.BenArousGuionnetWanted.betaEnsemble]

end MathlibExt.Probability.GeneralBetaEnsemble
