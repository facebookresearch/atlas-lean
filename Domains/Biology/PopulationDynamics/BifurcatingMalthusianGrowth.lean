/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LaplaceRenewal
public import Mathlib.Probability.Kernel.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Malthusian growth of binary cell populations

A vertex is a finite binary address, with the most recent edge first; `b :: v` is a daughter
of `v`. Counting one net gain per division gives a nonnegative series even before its mean
is proved finite. No independence is required for the first-moment formula or its bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

namespace BifurcatingPopulation

variable {Ω : Type*}

/-- **Birth date.** For real lifetime functions `T` on the binary tree, the root is born at
zero and either daughter is born at her mother's birth date plus her mother's lifetime.
Sources: Louhichi and Ycart, arXiv:1307.0343, Definition 2.1, equation (2.1). -/
def birthDate (T : List Bool → Ω → ℝ) : List Bool → Ω → ℝ
  | [] => 0
  | _ :: v => birthDate T v + T v

/-- **Birth-stationarity.** On a measured sample space, the birth date of every vertex has
the same distribution as that on the all-zero lineage at the same depth. Addresses store the
most recent edge first and `false` is the zero edge.
Sources: Louhichi and Ycart, arXiv:1307.0343, Definition 2.2. -/
def BirthStationary [MeasurableSpace Ω] (T : List Bool → Ω → ℝ) (μ : Measure Ω) : Prop :=
  ∀ v : List Bool, IdentDistrib (birthDate T v) (birthDate T (List.replicate v.length false)) μ μ

/-- **Population at a nonnegative time.** For a binary genealogy with positive lifetimes,
start with one root and add one per mother divided by `t`, i.e. per first daughter born by `t`.
The series takes values in the extended nonnegative reals (infinity is not counted as zero).
Sources: Louhichi and Ycart, arXiv:1307.0343, Lemma 2.1, equations (2.2)–(2.3). -/
noncomputable def population (T : List Bool → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
  1 + ∑' n : ℕ, ∑ v : Fin n → Bool,
    {x | birthDate T (false :: List.ofFn v) x ≤ t}.indicator 1 ω

private lemma birth_measurable [MeasurableSpace Ω] {T : List Bool → Ω → ℝ}
    (hm : ∀ v, Measurable (T v)) (v : List Bool) : Measurable (birthDate T v) := by
  induction v with
  | nil => exact measurable_const
  | cons b v ih => exact ih.add (hm v)

private lemma birth_nonneg [MeasurableSpace Ω] {μ : Measure Ω} {T : List Bool → Ω → ℝ}
    (hp : ∀ v, ∀ᵐ ω ∂μ, 0 ≤ T v ω) (v : List Bool) : ∀ᵐ ω ∂μ, 0 ≤ birthDate T v ω := by
  induction v with
  | nil => exact .of_forall fun _ => le_rfl
  | cons b v ih => exact ih.mono₂ (hp v) fun _ => add_nonneg

/-- **Mean population as a renewal sum.**
On a probability space with measurable lifetimes and birth-stationarity, at nonnegative time
`t` the extended mean is `1 + ∑_{n≥0} 2^n P(S_{n+1} ≤ t)`. The counting formula itself
needs no positivity or independence; for positive lifetimes it counts binary cell divisions.
Sources: Louhichi and Ycart, arXiv:1307.0343, equation (2.8). -/
theorem mean_population_eq [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : List Bool → Ω → ℝ} (hm : ∀ v, Measurable (T v)) (hs : BirthStationary T μ) (t : ℝ≥0) :
    ∫⁻ ω, population T t ω ∂μ = 1 + ∑' n : ℕ, (2 : ℝ≥0∞) ^ n *
      μ {ω | birthDate T (List.replicate (n + 1) false) ω ≤ t} := by
  classical
  let event (n : ℕ) (v : Fin n → Bool) := {ω | birthDate T (false :: List.ofFn v) ω ≤ t}
  have hme (n : ℕ) (v : Fin n → Bool) : MeasurableSet (event n v) :=
    measurableSet_le (birth_measurable hm _) measurable_const
  have hi (n : ℕ) (v : Fin n → Bool) : Measurable ((event n v).indicator (1 : Ω → ℝ≥0∞)) :=
    measurable_const.indicator (hme n v)
  have hv (n : ℕ) (v : Fin n → Bool) : μ (event n v) =
      μ {ω | birthDate T (List.replicate (n + 1) false) ω ≤ t} := by
    simpa only [List.length_cons, List.length_ofFn] using
      (hs (false :: List.ofFn v)).measure_mem_eq (s := Iic (t : ℝ)) measurableSet_Iic
  change (∫⁻ ω, 1 + ∑' n : ℕ, ∑ v : Fin n → Bool, (event n v).indicator 1 ω ∂μ) = _
  rw [lintegral_add_left measurable_const, lintegral_tsum]
  · simp only [lintegral_const, measure_univ, mul_one]
    congr 1
    apply tsum_congr
    intro n
    rw [lintegral_finsetSum Finset.univ (fun v _ => hi n v)]
    simp [lintegral_indicator_one (hme _ _), hv, Fintype.card_pi, nsmul_eq_mul]
  · intro n
    exact (Finset.univ.measurable_fun_sum fun v _ => hi n v).aemeasurable

/-- **Convergence set of the binary lineage transform.** On a measured space with lifetime
functions `T`, this consists of `g > 0` for which `∑_{n≥0} 2^n E[exp(-g S_{n+1})]` converges.
These are half the terms in (2.5) with the index shifted by one, giving the same abscissa.
The Laplace expectations use Mathlib's real `mgf` (zero for a nonintegrable integrand);
for measurable nonnegative lifetimes on a probability space all these expectations exist.
Sources: Louhichi and Ycart, arXiv:1307.0343, equation (2.5). -/
def convergenceSet [MeasurableSpace Ω] (T : List Bool → Ω → ℝ) (μ : Measure Ω) : Set ℝ :=
  {g | 0 < g ∧ Summable (fun n : ℕ => (2 : ℝ) ^ n *
    mgf (birthDate T (List.replicate (n + 1) false)) μ (-g))}

/-- **Exponential bound for the mean.**
On a probability space, assume measurable, almost surely nonnegative lifetimes, birth-stationarity
and a positive `g` in the convergence set. At every nonnegative time `t`, the extended mean is
at most `1 + exp(g t) ∑_{n≥0} 2^n E[exp(-g S_{n+1})]`, a finite number.
Sources: Louhichi and Ycart, arXiv:1307.0343, proof of Theorem 2.1 after equation (2.8). -/
theorem mean_population_le_exp [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : List Bool → Ω → ℝ} (hm : ∀ v, Measurable (T v)) (hp : ∀ v, ∀ᵐ ω ∂μ, 0 ≤ T v ω)
    (hs : BirthStationary T μ) {g : ℝ} (hg : g ∈ convergenceSet T μ) (t : ℝ≥0) :
    ∫⁻ ω, population T t ω ∂μ ≤ 1 + ENNReal.ofReal (exp (g * t) *
      ∑' n : ℕ, (2 : ℝ) ^ n * mgf (birthDate T (List.replicate (n + 1) false)) μ (-g)) := by
  let S (n : ℕ) := birthDate T (List.replicate (n + 1) false)
  have hi (n : ℕ) : Integrable (fun ω => exp (-g * S n ω)) μ := by
    have hS := birth_measurable hm (List.replicate (n + 1) false)
    refine (integrable_const (1 : ℝ)).mono' ((measurable_const.mul hS).exp.aestronglyMeasurable) ?_
    filter_upwards [birth_nonneg hp (List.replicate (n + 1) false)] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.1.le) hω)
  rw [mean_population_eq hm hs, ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (by positivity) mgf_nonneg) hg.2,
    ← ENNReal.tsum_mul_left]
  apply add_le_add_left
  apply tsum_le_tsum
  intro n
  have h := measure_le_le_exp_mul_mgf (X := S n) (t : ℝ) (neg_nonpos.mpr hg.1.le) (hi n)
  rw [neg_neg] at h
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ofReal_measureReal, ENNReal.ofReal_mul (exp_pos _).le] at hh
  calc
    _ ≤ (2 : ℝ≥0∞) ^ n * (ENNReal.ofReal (exp (g * t)) * ENNReal.ofReal (mgf (S n) μ (-g))) :=
      mul_le_mul_left' hh _
    _ = _ := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)];
                simp [S, mul_left_comm]

/-- **Independent-lifetime characteristic equation.**
On a probability space with measurable lifetimes, suppose the all-zero lineage consists of
independent, identically distributed lifetimes, with an almost surely strictly positive root
lifetime. There is exactly one positive `ν` with `2 E[exp(-νT_root)] = 1`, and the convergence
set for the lineage series is precisely `(ν,∞)`. No non-lattice condition is needed here.
Sources: Louhichi and Ycart, arXiv:1307.0343, equations (1.2), (2.5), and the observation
after Theorem 2.1. -/
theorem iid_characteristic [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : List Bool → Ω → ℝ} (hm : ∀ v, Measurable (T v)) (hp : ∀ᵐ ω ∂μ, 0 < T [] ω)
    (hind : iIndepFun (fun n : ℕ => T (List.replicate n false)) μ)
    (hid : ∀ i j : ℕ, IdentDistrib (T (List.replicate i false)) (T (List.replicate j false)) μ μ) :
    ∃! ν : ℝ, (0 < ν ∧ 2 * mgf (T []) μ (-ν) = 1) ∧ convergenceSet T μ = Ioi ν := by
  obtain ⟨ν, ⟨hν, he⟩, hu⟩ := existsUnique_pos_mgf_neg_eq (hm []) hp
    (q := (1 : ℝ) / 2) (by norm_num) (by norm_num)
  have hS (n : ℕ) : birthDate T (List.replicate n false) =
      ∑ i ∈ Finset.range n, T (List.replicate i false) := by
    induction n with
    | zero => simp [birthDate]
    | succ n ih => rw [List.replicate_succ, birthDate, ih, Finset.sum_range_succ]
  have hc : convergenceSet T μ = Ioi ν := by
    ext g
    change (0 < g ∧ Summable _) ↔ ν < g
    by_cases hg : 0 < g
    · have hpos : 0 < mgf (T []) μ (-g) := by
        apply mgf_pos
        refine (integrable_const (1 : ℝ)).mono' ((measurable_const.mul (hm [])).exp.aestronglyMeasurable) ?_
        filter_upwards [hp] with ω hω
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
        exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hg.le) hω.le)
      have hterm (n : ℕ) : (2 : ℝ) ^ n * mgf (birthDate T (List.replicate (n + 1) false)) μ (-g) =
          (2 * mgf (T []) μ (-g)) ^ n * mgf (T []) μ (-g) := by
        rw [hS, mgf_sum_of_identDistrib (j := 0) (fun i => hm _) hind
          (fun i _ j _ => hid i j) (Finset.mem_range.mpr (Nat.zero_lt_succ n)),
          Finset.card_range, List.replicate_zero, pow_succ, mul_pow]
        ring
      simp only [hg, true_and, hterm, summable_mul_right_iff hpos.ne',
        summable_geometric_iff_norm_lt_one, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hpos)]
      have hanti := strictAntiOn_mgf_neg_of_pos (hm []) hp
      constructor
      · intro h
        by_contra! hle
        have hge := hanti.antitoneOn hg.le hν.le hle
        linarith
      · intro h
        have hlt := hanti hν.le hg.le h
        linarith
    · simp [hg, not_lt.mpr ((le_of_not_gt hg).trans hν.le)]
  refine ⟨ν, ⟨⟨hν, by linarith⟩, hc⟩, fun g h => hu g ⟨h.1.1, ?_⟩⟩
  linarith [h.1.2]

/-- **Conditional birth law for one step along the first daughter.** Given a kernel `P`
from maternal lifetime to the pair of daughter lifetimes and a residual birth-time kernel `K`
indexed by daughter lifetime, draw `(y,z)` from `P u`, draw `s` from `K y`, and return `u+s`.
For probability kernels this is the lineage's next birth-date law given maternal lifetime `u`.
Sources: Louhichi and Ycart, arXiv:1307.0343, Definitions 2.1 and 3.2, equation (3.1). -/
noncomputable def nextLineageLaw (P : Kernel ℝ (ℝ × ℝ)) (K : Kernel ℝ ℝ) (u : ℝ) : Measure ℝ :=
  ((P u).bind fun d => K d.1).map (u + ·)

/-- **Conditional renewal identity.** For a daughter-pair kernel `P`, a residual birth-time
kernel `K`, and real maternal lifetime `u` and time `t`, the next birth occurs by `t` with
mass `∫ K(y,(-∞,t-u]) P(u,d(y,z))`. Neither independence of sisters nor symmetry is needed.
Sources: Louhichi and Ycart, arXiv:1307.0343, Definition 3.2 and equation (2.1); derived here. -/
theorem nextLineageLaw_Iic (P : Kernel ℝ (ℝ × ℝ)) (K : Kernel ℝ ℝ) (u t : ℝ) :
    nextLineageLaw P K u (Iic t) = ∫⁻ d, K d.1 (Iic (t - u)) ∂P u := by
  have hset : (u + ·) ⁻¹' Iic t = Iic (t - u) := by
    ext s
    change u + s ≤ t ↔ s ≤ t - u
    constructor <;> intro h <;> linarith
  rw [nextLineageLaw, Measure.map_apply (measurable_const.add measurable_id) measurableSet_Iic,
    hset, Measure.bind_apply measurableSet_Iic (K.measurable.comp measurable_fst).aemeasurable]

/-- **Conditional Laplace recursion.** For daughter-pair and residual birth-time kernels `P,K`,
real `u,g`, the nonnegative Laplace integral for the next birth is `exp(-g u)` times the
`P(u,·)`-average of the residual Laplace integrals at the first daughter's lifetime.
This extended integral needs no integrability assumption.
Sources: Louhichi and Ycart, arXiv:1307.0343, Definitions 2.1 and 3.2; derived here. -/
theorem laplace_nextLineageLaw (P : Kernel ℝ (ℝ × ℝ)) (K : Kernel ℝ ℝ) (u g : ℝ) :
    ∫⁻ s, ENNReal.ofReal (exp (-g * s)) ∂nextLineageLaw P K u =
      ENNReal.ofReal (exp (-g * u)) *
        ∫⁻ d, ∫⁻ s, ENNReal.ofReal (exp (-g * s)) ∂K d.1 ∂P u := by
  have hf : Measurable (fun s : ℝ => ENNReal.ofReal (exp (-g * s))) := by fun_prop
  rw [nextLineageLaw, lintegral_map hf (measurable_const.add measurable_id)]
  simp only [mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_const_mul _ hf, Measure.lintegral_bind (K.measurable.comp measurable_fst).aemeasurable
    hf.aemeasurable]

end BifurcatingPopulation
