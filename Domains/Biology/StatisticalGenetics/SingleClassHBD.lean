/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.HardyWeinberg
public import Mathlib.Data.Sym.Sym2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Single-class homozygous-by-descent hidden Markov model

The two-state transitions, unordered genotype emissions, hidden-path likelihood,
and geometric and exponential segment laws of the single-class HBD model.

Source: T. Druet and M. Gautier, "A hidden Markov model to estimate
homozygous-by-descent probabilities associated with nested layers of ancestors",
Theoretical Population Biology (2022), Section 2.1.1, Eqs. (1)–(3),
https://doi.org/10.1016/j.tpb.2022.03.001 (the 1R model of Leutenegger et al.,
American Journal of Human Genetics, 2003).
-/

@[expose] public section

namespace WantedExt.Biology.SingleClassHBDWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.HardyWeinberg
open scoped ENNReal BigOperators

/-- The two-state law with mixing coefficient $\rho$: mass $\rho$ on the HBD state (`true`) and
$1 - \rho$ on the non-HBD state (`false`). Its stationarity for `transition` is part of
`singleClassHBD_specification`. -/
noncomputable def stateMass (ρ : unitInterval) (s : Bool) : ℝ :=
  if s then (ρ : ℝ) else 1 - (ρ : ℝ)

/-- Transition weight for rate $R$, mixing coefficient $\rho$ and distance $d$: retain the state
with weight $e^{-R d}$; after a coancestry change, redraw it from the two-state law `stateMass`, so
the entry from $s$ to $t$ is $e^{-R d}\,[s = t] + (1 - e^{-R d})\,\pi_\rho(t)$ with
$\pi_\rho(\mathtt{true}) = \rho$ and $\pi_\rho(\mathtt{false}) = 1 - \rho$. For $R > 0$ and
$d \ge 0$ these weights are transition probabilities. Distances are in Morgans. -/
noncomputable def transition (R : ℝ) (ρ : unitInterval) (d : ℝ) (s t : Bool) : ℝ :=
  Real.exp (-R * d) * (if s = t then 1 else 0) +
    (1 - Real.exp (-R * d)) * stateMass ρ t

/-- HBD duplicates one sampled allele. Non-HBD uses the Hardy–Weinberg offspring
law, then forgets allele order. `gamete_iidGenotype` and `offspring_apply` give
its ordered masses, and the two distinct orders form one heterozygote. -/
noncomputable def emission {A : Type*} (p : PMF A) (s : Bool) : PMF (Sym2 A) :=
  if s then p.map (fun a => Sym2.mk a a)
  else (offspring (iidGenotype p)).map (fun g => Sym2.mk g.1 g.2)

/-- Hidden-path weight on $n + 1$ markers and $n$ gaps, for rate $R$ and mixing coefficient $\rho$:
the `stateMass` of the first state times the product of the `transition` entries along the path. For
$R > 0$ and nonnegative gaps it is the probability of the path for the chain started from
`stateMass`. -/
noncomputable def pathMass (n : ℕ) (d : ℕ → ℝ) (R : ℝ) (ρ : unitInterval)
    (s : Fin (n + 1) → Bool) : ℝ :=
  stateMass ρ (s 0) * ∏ j : Fin n, transition R ρ (d j) (s j.castSucc) (s j.succ)

/-- Forward weights for observations at markers numbered from zero:
$\alpha_0(t) = \pi(t)\, e_0(t, g_0)$ and
$\alpha_{k+1}(t) = e_{k+1}(t, g_{k+1}) \sum_s \alpha_k(s)\, T_{d_k}(s, t)$, where
$\pi = (\rho, 1 - \rho)$, $T_d$ is the 1R transition matrix for distance $d$ and $e_m$ is the
emission law at marker $m$. -/
noncomputable def forward {A : Type*} (d : ℕ → ℝ) (R : ℝ) (ρ : unitInterval)
    (p : ℕ → PMF A) (g : ℕ → Sym2 A) : ℕ → Bool → ℝ
  | 0, t => stateMass ρ t * (emission (p 0) t (g 0)).toReal
  | k + 1, t => (emission (p (k + 1)) t (g (k + 1))).toReal *
      ∑ s : Bool, forward d R ρ p g k s * transition R ρ (d k) s t

/-- The observed likelihood is the sum of the two final forward weights. -/
noncomputable def likelihood {A : Type*} (n : ℕ) (d : ℕ → ℝ) (R : ℝ)
    (ρ : unitInterval) (p : ℕ → PMF A) (g : ℕ → Sym2 A) : ℝ :=
  ∑ t : Bool, forward d R ρ p g n t

/-- The parameter domain for likelihood fitting: pairs of a rate $R > 0$ and a mixing coefficient
$0 < \rho < 1$. -/
def fittingDomain : Set (ℝ × unitInterval) :=
  {θ | 0 < θ.1 ∧ 0 < (θ.2 : ℝ) ∧ (θ.2 : ℝ) < 1}

/-- Attained likelihood maximizers, the target of numerical fitting.
This set definition asserts neither attainment nor convergence of an optimizer. -/
noncomputable def likelihoodFits {A : Type*} (n : ℕ) (d : ℕ → ℝ)
    (p : ℕ → PMF A) (g : ℕ → Sym2 A) : Set (ℝ × unitInterval) :=
  {θ | θ ∈ fittingDomain ∧ ∀ η ∈ fittingDomain,
    likelihood n d η.1 η.2 p g ≤ likelihood n d θ.1 θ.2 p g}

/-- For the mixing coefficient $\rho$, the pushforward by the successor map of Mathlib's geometric
law `geometricMeasure` with parameter $1 - \rho$; that law counts failures, so it is shifted by one.
For $\rho < 1$ it is the law of the positive number of elementary HBD segments before the first
non-HBD redraw. -/
noncomputable def segmentCount (ρ : unitInterval) : Measure ℕ :=
  Measure.map Nat.succ (geometricMeasure (unitInterval.symm ρ))

/-- For rate $R$ and mixing coefficient $\rho$, the corresponding mixture of sums: over $k$, the
mass at $k$ of `geometricMeasure` with parameter $1 - \rho$ times the law of the sum of $k + 1$
independent draws from the exponential law `expMeasure` of rate $R$. Conditional on count $k + 1$,
the tract model uses the sum of $k + 1$ independent rate-$R$ exponential lengths. For $\rho < 1$ and
$R > 0$ it is the law of a maximal HBD tract, a positive geometric number of exponential coancestry
segments. Lengths are in Morgans; these are untruncated tracts, before censoring at chromosome
boundaries. -/
noncomputable def tractLaw (R : ℝ) (ρ : unitInterval) : Measure ℝ :=
  Measure.sum fun k : ℕ => (geometricMeasure (unitInterval.symm ρ) {k}) •
    Measure.map (fun x : Fin (k + 1) → ℝ => ∑ i, x i)
      (Measure.pi fun _ : Fin (k + 1) => expMeasure R)

private lemma transition_nonneg (R : ℝ) (hR : 0 < R) (ρ : unitInterval)
    (x : ℝ) (hx : 0 ≤ x) (s t : Bool) : 0 ≤ transition R ρ x s t := by
  have he : Real.exp (-R * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hm : 0 ≤ stateMass ρ t := by
    cases t <;> simp [stateMass, ρ.property.1, ρ.property.2]
  unfold transition
  exact add_nonneg (mul_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num))
    (mul_nonneg (sub_nonneg.mpr he) hm)

private lemma transition_row (R : ℝ) (ρ : unitInterval) (x : ℝ) (s : Bool) :
    ∑ t : Bool, transition R ρ x s t = 1 := by
  cases s <;> simp [transition, stateMass] <;> ring

private lemma transition_stationary (R : ℝ) (ρ : unitInterval) (x : ℝ) (t : Bool) :
    ∑ s : Bool, stateMass ρ s * transition R ρ x s t = stateMass ρ t := by
  cases t <;> simp [transition, stateMass] <;> ring

private lemma survival (R : ℝ) (hR : 0 < R) (x : ℝ) (hx : 0 ≤ x) :
    (expMeasure R (Set.Ioi x)).toReal = Real.exp (-R * x) := by
  let _ := isProbabilityMeasure_expMeasure hR
  change (expMeasure R).real (Set.Ioi x) = _
  rw [← Set.compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
    ← cdf_eq_real, cdf_expMeasure_eq hR, ite_eq_left hx]
  simp only [neg_mul]
  ring

private lemma emission_true {A : Type*} [Fintype A] [DecidableEq A]
    (p : PMF A) (a b : A) :
    (emission p true (Sym2.mk a b)).toReal = if a = b then (p a).toReal else 0 := by
  classical
  by_cases h : a = b
  · subst b
    simp [emission, PMF.map_apply]
  · have key : ∀ c : A, Sym2.mk a b ≠ Sym2.mk c c := by
      intro c hc
      rcases Sym2.eq_iff.mp hc with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> exact h (ha.trans hb.symm)
    simp [emission, PMF.map_apply, key, h]

private lemma emission_false {A : Type*} [Fintype A] [DecidableEq A]
    (p : PMF A) (a b : A) :
    (emission p false (Sym2.mk a b)).toReal =
      if a = b then (p a).toReal ^ 2 else 2 * (p a).toReal * (p b).toReal := by
  classical
  have hw : ∀ c e : A, offspring (iidGenotype p) (c, e) = p c * p e := by
    intro c e
    rw [offspring_apply, gamete_iidGenotype]
  have mass : emission p false (Sym2.mk a b) =
      if a = b then p a * p a else p a * p b + p b * p a := by
    simp only [emission, Bool.false_eq_true, ite_false, PMF.map_apply, tsum_fintype,
      Fintype.sum_prod_type]
    by_cases h : a = b
    · subst b
      simp [hw, and_comm, ite_and]
    · have key : ∀ c e : A,
          (if Sym2.mk a b = Sym2.mk c e then offspring (iidGenotype p) (c, e) else 0) =
          (if a = c ∧ b = e then p a * p b else 0) +
          (if b = c ∧ a = e then p b * p a else 0) := by
        intro c e
        simp only [Sym2.eq_iff]
        split_ifs <;> simp_all [eq_comm]
      rw [ite_eq_right h]
      calc
        _ = ∑ c, ∑ e, ((if a = c ∧ b = e then p a * p b else 0) +
            (if b = c ∧ a = e then p b * p a else 0)) := by
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro e _
          simpa only [Sym2.eq_iff] using key c e
        _ = _ := by simp [Finset.sum_add_distrib, ite_and]
  rw [mass]
  split_ifs with h
  · rw [ENNReal.toReal_mul, sq]
  · rw [ENNReal.toReal_add (by exact ENNReal.mul_ne_top (p.apply_ne_top a) (p.apply_ne_top b))
      (by exact ENNReal.mul_ne_top (p.apply_ne_top b) (p.apply_ne_top a))]
    simp only [ENNReal.toReal_mul]
    ring

private lemma segment_count_spec (ρ : unitInterval) (hρ₁ : (ρ : ℝ) < 1) :
    IsProbabilityMeasure (segmentCount ρ) ∧ segmentCount ρ {0} = 0 ∧
      ∀ k : ℕ, segmentCount ρ {k + 1} =
        ENNReal.ofReal ((ρ : ℝ) ^ k * (1 - (ρ : ℝ))) := by
  have hp : unitInterval.symm ρ ≠ 0 := by
    intro h
    have hh := congrArg (fun z : unitInterval => (z : ℝ)) h
    simp only [unitInterval.coe_symm_eq] at hh
    change 1 - (ρ : ℝ) = 0 at hh
    linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold segmentCount
    infer_instance
  · rw [segmentCount, Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
    have pre : Nat.succ ⁻¹' ({0} : Set ℕ) = ∅ := by
      ext j
      simp
    rw [pre, measure_empty]
  · intro k
    rw [segmentCount, Measure.map_apply (by fun_prop) (measurableSet_singleton (k + 1))]
    have pre : Nat.succ ⁻¹' ({k + 1} : Set ℕ) = {k} := by
      ext j
      simp
    rw [pre, geometricMeasure_singleton hp]
    simp [unitInterval.coe_symm_eq]

private lemma sum_snoc {B : Type*} [Fintype B] (n : ℕ)
    (f : (Fin (n + 1) → B) → ℝ) :
    ∑ s, f s = ∑ t, ∑ s : Fin n → B, f (Fin.snoc s t) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 1) => B)).sum_comp f,
    Fintype.sum_prod_type]
  rfl

private lemma path_snoc (n : ℕ) (d : ℕ → ℝ) (R : ℝ) (ρ : unitInterval)
    (s : Fin (n + 1) → Bool) (t : Bool) :
    pathMass (n + 1) d R ρ (Fin.snoc s t) =
      pathMass n d R ρ s * transition R ρ (d n) (s (Fin.last n)) t := by
  unfold pathMass
  rw [Fin.prod_univ_castSucc]
  simp only [← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last,
    Fin.val_last, Fin.val_castSucc]
  have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
  rw [h0, Fin.snoc_castSucc]
  ring

private lemma path_total (n : ℕ) (d : ℕ → ℝ) (R : ℝ) (ρ : unitInterval) :
    ∑ s, pathMass n d R ρ s = 1 := by
  induction n with
  | zero =>
    rw [sum_snoc]
    simp [pathMass, stateMass, Fin.snoc]
  | succ n ih =>
    rw [sum_snoc]
    simp_rw [path_snoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, transition_row, mul_one]
    exact ih

private lemma path_nonneg (n : ℕ) (d : ℕ → ℝ) (hd : ∀ j : Fin n, 0 ≤ d j)
    (R : ℝ) (hR : 0 < R) (ρ : unitInterval)
    (hstate : ∀ t : Bool, 0 ≤ stateMass ρ t) (s : Fin (n + 1) → Bool) :
    0 ≤ pathMass n d R ρ s := by
  exact mul_nonneg (hstate (s 0))
    (Finset.prod_nonneg fun j _ => transition_nonneg R hR ρ (d j) (hd j) _ _)

private lemma path_marginal (n : ℕ) (d : ℕ → ℝ) (R : ℝ) (ρ : unitInterval)
    (m : Fin (n + 1)) (t : Bool) :
    (∑ s, if s m = t then pathMass n d R ρ s else 0) = stateMass ρ t := by
  classical
  induction n generalizing t with
  | zero =>
    rw [sum_snoc]
    have hm : m = 0 := Fin.eq_zero m
    subst m
    simp [pathMass, Fin.snoc, stateMass]
  | succ n ih =>
    refine Fin.lastCases ?_ (fun m => ?_) m
    · rw [sum_snoc]
      simp only [Fin.snoc_last, path_snoc]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      calc
        (∑ s, pathMass n d R ρ s * transition R ρ (d n) (s (Fin.last n)) t) =
            ∑ u : Bool, (∑ s, if s (Fin.last n) = u then pathMass n d R ρ s else 0) *
              transition R ρ (d n) u t := by
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro s _
          cases s (Fin.last n) <;> simp
        _ = stateMass ρ t := by
          simp_rw [ih (Fin.last n)]
          exact transition_stationary R ρ (d n) t
    · rw [sum_snoc, Finset.sum_comm]
      simp only [Fin.snoc_castSucc, path_snoc]
      calc
        _ = ∑ s, if s m = t then pathMass n d R ρ s else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases h : s m = t
          · simp only [h, ite_true, ← Finset.mul_sum, transition_row, mul_one]
          · simp [h]
        _ = stateMass ρ t := ih m t

private lemma pmf_real_total {B : Type*} [Fintype B] (q : PMF B) :
    ∑ b, (q b).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun b _ => q.apply_ne_top b), h]
  rfl

open scoped Classical in
private lemma pmf_real_map {B C : Type*} [Fintype B] (q : PMF B) (f : B → C)
    (c : C) : ((q.map f) c).toReal = ∑ b, if f b = c then (q b).toReal else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> simp_all
  · intro b _
    split_ifs
    · exact q.apply_ne_top b
    · exact ENNReal.zero_ne_top

private lemma emission_product_snoc {A : Type*} (n : ℕ) (p : ℕ → PMF A)
    (g : ℕ → Sym2 A) (s : Fin (n + 1) → Bool) (t : Bool) :
    (∏ m : Fin (n + 2), (emission (p m) ((Fin.snoc s t : Fin (n + 2) → Bool) m) (g m)).toReal) =
      (∏ m : Fin (n + 1), (emission (p m) (s m) (g m)).toReal) *
        (emission (p (n + 1)) t (g (n + 1))).toReal := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

private lemma forward_paths {A : Type*} (n : ℕ) (d : ℕ → ℝ) (R : ℝ)
    (ρ : unitInterval) (p : ℕ → PMF A) (g : ℕ → Sym2 A) (t : Bool) :
    forward d R ρ p g n t =
      ∑ s, if s (Fin.last n) = t then pathMass n d R ρ s *
        ∏ m : Fin (n + 1), (emission (p m) (s m) (g m)).toReal else 0 := by
  classical
  induction n generalizing t with
  | zero =>
    rw [sum_snoc]
    simp [forward, pathMass, Fin.snoc]
  | succ n ih =>
    rw [forward, sum_snoc]
    simp only [Fin.snoc_last, path_snoc, emission_product_snoc]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    simp_rw [ih]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum]
    cases s (Fin.last n) <;> simp <;> ring

private lemma exponential_spec (R : ℝ) (hR : 0 < R) :
    IsProbabilityMeasure (expMeasure R) ∧
      Integrable (fun x : ℝ => x) (expMeasure R) ∧
      (∫ x : ℝ, x ∂expMeasure R) = 1 / R := by
  let _ := isProbabilityMeasure_expMeasure hR
  have hzero : expMeasure R (Set.Iic 0) = 0 := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ENNReal.zero_ne_top).mp
    change (expMeasure R).real (Set.Iic 0) = (0 : ℝ≥0∞).toReal
    rw [← cdf_eq_real, cdf_expMeasure_eq hR]
    simp
  have hnn : 0 ≤ᵐ[expMeasure R] fun x : ℝ => x := by
    change ∀ᵐ x : ℝ ∂expMeasure R, 0 ≤ x
    rw [ae_iff]
    have hs : {a : ℝ | ¬0 ≤ a} = Set.Iio 0 := by
      ext a
      simp
    rw [hs]
    exact measure_mono_null Set.Iio_subset_Iic_self hzero
  have he : IntegrableOn (fun x : ℝ => Real.exp (-R * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hR) 0
  have htail : ∀ x : ℝ, 0 ≤ x →
      expMeasure R (Set.Ioi x) = ENNReal.ofReal (Real.exp (-R * x)) := by
    intro x hx
    rw [← survival R hR x hx, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hl : (∫⁻ x : ℝ, ENNReal.ofReal x ∂expMeasure R) =
      ∫⁻ x : ℝ in Set.Ioi 0, ENNReal.ofReal (Real.exp (-R * x)) := by
    rw [lintegral_eq_lintegral_meas_lt (expMeasure R) hnn measurable_id.aemeasurable]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact htail x hx.le
  have hi : Integrable (fun x : ℝ => x) (expMeasure R) := by
    apply (lintegral_ofReal_ne_top_iff_integrable measurable_id.aestronglyMeasurable hnn).mp
    change (∫⁻ x : ℝ, ENNReal.ofReal x ∂expMeasure R) ≠ ∞
    rw [hl]
    exact he.lintegral_lt_top.ne
  refine ⟨inferInstance, hi, ?_⟩
  rw [hi.integral_eq_integral_meas_lt hnn]
  calc
    _ = ∫ x : ℝ in Set.Ioi 0, Real.exp (-R * x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact survival R hR x hx.le
    _ = 1 / R := by
      rw [integral_exp_mul_Ioi (neg_neg_of_pos hR) 0]
      simp

private theorem tract_probability (R : ℝ) (hR : 0 < R) (ρ : unitInterval)
    (hρ : (ρ : ℝ) < 1) : IsProbabilityMeasure (tractLaw R ρ) := by
  let _ := isProbabilityMeasure_expMeasure hR
  have hp : unitInterval.symm ρ ≠ 0 := by
    intro h
    have hh := congrArg (fun z : unitInterval => (z : ℝ)) h
    rw [unitInterval.coe_symm_eq] at hh
    change 1 - (ρ : ℝ) = 0 at hh
    linarith
  constructor
  rw [tractLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  have hn : geometricMeasure (unitInterval.symm ρ) Set.univ = 1 := measure_univ
  rw [geometricMeasure_eq hp, Measure.sum_apply _ MeasurableSet.univ] at hn
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one] at hn
  simpa only [geometricMeasure_singleton hp] using hn

private theorem transform_exponential (R : ℝ) (hR : 0 < R) (t : ℝ) :
    charFun (expMeasure R) t = (R : ℂ) / ((R : ℂ) - (t : ℂ) * Complex.I) := by
  rw [charFun_apply_real, expMeasure, gammaMeasure]
  rw [integral_withDensity_eq_integral_toReal_smul
      (show Measurable (gammaPDF 1 R) by unfold gammaPDF; fun_prop)
      (Filter.Eventually.of_forall (fun x => (show gammaPDF 1 R x < ∞ by rw [gammaPDF]; exact ENNReal.ofReal_lt_top)))]
  have density : ∀ x : ℝ, (gammaPDF 1 R x).toReal =
      if 0 ≤ x then R * Real.exp (-R * x) else 0 := by
    intro x
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg (by norm_num) hR x)]
    simp [gammaPDFReal, Real.Gamma_one, neg_mul]
  simp_rw [density]
  rw [show (fun x : ℝ => (if 0 ≤ x then R * Real.exp (-R * x) else 0) •
      Complex.exp ((t : ℂ) * x * Complex.I)) =
      (Set.Ici (0 : ℝ)).indicator (fun x : ℝ =>
        (R : ℂ) * Complex.exp ((-(R : ℂ) + (t : ℂ) * Complex.I) * x)) from by
    funext x
    by_cases hx : 0 ≤ x
    · simp only [hx, ite_true, Set.indicator, Set.mem_Ici, Complex.real_smul]
      rw [Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    · simp [hx]]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using neg_neg_of_pos hR) 0]
  simp
  rw [show (-(R : ℂ) + (t : ℂ) * Complex.I) = -((R : ℂ) - (t : ℂ) * Complex.I) from by ring]
  rw [neg_div_neg_eq, one_div, div_eq_mul_inv]

private theorem transform_tract (R : ℝ) (hR : 0 < R) (ρ : unitInterval)
    (hρ : (ρ : ℝ) < 1) (t : ℝ) :
    charFun (tractLaw R ρ) t =
      ((1 - (ρ : ℝ) : ℝ) : ℂ) * charFun (expMeasure R) t /
        (1 - (ρ : ℂ) * charFun (expMeasure R) t) := by
  let _ := isProbabilityMeasure_expMeasure hR
  let _ := tract_probability R hR ρ hρ
  have hp : unitInterval.symm ρ ≠ 0 := by
    intro h
    have hh := congrArg (fun z : unitInterval => (z : ℝ)) h
    rw [unitInterval.coe_symm_eq] at hh
    change 1 - (ρ : ℝ) = 0 at hh
    linarith
  let c := charFun (expMeasure R) t
  have hc : ‖(ρ : ℂ) * c‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ρ.property.1]
    have hn : ‖c‖ ≤ 1 := norm_charFun_le_one t
    nlinarith [norm_nonneg c, ρ.property.1]
  have hprod : ∀ k : ℕ, charFun
      (Measure.map (fun x : Fin (k + 1) → ℝ => ∑ i, x i)
        (Measure.pi fun _ : Fin (k + 1) => expMeasure R)) t = c ^ (k + 1) := by
    intro k
    rw [charFun_map_sum_pi_eq_prod]
    simp [c]
  have hi : Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * x * Complex.I))
      (tractLaw R ρ) := (integrable_const (1 : ℝ)).mono (by fun_prop) (by
        filter_upwards [] with x
        simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im])
  rw [charFun_apply_real, tractLaw, integral_sum_measure hi]
  simp_rw [integral_smul_measure, ← charFun_apply_real, hprod]
  have weight : ∀ k : ℕ, (geometricMeasure (unitInterval.symm ρ) {k}).toReal =
      (ρ : ℝ) ^ k * (1 - (ρ : ℝ)) := by
    intro k
    change (geometricMeasure (unitInterval.symm ρ)).real {k} = _
    rw [geometricMeasure_real_singleton hp]
    simp [unitInterval.coe_symm_eq]
  simp_rw [weight, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  calc
    _ = ∑' k : ℕ, (((1 - (ρ : ℝ) : ℝ) : ℂ) * c) * ((ρ : ℂ) * c) ^ k := by
      apply tsum_congr
      intro k
      rw [mul_pow, pow_succ]
      ring
    _ = (((1 - (ρ : ℝ) : ℝ) : ℂ) * c) * (1 - (ρ : ℂ) * c)⁻¹ :=
      ((hasSum_geometric_of_norm_lt_one hc).mul_left _).tsum_eq
    _ = _ := by rw [div_eq_mul_inv]

private theorem tract_identity (R : ℝ) (hR : 0 < R) (ρ : unitInterval)
    (hρ : (ρ : ℝ) < 1) : tractLaw R ρ = expMeasure (R * (1 - (ρ : ℝ))) := by
  let _ := tract_probability R hR ρ hρ
  have hrate : 0 < R * (1 - (ρ : ℝ)) := mul_pos hR (sub_pos.mpr hρ)
  let _ := isProbabilityMeasure_expMeasure hrate
  apply Measure.ext_of_charFun
  funext t
  rw [transform_tract R hR ρ hρ, transform_exponential R hR,
    transform_exponential _ hrate]
  have ha : (R : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hb : ((R * (1 - (ρ : ℝ)) : ℝ) : ℂ) - (t : ℂ) * Complex.I ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    rcases hh with hh | hh
    · exact hR.ne' hh
    · exact (sub_pos.mpr hρ).ne' hh
  have hc : 1 - (ρ : ℂ) * ((R : ℂ) / ((R : ℂ) - (t : ℂ) * Complex.I)) ≠ 0 := by
    intro h
    have hmul := congrArg (fun z : ℂ => z * ((R : ℂ) - (t : ℂ) * Complex.I)) h
    field_simp [ha] at hmul
    apply hb
    push_cast
    linear_combination hmul
  field_simp [ha, hb, hc]
  push_cast
  ring

/-- **Single-class HBD model (1R).** With rate `R > 0`, HBD mixing coefficient
`0 < ρ < 1`, and nonnegative inter-marker genetic distances, the hidden genome
is a two-state Markov chain with the four transition probabilities below.
No coancestry change has probability `exp (-R * d)`; a change redraws the state
with HBD probability `ρ`. HBD emissions duplicate an allele, while non-HBD
emissions have unordered Hardy–Weinberg masses `pᵢ²` and `2 pᵢ pⱼ`.

The stationary distribution is `(ρ, 1 - ρ)`. Stationary initialization gives
expected HBD proportion `ρ`, here expressed for every normalized nonnegative
choice of marker weights. There are `n + 1` markers, indexed by `Fin (n + 1)`;
alleles form a finite nonempty type and each marker has a normalized law `p`.
Given the hidden states, marker emissions are independent, as expressed by
the product in the observation-law clause.

Conditional on a count of `k + 1` segments, the tract model uses the sum of
`k + 1` independent rate-`R` exponential lengths. Their mean is `1 / R`; the
number of consecutive HBD segments is positive geometric with success
probability `1 - ρ`. Their sum, an untruncated IBD tract, is exponential of rate
`R * (1 - ρ)` and has mean `1 / (R * (1 - ρ))`. The forward algorithm equals the
observed likelihood obtained by summing over hidden paths.

Source: T. Druet and M. Gautier, "A hidden Markov model to estimate
homozygous-by-descent probabilities associated with nested layers of ancestors",
Theoretical Population Biology (2022), Section 2.1.1, Eqs. (1)–(3),
https://doi.org/10.1016/j.tpb.2022.03.001 (the 1R model of Leutenegger et al.,
American Journal of Human Genetics, 2003). -/
public theorem singleClassHBD_specification
    (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A]
    (n : ℕ) (d : ℕ → ℝ) (hd : ∀ j : Fin n, 0 ≤ d j)
    (R : ℝ) (hR : 0 < R) (ρ : unitInterval)
    (hρ₀ : 0 < (ρ : ℝ)) (hρ₁ : (ρ : ℝ) < 1) (p : ℕ → PMF A) :
    (∀ x : ℝ, 0 ≤ x →
      transition R ρ x true true = Real.exp (-R * x) +
        (1 - Real.exp (-R * x)) * (ρ : ℝ) ∧
      transition R ρ x false true = (1 - Real.exp (-R * x)) * (ρ : ℝ) ∧
      transition R ρ x false false = Real.exp (-R * x) +
        (1 - Real.exp (-R * x)) * (1 - (ρ : ℝ)) ∧
      transition R ρ x true false =
        (1 - Real.exp (-R * x)) * (1 - (ρ : ℝ)) ∧
      (∀ s t : Bool, 0 ≤ transition R ρ x s t) ∧
      (∀ s : Bool, ∑ t : Bool, transition R ρ x s t = 1) ∧
      (∀ t : Bool, ∑ s : Bool, stateMass ρ s * transition R ρ x s t = stateMass ρ t) ∧
      (expMeasure R (Set.Ioi x)).toReal = Real.exp (-R * x)) ∧
    (∀ m : ℕ, ∀ a b : A,
      (emission (p m) true (Sym2.mk a b)).toReal =
        (if a = b then (p m a).toReal else 0) ∧
      (emission (p m) false (Sym2.mk a b)).toReal =
        (if a = b then (p m a).toReal ^ 2
        else 2 * (p m a).toReal * (p m b).toReal)) ∧
    (∃ Q : PMF (Fin (n + 1) → Bool),
      (∀ s, (Q s).toReal = pathMass n d R ρ s) ∧
      (∀ m : Fin (n + 1), ∀ t : Bool,
        ((Q.map (fun s => s m)) t).toReal = stateMass ρ t) ∧
      (∀ w : Fin (n + 1) → ℝ, (∀ m, 0 ≤ w m) → (∑ m, w m) = 1 →
        (∑ s, (Q s).toReal * ∑ m, w m * (if s m then 1 else 0)) = (ρ : ℝ)) ∧
      (∃ O : PMF (Fin (n + 1) → Sym2 A), ∀ g : ℕ → Sym2 A,
        (O (fun m => g m)).toReal =
          ∑ s, (Q s).toReal * ∏ m : Fin (n + 1),
            (emission (p m) (s m) (g m)).toReal) ∧
      (∀ g : ℕ → Sym2 A,
        likelihood n d R ρ p g =
          ∑ s, (Q s).toReal * ∏ m : Fin (n + 1),
            (emission (p m) (s m) (g m)).toReal)) ∧
    (IsProbabilityMeasure (expMeasure R) ∧
      Integrable (fun x : ℝ => x) (expMeasure R) ∧
      (∫ x : ℝ, x ∂expMeasure R) = 1 / R) ∧
    (IsProbabilityMeasure (segmentCount ρ) ∧ segmentCount ρ {0} = 0 ∧
      ∀ k : ℕ, segmentCount ρ {k + 1} =
        ENNReal.ofReal ((ρ : ℝ) ^ k * (1 - (ρ : ℝ)))) ∧
    (tractLaw R ρ = expMeasure (R * (1 - (ρ : ℝ))) ∧
      IsProbabilityMeasure (tractLaw R ρ) ∧
      Integrable (fun x : ℝ => x) (tractLaw R ρ) ∧
      (∫ x : ℝ, x ∂tractLaw R ρ) = 1 / (R * (1 - (ρ : ℝ))))
    := by
  refine ⟨?_, ?_, ?_, ?_, segment_count_spec ρ hρ₁, ?_⟩
  · intro x hx
    refine ⟨?_, ?_, ?_, ?_, transition_nonneg R hR ρ x hx,
      transition_row R ρ x, transition_stationary R ρ x, survival R hR x hx⟩ <;>
      simp [transition, stateMass]
  · intro m a b
    exact ⟨emission_true (p m) a b, emission_false (p m) a b⟩
  · classical
    have hstate : ∀ t : Bool, 0 ≤ stateMass ρ t := by
      intro t
      cases t
      · exact sub_nonneg.mpr hρ₁.le
      · exact hρ₀.le
    let Q : PMF (Fin (n + 1) → Bool) := PMF.ofFintype
      (fun s => ENNReal.ofReal (pathMass n d R ρ s)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => path_nonneg n d hd R hR ρ hstate s),
          path_total]
        exact ENNReal.ofReal_one)
    have hQ : ∀ s, (Q s).toReal = pathMass n d R ρ s := fun s =>
      ENNReal.toReal_ofReal (path_nonneg n d hd R hR ρ hstate s)
    have hm : ∀ m : Fin (n + 1), ∀ t : Bool,
        ((Q.map (fun s => s m)) t).toReal = stateMass ρ t := by
      intro m t
      rw [pmf_real_map]
      simp_rw [hQ]
      exact path_marginal n d R ρ m t
    refine ⟨Q, hQ, hm, ?_, ?_, ?_⟩
    · intro w _ hw
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have each : ∀ m : Fin (n + 1),
          (∑ s, (Q s).toReal * (w m * (if s m then 1 else 0))) = w m * (ρ : ℝ) := by
        intro m
        calc
          _ = w m * ∑ s, if s m = true then pathMass n d R ρ s else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            rw [hQ]
            cases s m <;> simp [mul_comm]
          _ = w m * (ρ : ℝ) := by rw [path_marginal]; rfl
      simp_rw [each]
      rw [← Finset.sum_mul, hw, one_mul]
    · let f (g : Fin (n + 1) → Sym2 A) : ℝ :=
        ∑ s, (Q s).toReal * ∏ m : Fin (n + 1), (emission (p m) (s m) (g m)).toReal
      have hf : ∀ g, 0 ≤ f g := by
        intro g
        exact Finset.sum_nonneg fun s _ => mul_nonneg ENNReal.toReal_nonneg
          (Finset.prod_nonneg fun m _ => ENNReal.toReal_nonneg)
      have ht : ∑ g, f g = 1 := by
        unfold f
        rw [Finset.sum_comm]
        calc
          _ = ∑ s, (Q s).toReal * ∏ m : Fin (n + 1),
              ∑ a : Sym2 A, (emission (p m) (s m) a).toReal := by
            apply Finset.sum_congr rfl
            intro s _
            rw [← Finset.mul_sum, Fintype.prod_sum]
          _ = 1 := by
            simp only [pmf_real_total, Finset.prod_const_one, mul_one]
      let O : PMF (Fin (n + 1) → Sym2 A) := PMF.ofFintype
        (fun g => ENNReal.ofReal (f g)) (by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => hf g), ht]
          exact ENNReal.ofReal_one)
      exact ⟨O, fun g => ENNReal.toReal_ofReal (hf (fun m => g m))⟩
    · intro g
      rw [likelihood]
      simp_rw [forward_paths]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [hQ]
      cases s (Fin.last n) <;> simp
  · exact exponential_spec R hR
  · have hrate : 0 < R * (1 - (ρ : ℝ)) := mul_pos hR (sub_pos.mpr hρ₁)
    have heq := tract_identity R hR ρ hρ₁
    refine ⟨heq, tract_probability R hR ρ hρ₁, ?_, ?_⟩
    · rw [heq]
      exact (exponential_spec _ hrate).2.1
    · rw [heq]
      exact (exponential_spec _ hrate).2.2

end WantedExt.Biology.SingleClassHBDWanted
