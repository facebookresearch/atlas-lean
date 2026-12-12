/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Algebra.Logarithm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Algebra.Group.Units

/-!
# Exponential and logarithm near the origin of a p-adic field

## References

* J. S. Milne, *Class Field Theory*, v4.03 (2020), proof of Lemma III.2.4, p. 104.
* J. S. Milne, *Algebraic Number Theory*, v3.08 (2020), Example 7.29, pp. 118–119.
-/

open Filter FormalMultilinearSeries NormedSpace
open scoped Topology NNReal ENNReal

namespace Padic

section Germ

variable (K : Type*) [NontriviallyNormedField K] [CharZero K]

-- Composition is a finite expression in rational coefficients. We can identify the
-- formal coefficients over the reals before evaluating the series in the p-adic topology.
private noncomputable abbrev series (a : ℕ → ℚ) : FormalMultilinearSeries K K K :=
  .ofScalars K (fun n => (a n : K))

private def compCoeff (a b : ℕ → ℚ) (n : ℕ) : ℚ :=
  ∑ c : Composition n, a c.length * ∏ i, b (c.blocksFun i)

private lemma coeff_comp (a b : ℕ → ℚ) (n : ℕ) :
    ((series K a).comp (series K b)).coeff n = (compCoeff a b n : K) := by
  classical
  simp [coeff, FormalMultilinearSeries.comp, FormalMultilinearSeries.compAlongComposition_apply,
    series, FormalMultilinearSeries.ofScalars, FormalMultilinearSeries.applyComposition,
    compCoeff, Function.comp_def, List.prod_ofFn]

private lemma transfer_comp (a b c : ℕ → ℚ)
    (h : (series ℝ a).comp (series ℝ b) = series ℝ c) :
    (series K a).comp (series K b) = series K c := by
  have hc (n : ℕ) : compCoeff a b n = c n := by
    have he := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ => p.coeff n) h
    rw [coeff_comp, coeff_ofScalars] at he
    exact_mod_cast he
  ext n
  simp only [apply_eq_prod_smul_coeff, coeff_comp, hc, coeff_ofScalars]

private def expC (n : ℕ) : ℚ := (n.factorial : ℚ)⁻¹
private def logC (n : ℕ) : ℚ := (-1 : ℚ) ^ (n + 1) / n
private def idC (z : ℚ) : ℕ → ℚ | 0 => z | 1 => 1 | _ + 2 => 0

private lemma exp_eq_series : expSeries K K = series K expC := by
  simp [expSeries_eq_ofScalars, series, expC]

private lemma log_eq_series : logSeries K K = series K logC := by
  simp [logSeries_eq_ofScalars, series, logC]

omit [CharZero K] in
private lemma id_eq_series (z : ℚ) :
    (ContinuousLinearMap.id K K).fpowerSeries (z : K) = series K (idC z) := by
  ext n
  cases n with
  | zero => simp [ContinuousLinearMap.fpowerSeries, series, ofScalars, idC]
  | succ n => cases n <;> simp [ContinuousLinearMap.fpowerSeries, series, ofScalars, idC]

private lemma log_exp_comp : (series K logC).comp (series K expC) = series K (idC 0) := by
  apply transfer_comp
  have he : HasFPowerSeriesAt Real.exp (series ℝ expC) 0 := by
    rw [Real.exp_eq_exp_ℝ, ← exp_eq_series]; exact exp_hasFPowerSeriesAt_zero
  have hl : HasFPowerSeriesAt Real.log (series ℝ logC) (Real.exp 0) := by
    simpa [series, logC, pow_succ] using hasFPowerSeriesAt_log_one
  have hi := (ContinuousLinearMap.id ℝ ℝ).hasFPowerSeriesAt (0 : ℝ)
  rw [show (0 : ℝ) = (↑(0 : ℚ) : ℝ) by simp, id_eq_series] at hi
  simp only [Rat.cast_zero] at hi
  exact (hl.comp he).eq_formalMultilinearSeries_of_eventually hi (by simp)

private lemma exp_log_comp : (series K expC).comp (series K logC) = series K (idC 1) := by
  apply transfer_comp
  have he : HasFPowerSeriesAt Real.exp (series ℝ expC) (Real.log 1) := by
    rw [Real.log_one, Real.exp_eq_exp_ℝ, ← exp_eq_series]; exact exp_hasFPowerSeriesAt_zero
  have hl : HasFPowerSeriesAt Real.log (series ℝ logC) 1 := by
    simpa [series, logC, pow_succ] using hasFPowerSeriesAt_log_one
  have hi := (ContinuousLinearMap.id ℝ ℝ).hasFPowerSeriesAt (1 : ℝ)
  rw [show (1 : ℝ) = (↑(1 : ℚ) : ℝ) by simp, id_eq_series] at hi
  simp only [Rat.cast_one] at hi
  apply (he.comp hl).eq_formalMultilinearSeries_of_eventually hi
  filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx using Real.exp_log hx

variable [CompleteSpace K]

private lemma log_series_at (h : 0 < (logSeries K K).radius) :
    HasFPowerSeriesAt log (series K logC) (1 : K) := by
  have hl := ((logSeries K K).hasFPowerSeriesOnBall h).hasFPowerSeriesAt.comp_sub (1 : K)
  simpa [log_eq_logSeries_sum K, log_eq_series, Function.comp_def] using hl

omit [CharZero K] [CompleteSpace K] in
private lemma ev_eq_of_series {p : FormalMultilinearSeries K K K} {x : K} {f g : K → K}
    (hf : HasFPowerSeriesAt f p x) (hg : HasFPowerSeriesAt g p x) : f =ᶠ[𝓝 x] g := by
  filter_upwards [hf.eventually_hasSum_sub, hg.eventually_hasSum_sub]
    with y hy hz using hy.unique hz

private lemma inverse_germs (h₁ : 0 < (expSeries K K).radius) (h₂ : 0 < (logSeries K K).radius) :
    (∀ᶠ x : K in 𝓝 0, log (exp x) = x) ∧ (∀ᶠ y : K in 𝓝 1, exp (log y) = y) := by
  have he := hasFPowerSeriesAt_exp_zero_of_radius_pos h₁
  rw [exp_eq_series] at he
  have hl := log_series_at K h₂
  have hle := (show HasFPowerSeriesAt log (series K logC) (exp (0 : K)) by simpa using hl).comp he
  have hel := (show HasFPowerSeriesAt exp (series K expC) (log (1 : K)) by simpa using he).comp hl
  rw [log_exp_comp, ← id_eq_series, Rat.cast_zero] at hle
  rw [exp_log_comp, ← id_eq_series, Rat.cast_one] at hel
  exact ⟨ev_eq_of_series K hle ((ContinuousLinearMap.id K K).hasFPowerSeriesAt 0),
    ev_eq_of_series K hel ((ContinuousLinearMap.id K K).hasFPowerSeriesAt 1)⟩

end Germ

section Radius

variable (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]

private noncomputable def cutoff (p : ℕ) : ℝ≥0 :=
  ⟨(p : ℝ) ^ (-(1 / ((p : ℝ) - 1))), by positivity⟩

private lemma cutoff_pos : 0 < cutoff p := by
  have : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  change 0 < (p : ℝ) ^ _
  positivity

private lemma factorial_estimate (n : ℕ) :
    ‖(n.factorial : K)‖⁻¹ * (cutoff p : ℝ) ^ n ≤ 1 := by
  have hp := (Fact.out : p.Prime)
  have hp₁ : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnrm : ‖(n.factorial : K)‖ = (p : ℝ) ^ (-(multiplicity p n.factorial : ℤ)) := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation
      (by exact_mod_cast n.factorial_ne_zero), Padic.valuation_natCast]
  rw [hnrm, zpow_neg, inv_inv, zpow_natCast]
  change (p : ℝ) ^ multiplicity p n.factorial * ((p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) ^ n ≤ 1
  rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_natCast ((p : ℝ) ^ _),
    ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
  apply Real.rpow_le_one_of_one_le_of_nonpos hp₁.le
  have hv : (p - 1) * multiplicity p n.factorial ≤ n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hn).le
  have hv' : ((p : ℝ) - 1) * (multiplicity p n.factorial : ℝ) ≤ n := by
    have hcast : ((p - 1 : ℕ) : ℝ) * (multiplicity p n.factorial : ℝ) ≤ n := by exact_mod_cast hv
    simpa [Nat.cast_sub hp.pos] using hcast
  field_simp [sub_pos.mpr hp₁]
  nlinarith

private lemma cutoff_le_radius :
    ↑(cutoff p) ≤ (expSeries K K).radius ∧ ↑(cutoff p) ≤ (logSeries K K).radius := by
  constructor
  · apply le_radius_of_bound _ 1
    intro n
    simpa [expSeries_eq_ofScalars, ofScalars_norm] using factorial_estimate p K n
  · apply le_radius_of_bound _ 1
    intro n
    rw [logSeries_eq_ofScalars, ofScalars_norm]
    rcases n with _ | m
    · simp
    · have : CharZero K := Algebra.charZero_of_charZero ℚ_[p] K
      have hfac : ‖((m + 1).factorial : K)‖ ≤ ‖(m + 1 : K)‖ := by
        rw [Nat.factorial_succ, Nat.cast_mul, norm_mul, Nat.cast_add_one]
        apply mul_le_of_le_one_right (norm_nonneg _)
        rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
        exact IsUltrametricDist.norm_natCast_le_one _ _
      calc
        _ = ‖(m + 1 : K)‖⁻¹ * (cutoff p : ℝ) ^ (m + 1) := by simp [norm_div, norm_pow]
        _ ≤ _ := (mul_le_mul_of_nonneg_right (inv_anti₀ (norm_pos_iff.mpr (by
          exact_mod_cast (m + 1).factorial_ne_zero)) hfac) (by positivity)).trans
          (factorial_estimate p K (m + 1))

end Radius

section Groups

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  [CompleteSpace K] [ProperSpace K]

local notation "O" => Valuation.integer (NormedField.valuation (K := K))

private lemma open_subgroup_equiv (he : 0 < (expSeries K K).radius)
    (hl : 0 < (logSeries K K).radius) :
    ∃ (V : OpenAddSubgroup O) (U : OpenSubgroup Oˣ),
      V.toAddSubgroup.FiniteIndex ∧ U.toSubgroup.FiniteIndex ∧
      ∃ e : Multiplicative V ≃ₜ* U,
        (∀ v : V, HasSum (fun n : ℕ => ((v : O) : K) ^ n / n.factorial)
          ((↑(e (Multiplicative.ofAdd v)) : Oˣ) : K)) ∧
        ∀ u : U, HasSum (fun n : ℕ => (-1 : K) ^ (n + 1) / n * (((u : Oˣ) : K) - 1) ^ n)
          (↑(e.symm u).toAdd : O) := by
  classical
  have hcompact : CompactSpace O := by
    apply isCompact_iff_compactSpace.mp
    convert isCompact_closedBall (0 : K) 1 using 1
    ext x
    simp only [SetLike.mem_coe, Valuation.mem_integer_iff, NormedField.valuation_apply,
      Metric.mem_closedBall, dist_zero_right]
    rfl
  obtain ⟨hleft, hright⟩ := inverse_germs K he hl
  have he0 : Tendsto (exp : K → K) (𝓝 0) (𝓝 1) := by
    simpa [ContinuousAt] using (hasFPowerSeriesAt_exp_zero_of_radius_pos he).continuousAt
  have hlog := (log_series_at K hl).eventually_hasSum_sub
  have hnear : ∀ᶠ x : K in 𝓝 0,
      ‖exp x‖ ≤ 1 ∧ log (exp x) = x ∧ x ∈ Metric.eball 0 (expSeries K K).radius ∧
      HasSum (fun n : ℕ => (-1 : K) ^ (n + 1) / n * (exp x - 1) ^ n) (log (exp x)) := by
    filter_upwards [hleft, he0.eventually (Metric.ball_mem_nhds (1 : K) zero_lt_one),
      Metric.eball_mem_nhds (0 : K) he, he0.eventually hlog] with x hx hnorm hball hsum
    have hlt : ‖exp x - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hnorm
    have hle := IsUltrametricDist.norm_add_le_max (exp x - 1) (1 : K)
    rw [sub_add_cancel, norm_one, max_eq_right hlt.le] at hle
    rw [← log_eq_series] at hsum
    exact ⟨hle, hx, hball, by simpa only [logSeries_apply_eq, smul_eq_mul] using hsum⟩
  obtain ⟨r, hr, hgood⟩ := Metric.mem_nhds_iff.mp hnear
  let V : OpenAddSubgroup O :=
    { carrier := {x | ‖(x : K)‖ < r}
      zero_mem' := by simpa
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max (x : K) y).trans_lt
        (max_lt hx hy)
      neg_mem' := fun {x} hx => by
        change ‖-(x : K)‖ < r
        rwa [norm_neg]
      isOpen' := isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const }
  have hv (x : V) := hgood (a := ((x : O) : K)) (by
    simpa [Metric.mem_ball] using (show ‖((x : O) : K)‖ < r from x.2))
  -- The exponential maps a sufficiently small additive ball into the units. The inverse
  -- identity on this ball gives injectivity.
  let f : Multiplicative V →* O :=
    { toFun := fun x => ⟨exp ((x.toAdd : O) : K), (hv x.toAdd).1⟩
      map_one' := Subtype.ext (by change exp (0 : K) = 1; simp)
      map_mul' := fun x y => Subtype.ext (exp_add_of_commute_of_mem_ball (Commute.all _ _)
        (hv x.toAdd).2.2.1 (hv y.toAdd).2.2.1) }
  let F := f.toHomUnits
  have hinj : Function.Injective F := by
    intro x y hxy
    have h := congrArg (fun u : Oˣ => log (u : K)) hxy
    change log (exp ((x.toAdd : O) : K)) = log (exp ((y.toAdd : O) : K)) at h
    rw [(hv x.toAdd).2.1, (hv y.toAdd).2.1] at h
    exact congrArg Multiplicative.ofAdd (Subtype.ext (Subtype.ext h))
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun x : Multiplicative V => ((x.toAdd : O) : K)) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact (continuousOn_exp (𝕂 := K)).comp_continuous hc (fun x => (hv x.toAdd).2.2.1)
  have hF : Continuous F := Units.continuous_iff.mpr ⟨hf, hf.comp continuous_inv⟩
  -- Near one, the logarithm lands back in the additive ball, so the image is open.
  have hopen : IsOpen (F.range : Set Oˣ) := by
    apply F.range.isOpen_of_mem_nhds (g := 1)
    have hcoe : Tendsto (fun u : Oˣ => (u : K)) (𝓝 1) (𝓝 1) :=
      (continuous_subtype_val.comp Units.continuous_val).continuousAt
    have hl1 : Tendsto (log : K → K) (𝓝 1) (𝓝 0) := by
      simpa [ContinuousAt] using (log_series_at K hl).continuousAt
    filter_upwards [hcoe.eventually hright,
      (hl1.comp hcoe).eventually (Metric.ball_mem_nhds 0 (lt_min hr zero_lt_one))] with u hu hlogu
    have hx : ‖log (u : K)‖ < min r 1 := by simpa [Metric.mem_ball] using hlogu
    let x : O := ⟨log (u : K), (lt_of_lt_of_le hx (min_le_right _ _)).le⟩
    let v : V := ⟨x, hx.trans_le (min_le_left _ _)⟩
    exact ⟨Multiplicative.ofAdd v, Units.ext (Subtype.ext hu)⟩
  let U : OpenSubgroup Oˣ := ⟨F.range, hopen⟩
  let e : Multiplicative V ≃* U := MonoidHom.ofInjective hinj
  have hV : CompactSpace V := isCompact_iff_compactSpace.mp V.isClosed.isCompact
  have hec : Continuous e := hF.subtype_mk _
  let E : Multiplicative V ≃ₜ* U :=
    { e with continuous_toFun := hec
             continuous_invFun := hec.continuous_symm_of_equiv_compact_to_t2 }
  have : Finite (O ⧸ V.toAddSubgroup) := V.toAddSubgroup.quotient_finite_of_isOpen V.isOpen
  have : Finite (Oˣ ⧸ U.toSubgroup) := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  refine ⟨V, U, AddSubgroup.finiteIndex_of_finite_quotient,
    Subgroup.finiteIndex_of_finite_quotient, E, fun v =>
      expSeries_div_hasSum_exp_of_mem_ball K ((v : O) : K) (hv v).2.2.1, ?_⟩
  intro u
  obtain ⟨x, rfl⟩ := E.surjective u
  rw [E.symm_apply_apply]
  exact (hv x.toAdd).2.1 ▸ (hv x.toAdd).2.2.2

end Groups

section LocalField

variable (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K]

omit [FiniteDimensional ℚ_[p] K] in
private lemma small_mem_exp_ball {x : K} (hx : ‖x‖ < (cutoff p : ℝ)) :
    x ∈ Metric.eball 0 (expSeries K K).radius := by
  apply lt_of_lt_of_le _ (cutoff_le_radius p K).1
  rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast cutoff_pos p)).mpr hx

/-- **The local exponential isomorphism.** Let $K$ be a finite extension of $\mathbb Q_p$ with
its norm extending $|p|_p=1/p$, and $O=\{x\in K:\|x\|\le1\}$. The series $\sum_{n\ge0}x^n/n!$
converges to $\exp(x)$ for $\|x\|<p^{-1/(p-1)}$, equivalently for
$\mathrm{ord}_K(x)>\mathrm{ord}_K(p)/(p-1)$ with $\mathrm{ord}_K(0)=+\infty$.
There are open finite-index subgroups $V\subseteq (O,+)$ and $U\subseteq O^\times$ such that
$\exp:V\to U$ is a topological group isomorphism. Its inverse on $U$ is given by the series
$\sum_{n\ge1}(-1)^{n+1}(u-1)^n/n$.
Source: J. S. Milne, *Class Field Theory*, v4.03, proof of Lemma III.2.4, p. 104, and proof of
Proposition VII.6.8 for the finite indices. -/
public theorem exp_open_subgroups :
    letI := IsUltrametricDist.of_normedAlgebra (L := K) ℚ_[p]
    let O := (NormedField.valuation (K := K)).integer
    (∀ x : K, ‖x‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) →
      HasSum (fun n : ℕ => x ^ n / n.factorial) (exp x)) ∧
    ∃ (V : OpenAddSubgroup O) (U : OpenSubgroup Oˣ),
      V.toAddSubgroup.FiniteIndex ∧ U.toSubgroup.FiniteIndex ∧
      ∃ e : Multiplicative V ≃ₜ* U,
        (∀ v : V, HasSum (fun n : ℕ => ((v : O) : K) ^ n / n.factorial)
          ((↑(e (Multiplicative.ofAdd v)) : Oˣ) : K)) ∧
        ∀ u : U, HasSum (fun n : ℕ => (-1 : K) ^ (n + 1) / n * (((u : Oˣ) : K) - 1) ^ n)
          (↑(e.symm u).toAdd : O) := by
  have := IsUltrametricDist.of_normedAlgebra (L := K) ℚ_[p]
  have : CharZero K := Algebra.charZero_of_charZero ℚ_[p] K
  have : ProperSpace K := FiniteDimensional.proper ℚ_[p] K
  have h := cutoff_le_radius p K
  have hpos : (0 : ℝ≥0∞) < cutoff p := by exact_mod_cast cutoff_pos p
  exact ⟨fun x hx => expSeries_div_hasSum_exp_of_mem_ball K x (small_mem_exp_ball p K hx),
    open_subgroup_equiv K (hpos.trans_le h.1) (hpos.trans_le h.2)⟩

end LocalField

/-- **Vanishing of the exponential terms over $\mathbb Q_p$.** For $x\in\mathbb Q_p$,
$x^n/n!$ tends to zero as $n\to\infty$ if and only if $|x|_p<p^{-1/(p-1)}$.
Source: J. S. Milne, *Algebraic Number Theory*, v3.08, Example 7.29, pp. 118–119. -/
public theorem tendsto_exp_term_zero_iff (p : ℕ) [Fact p.Prime] (x : ℚ_[p]) :
    Tendsto (fun n : ℕ => x ^ n / n.factorial) atTop (𝓝 0) ↔
      ‖x‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1))) := by
  constructor
  · intro ht
    by_contra! h
    have hp := (Fact.out : p.Prime)
    have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have ht' : Tendsto (fun k : ℕ => ‖x ^ (p ^ k) / ((p ^ k).factorial : ℚ_[p])‖) atTop
        (𝓝 0) := by
      simpa only [Function.comp_def, norm_zero] using
        ht.norm.comp (tendsto_pow_atTop_atTop_of_one_lt hp.one_lt)
    have hr : (0 : ℝ) < (cutoff p : ℝ) := cutoff_pos p
    obtain ⟨k, hk⟩ := (ht'.eventually_lt_const hr).exists
    apply hk.not_ge
    change (cutoff p : ℝ) ≤ ‖x ^ (p ^ k) / ((p ^ k).factorial : ℚ_[p])‖
    rw [norm_div, norm_pow, Padic.norm_eq_zpow_neg_valuation (x := ((p ^ k).factorial : ℚ_[p])) (by
      exact_mod_cast (p ^ k).factorial_ne_zero), Padic.valuation_natCast, zpow_neg, div_inv_eq_mul,
      zpow_natCast, hp.multiplicity_factorial_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cutoff p).coe_nonneg h _) (by
      positivity))
    apply le_of_eq
    change (p : ℝ) ^ _ = ((p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))) ^ (p ^ k) * (p : ℝ) ^ _
    rw [← Real.rpow_natCast ((p : ℝ) ^ _), ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (p : ℝ), ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    field_simp [sub_ne_zero.mpr hp₁.ne']
    nlinarith [geom_sum_mul (p : ℝ) k]
  · intro hx
    exact ((exp_open_subgroups p ℚ_[p]).1 x hx).summable.tendsto_atTop_zero

end Padic
