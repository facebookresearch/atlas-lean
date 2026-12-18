/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EnsembleOptimalControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Γ-convergence of ensemble costs

Let `Θ` be a compact metrizable space, `P : Θ → Params n` a continuous family of admissible
parameters, and `𝒥_μ(D) = ∫_Θ ∫₀ᵀ ℓ(N_D^θ(t)) dt dμ(θ)` the averaged ensemble cost of the
multi-clone model of `Domains.Biology.CancerGenomics.EnsembleOptimalControl`. If `μₖ → μ`
weakly-∗ and `D⋆ₖ` minimises `𝒥_{μₖ}` over the admissible doses, then `𝒥_{μₖ}(D⋆ₖ)` tends to
the infimum of `𝒥_μ`, and every weak `L²(0, T)` limit of a subsequence of `(D⋆ₖ)` is an admissible
minimiser of `𝒥_μ` (`tendsto_ensembleCost_of_tendsto`).

The proof has four steps.

* Existence: for every admissible dose a Carathéodory solution exists, by Picard iteration for the
  field with its state clamped to a box, followed by a first-exit argument with the invariance of
  the state set (Lemma 2.1), so the trajectory solves the system and stays in the state set.
* Stability: a Gronwall estimate bounds the distance of two trajectories by the distance of their
  initial states, the distance of the vector fields on the state box, and the size of the
  primitive of the dose difference against the control field.
* Equicontinuity: the costs `θ ↦ ∫₀ᵀ ℓ(N_D^θ)` are bounded and equicontinuous uniformly in the
  dose, so by Arzelà–Ascoli `𝒥_{μₖ} → 𝒥_μ` uniformly over the admissible doses; this gives the
  convergence of the optimal values.
* Weak continuity: weak `L²` convergence of doses gives uniform convergence of the primitives
  above and hence of the trajectories, so `𝒥_μ` is sequentially weakly continuous on the
  admissible doses, which form a weakly sequentially closed set.

## References

* A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
  managing drug resistance in cancer therapies", arXiv:2503.08927v3 (2026), Section 2:
  Theorem 2.2, <https://doi.org/10.48550/arXiv.2503.08927>. Published as Bull. Math. Biol. 88
  (2026), 92, <https://doi.org/10.1007/s11538-026-01661-z>.
-/

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction
open Domains.Biology.CancerGenomics.EnsembleOptimalControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

/-! ### Carathéodory–Picard existence for a globally Lipschitz field -/

private theorem picard_ii {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E)
    (hmeas : ∀ y : ℝ → E, Continuous y → AEStronglyMeasurable (fun s => f s (y s)))
    (hlip : ∀ R : ℝ, ∃ L : NNReal, ∀ s, |s - t₀| ≤ R → LipschitzWith L (f s))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ s, |s - t₀| ≤ R → ‖f s x₀‖ ≤ M)
    (y : ℝ → E) (hy : Continuous y) (a b : ℝ) :
    IntervalIntegrable (fun s => f s (y s)) volume a b := by
  obtain ⟨L, hL⟩ := hlip (|a - t₀| + |b - t₀|)
  obtain ⟨M, hM⟩ := hbd (|a - t₀| + |b - t₀|)
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := a) (b := b)).exists_bound_of_continuousOn
    hy.continuousOn
  refine IntegrableOn.intervalIntegrable
    (Measure.integrableOn_of_bounded (M := M + L * (K + ‖x₀‖))
      isCompact_uIcc.measure_lt_top.ne (hmeas y hy) ?_)
  refine (ae_restrict_mem measurableSet_uIcc).mono fun s hs => ?_
  have hsR : |s - t₀| ≤ |a - t₀| + |b - t₀| := by
    have hsub : uIcc a b ⊆ Icc (t₀ - (|a - t₀| + |b - t₀|)) (t₀ + (|a - t₀| + |b - t₀|)) := by
      apply uIcc_subset_Icc
      · constructor <;> linarith [neg_abs_le (a - t₀), le_abs_self (a - t₀), abs_nonneg (b - t₀)]
      · constructor <;> linarith [neg_abs_le (b - t₀), le_abs_self (b - t₀), abs_nonneg (a - t₀)]
    have h := hsub hs
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have h1 : ‖f s (y s) - f s x₀‖ ≤ L * (K + ‖x₀‖) := by
    rw [← dist_eq_norm]
    calc dist (f s (y s)) (f s x₀) ≤ L * dist (y s) x₀ := (hL s hsR).dist_le_mul _ _
      _ ≤ L * (K + ‖x₀‖) := by
        gcongr
        exact (dist_le_norm_add_norm _ _).trans (by linarith [hK s hs])
  calc ‖f s (y s)‖ ≤ ‖f s x₀‖ + ‖f s (y s) - f s x₀‖ := norm_le_insert' _ _
    _ ≤ M + L * (K + ‖x₀‖) := add_le_add (hM s hsR) h1

private theorem picard_integral_majorant (t₀ t C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    ∫ s in Set.uIoc t₀ t, C * |s - t₀| ^ n / (Nat.factorial n : ℝ) =
      C * |t - t₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hnonneg : 0 ≤ ∫ s in Set.uIoc t₀ t,
      C * |s - t₀| ^ n / (Nat.factorial n : ℝ) := by
    apply MeasureTheory.integral_nonneg
    intro s
    positivity
  rw [← abs_of_nonneg hnonneg, ← intervalIntegral.abs_intervalIntegral_eq,
    intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul, abs_div, abs_mul, abs_of_nonneg hC,
    intervalIntegral.abs_intervalIntegral_eq, integral_pow_abs_sub_uIoc]
  rw [abs_of_nonneg (by positivity :
    0 ≤ |t - t₀| ^ (n + 1) / (n + 1 : ℝ)),
    Nat.abs_cast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

private theorem picard_majorant_summable (M K R : ℝ) :
    Summable (fun n => M * R * (K * R) ^ n / (Nat.factorial n : ℝ)) := by
  simpa only [mul_div_assoc] using
    (Real.summable_pow_div_factorial (K * R)).mul_left (M * R)

private theorem picard_estimate_le_majorant
    (M K R r : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K) (hR : 0 ≤ R) (hr : |r| ≤ R) (n : ℕ) :
    M * K ^ n * |r| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
      M * R * (K * R) ^ n / (Nat.factorial n : ℝ) := by
  calc
    M * K ^ n * |r| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤
        M * K ^ n * R ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
      gcongr
    _ ≤ M * K ^ n * R ^ (n + 1) / (Nat.factorial n : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    _ = M * R * (K * R) ^ n / (Nat.factorial n : ℝ) := by ring

private theorem picard_exists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E)
    (hmeas : ∀ y : ℝ → E, Continuous y → AEStronglyMeasurable (fun s => f s (y s)))
    (hlip : ∀ R : ℝ, ∃ L : NNReal, ∀ s, |s - t₀| ≤ R → LipschitzWith L (f s))
    (hbd : ∀ R : ℝ, ∃ M : ℝ, ∀ s, |s - t₀| ≤ R → ‖f s x₀‖ ≤ M) :
    ∃ x : ℝ → E, Continuous x ∧ ∀ t, x t = x₀ + ∫ s in t₀..t, f s (x s) := by
  have hii := picard_ii f t₀ x₀ hmeas hlip hbd
  let u : ℕ → ℝ → E := fun n =>
    Nat.rec (fun _ => x₀) (fun _ v t => x₀ + ∫ s in t₀..t, f s (v s)) n
  have hu0 : u 0 = fun _ => x₀ := rfl
  have hu : ∀ n t, u (n + 1) t = x₀ + ∫ s in t₀..t, f s (u n s) := fun _ _ => rfl
  have hcont : ∀ n, Continuous (u n) := by
    intro n
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
        rw [show u (n + 1) = fun t => x₀ + ∫ s in t₀..t, f s (u n s) from funext (hu n)]
        exact continuous_const.add (intervalIntegral.continuous_primitive (hii (u n) ih) t₀)
  have hstep : ∀ (R : ℝ) (L : NNReal) (M : ℝ), 0 ≤ R →
      (∀ s, |s - t₀| ≤ R → LipschitzWith L (f s)) → (∀ s, |s - t₀| ≤ R → ‖f s x₀‖ ≤ M) →
      ∀ n t, |t - t₀| ≤ R → ‖u (n + 1) t - u n t‖ ≤
        M * (L : ℝ) ^ n * |t - t₀| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
    intro R L M hR hL hM n
    induction n with
    | zero =>
        intro t ht
        rw [hu 0 t, hu0, add_sub_cancel_left]
        simpa using intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs =>
          hM s ((Set.abs_sub_left_of_mem_uIcc (Set.uIoc_subset_uIcc hs)).trans ht))
    | succ n hn =>
        intro t ht
        have hM0 : 0 ≤ M := (norm_nonneg (f t₀ x₀)).trans (hM t₀ (by simpa using hR))
        rw [hu (n + 1) t, hu n t, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub (hii _ (hcont (n + 1)) t₀ t) (hii _ (hcont n) t₀ t)]
        calc
          ‖∫ s in t₀..t, f s (u (n + 1) s) - f s (u n s)‖ ≤
              ∫ s in Set.uIoc t₀ t,
                (M * (L : ℝ) ^ (n + 1)) * |s - t₀| ^ (n + 1) /
                  (Nat.factorial (n + 1) : ℝ) := by
            rw [intervalIntegral.norm_intervalIntegral_eq]
            apply MeasureTheory.norm_integral_le_of_norm_le
            · exact Continuous.integrableOn_uIoc (by fun_prop)
            · apply ae_restrict_mem measurableSet_Ioc |>.mono
              intro s hs
              have hsR := (Set.abs_sub_left_of_mem_uIcc
                (Set.uIoc_subset_uIcc hs)).trans ht
              rw [← dist_eq_norm]
              calc
                dist (f s (u (n + 1) s)) (f s (u n s)) ≤
                    (L : ℝ) * dist (u (n + 1) s) (u n s) :=
                  (hL s hsR).dist_le_mul _ _
                _ ≤ (L : ℝ) *
                      (M * (L : ℝ) ^ n * |s - t₀| ^ (n + 1) /
                        (Nat.factorial (n + 1) : ℝ)) := by
                  gcongr
                  simpa only [dist_eq_norm] using hn s hsR
                _ = (M * (L : ℝ) ^ (n + 1)) * |s - t₀| ^ (n + 1) /
                      (Nat.factorial (n + 1) : ℝ) := by ring
          _ = M * (L : ℝ) ^ (n + 1) * |t - t₀| ^ (n + 2) /
                (Nat.factorial (n + 2) : ℝ) := by
            simpa only [mul_assoc] using picard_integral_majorant t₀ t
              (M * (L : ℝ) ^ (n + 1)) (by positivity) (n + 1)
  set x : ℝ → E := fun t => x₀ + ∑' n, (u (n + 1) t - u n t) with hxdef
  have hconv : ∀ R, 0 ≤ R → TendstoUniformlyOn u x atTop (Metric.closedBall t₀ R) := by
    intro R hR
    obtain ⟨L, hL⟩ := hlip R
    obtain ⟨M, hM⟩ := hbd R
    have hM0 : 0 ≤ M := (norm_nonneg (f t₀ x₀)).trans (hM t₀ (by simpa using hR))
    have hst := hstep R L M hR hL hM
    have hseries : TendstoUniformlyOn
        (fun N t => ∑ n ∈ Finset.range N, (u (n + 1) t - u n t))
        (fun t => ∑' n, (u (n + 1) t - u n t)) atTop (Metric.closedBall t₀ R) := by
      apply tendstoUniformlyOn_tsum_nat (picard_majorant_summable M L R)
      intro n t ht
      have htR : |t - t₀| ≤ R := by
        simpa only [Metric.mem_closedBall, Real.dist_eq] using ht
      exact (hst n t htR).trans
        (picard_estimate_le_majorant M L R (t - t₀) hM0 L.coe_nonneg hR htR n)
    have hadd : TendstoUniformlyOn
        (fun N t => x₀ + ∑ n ∈ Finset.range N, (u (n + 1) t - u n t))
        x atTop (Metric.closedBall t₀ R) := by
      simpa only [Function.comp_def, vadd_eq_add] using
        (uniformContinuous_const_vadd x₀).comp_tendstoUniformlyOn hseries
    apply hadd.congr
    filter_upwards [] with N t ht
    change x₀ + ∑ n ∈ Finset.range N, (u (n + 1) t - u n t) = u N t
    have htel : ∑ n ∈ Finset.range N, (u (n + 1) t - u n t) = u N t - u 0 t :=
      Finset.sum_range_sub (fun n => u n t) N
    rw [htel, congrFun hu0 t]
    abel
  have hxcont : Continuous x := by
    rw [continuous_iff_continuousAt]
    intro t
    have hcontOn := (hconv (|t - t₀| + 1) (by positivity)).continuousOn
      (Filter.Frequently.of_forall fun n => (hcont n).continuousOn)
    apply hcontOn.continuousAt
    apply Metric.closedBall_mem_nhds_of_mem
    rw [Metric.mem_ball, Real.dist_eq]
    linarith
  refine ⟨x, hxcont, fun t => ?_⟩
  have hsub : Set.uIcc t₀ t ⊆ Metric.closedBall t₀ |t - t₀| := by
    intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq]
    exact Set.abs_sub_left_of_mem_uIcc hs
  have hconvIcc := (hconv |t - t₀| (abs_nonneg _)).mono hsub
  have hint : Tendsto (fun n => ∫ s in t₀..t, f s (u n s)) atTop
      (𝓝 (∫ s in t₀..t, f s (x s))) := by
    obtain ⟨L, hL⟩ := hlip |t - t₀|
    rw [Metric.tendsto_atTop]
    intro ε hε
    set D : ℝ := ((L : ℝ) + 1) * (|t - t₀| + 1) with hD
    have hDpos : 0 < D := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 hconvIcc (ε / D) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, ← intervalIntegral.integral_sub (hii _ (hcont n) t₀ t)
      (hii _ hxcont t₀ t)]
    calc ‖∫ s in t₀..t, f s (u n s) - f s (x s)‖ ≤ ((L : ℝ) * (ε / D)) * |t - t₀| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro s hs
          have hs' : s ∈ Set.uIcc t₀ t := Set.uIoc_subset_uIcc hs
          have hsR : |s - t₀| ≤ |t - t₀| := Set.abs_sub_left_of_mem_uIcc hs'
          rw [← dist_eq_norm, dist_comm]
          calc dist (f s (x s)) (f s (u n s)) ≤ L * dist (x s) (u n s) :=
                (hL s hsR).dist_le_mul _ _
            _ ≤ L * (ε / D) := by
                gcongr
                exact (hN n hn s hs').le
      _ = ε * ((L : ℝ) * |t - t₀| / D) := by ring
      _ < ε * 1 := by
          apply mul_lt_mul_of_pos_left _ hε
          rw [div_lt_one hDpos, hD]
          nlinarith [abs_nonneg (t - t₀), L.coe_nonneg]
      _ = ε := mul_one ε
  have hleft : Tendsto (fun n => u (n + 1) t) atTop (𝓝 (x t)) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 (hconvIcc.tendsto_at (by simp))
  have hright : Tendsto (fun n => u (n + 1) t) atTop (𝓝 (x₀ + ∫ s in t₀..t, f s (x s))) :=
    (tendsto_const_nhds.add hint).congr fun n => (hu n t).symm
  exact tendsto_nhds_unique hleft hright

/-! ### The vector field -/

private theorem field_eq {n : ℕ} (Dmax : ℝ) (p : Params n) (x : Fin n → ℝ) (d : ℝ) (i : Fin n) :
    field Dmax p x d i = drift p x i + d * controlField Dmax p x i := rfl

private theorem contDiff_drift {n : ℕ} (p : Params n) : ContDiff ℝ 1 (drift p) := by
  refine contDiff_pi.2 fun i => ?_
  unfold drift total
  fun_prop

private theorem contDiff_controlField {n : ℕ} (Dmax : ℝ) (p : Params n) :
    ContDiff ℝ 1 (controlField Dmax p) := by
  refine contDiff_pi.2 fun i => ?_
  unfold controlField total
  fun_prop

private theorem exists_lipschitz {n : ℕ} (Dmax : ℝ) (p : Params n) (R : ℝ) :
    ∃ L : NNReal, LipschitzOnWith L (drift p) (Metric.closedBall 0 R) ∧
      LipschitzOnWith L (controlField Dmax p) (Metric.closedBall 0 R) := by
  obtain ⟨L₁, h₁⟩ := (contDiff_drift p).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  obtain ⟨L₂, h₂⟩ := (contDiff_controlField Dmax p).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall 0 R) (isCompact_closedBall 0 R)
  exact ⟨max L₁ L₂, h₁.weaken (le_max_left _ _), h₂.weaken (le_max_right _ _)⟩

private theorem continuous_drift_family {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) (hK : ∀ θ, (P θ).K ≠ 0) :
    Continuous fun z : Θ × (Fin n → ℝ) => drift (P z.1) z.2 := by
  obtain ⟨hr, hKc, -, hdT, hA, -, -, -⟩ := hP
  refine continuous_pi fun i => ?_
  have hri : Continuous fun z : Θ × (Fin n → ℝ) => (P z.1).r i :=
    ((continuous_apply i).comp hr).comp continuous_fst
  have hdTi : Continuous fun z : Θ × (Fin n → ℝ) => (P z.1).dT i :=
    ((continuous_apply i).comp hdT).comp continuous_fst
  have hAij : ∀ j, Continuous fun z : Θ × (Fin n → ℝ) => (P z.1).A i j := fun j =>
    (hA.matrix_elem i j).comp continuous_fst
  have hKz : Continuous fun z : Θ × (Fin n → ℝ) => (P z.1).K := hKc.comp continuous_fst
  have hx : ∀ j, Continuous fun z : Θ × (Fin n → ℝ) => z.2 j := fun j =>
    (continuous_apply j).comp continuous_snd
  simp only [drift, total]
  exact (((hri.mul (continuous_const.sub
    ((continuous_finsetSum _ fun j _ => hx j).div hKz fun z => hK z.1))).mul (hx i)).sub
    (hdTi.mul (hx i))).add (continuous_finsetSum _ fun j _ => (hAij j).mul (hx j))

private theorem continuous_controlField_family {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) (hK : ∀ θ, (P θ).K ≠ 0) (Dmax : ℝ) :
    Continuous fun z : Θ × (Fin n → ℝ) => controlField Dmax (P z.1) z.2 := by
  obtain ⟨hr, hKc, hdI, -, -, hAI, -, -⟩ := hP
  refine continuous_pi fun i => ?_
  have hri : Continuous fun z : Θ × (Fin n → ℝ) => (P z.1).r i :=
    ((continuous_apply i).comp hr).comp continuous_fst
  have hdIi : Continuous fun z : Θ × (Fin n → ℝ) => (P z.1).dI i :=
    ((continuous_apply i).comp hdI).comp continuous_fst
  have hAij : ∀ j, Continuous fun z : Θ × (Fin n → ℝ) => (P z.1).AI i j := fun j =>
    (hAI.matrix_elem i j).comp continuous_fst
  have hKz : Continuous fun z : Θ × (Fin n → ℝ) => (P z.1).K := hKc.comp continuous_fst
  have hx : ∀ j, Continuous fun z : Θ × (Fin n → ℝ) => z.2 j := fun j =>
    (continuous_apply j).comp continuous_snd
  simp only [controlField, total]
  exact ((((hri.mul (continuous_const.sub
    ((continuous_finsetSum _ fun j _ => hx j).div hKz fun z => hK z.1))).mul
    ((continuous_const.mul hdIi).div_const Dmax)).mul (hx i)).neg).add
    (continuous_finsetSum _ fun j _ => ((hAij j).div_const Dmax).mul (hx j))

private theorem continuous_initialState_family {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) :
    Continuous fun θ => initialState (P θ) := by
  obtain ⟨-, -, -, -, -, -, hf, hN⟩ := hP
  exact continuous_pi fun i => ((continuous_apply i).comp hf).mul hN

/-! ### Existence of trajectories -/

private theorem norm_le_of_mem_stateSet {n : ℕ} {p : Params n} (hK : 0 ≤ p.K)
    {x : Fin n → ℝ} (hx : x ∈ stateSet p) : ‖x‖ ≤ p.K := by
  refine (pi_norm_le_iff_of_nonneg hK).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
  exact (Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)).trans hx.2

private def clampR {n : ℕ} (R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ := fun i =>
  max (-R) (min (x i) R)

private theorem continuous_clampR {n : ℕ} (R : ℝ) : Continuous (clampR (n := n) R) :=
  continuous_pi fun i => continuous_const.max ((continuous_apply i).min continuous_const)

private theorem dist_clampR_le {n : ℕ} (R : ℝ) (x y : Fin n → ℝ) :
    dist (clampR R x) (clampR R y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).2 fun i => le_trans ?_ (dist_le_pi_dist x y i)
  simp only [clampR, Real.dist_eq]
  calc |max (-R) (min (x i) R) - max (-R) (min (y i) R)| ≤ |min (x i) R - min (y i) R| := by
        rw [max_comm (-R), max_comm (-R)]
        exact abs_max_sub_max_le_abs _ _ _
    _ ≤ max |x i - y i| |R - R| := abs_min_sub_min_le_max _ _ _ _
    _ = |x i - y i| := by simp

private theorem norm_clampR_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : Fin n → ℝ) :
    ‖clampR R x‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR).2 fun i => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

private theorem clampR_eq {n : ℕ} {R : ℝ} {x : Fin n → ℝ} (hx : ‖x‖ ≤ R) : clampR R x = x := by
  funext i
  have h := (norm_le_pi_norm x i).trans hx
  rw [Real.norm_eq_abs, abs_le] at h
  simp only [clampR]
  rw [min_eq_left h.2, max_eq_right h.1]

private theorem exists_isSolution {n : ℕ} {Dmax T : ℝ} {p : Params n} (hDmax : 0 ≤ Dmax)
    (hT : 0 ≤ T) (hK : 0 < p.K) (hdT : ∀ i, 0 ≤ p.dT i) (hA : IsSwitchingMatrix p.A)
    (hAI : IsSwitchingMatrix p.AI) (h₀ : initialState p ∈ stateSet p) {D : ℝ → ℝ}
    (hDm : AEStronglyMeasurable D (volume.restrict (Icc 0 T)))
    (hD : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), D t ∈ Icc 0 Dmax) :
    ∃ X, IsSolution Dmax p T D (initialState p) X := by
  set R : ℝ := p.K + 1 with hR
  have hR0 : 0 ≤ R := by linarith
  set D' : ℝ → ℝ := fun t => max (min (hDm.mk D t) Dmax) 0 with hD'
  have hD'm : Measurable D' :=
    (hDm.stronglyMeasurable_mk.measurable.min measurable_const).max measurable_const
  have hD'b : ∀ t, |D' t| ≤ Dmax := fun t => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (min_le_right _ _) hDmax
  have hD'eq : ∀ᵐ t, t ∈ Icc 0 T → D' t = D t := by
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hDm.ae_eq_mk, hD] with t h1 h2
    simp only [hD', ← h1]
    rw [min_eq_left h2.2, max_eq_left h2.1]
  obtain ⟨L, hL1, hL2⟩ := exists_lipschitz Dmax p R
  set f : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun s x => field Dmax p (clampR R x) (D' s)
    with hf
  have hflip : ∀ s, LipschitzWith (L + Real.toNNReal Dmax * L) (f s) := by
    intro s
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hxm : clampR R x ∈ Metric.closedBall (0 : Fin n → ℝ) R :=
      mem_closedBall_zero_iff.2 (norm_clampR_le hR0 x)
    have hym : clampR R y ∈ Metric.closedBall (0 : Fin n → ℝ) R :=
      mem_closedBall_zero_iff.2 (norm_clampR_le hR0 y)
    have h3 := dist_clampR_le R x y
    have h1 := (hL1.dist_le_mul _ hxm _ hym).trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg)
    have h2 := (hL2.dist_le_mul _ hxm _ hym).trans (mul_le_mul_of_nonneg_left h3 L.coe_nonneg)
    simp only [hf, field]
    calc dist (drift p (clampR R x) + D' s • controlField Dmax p (clampR R x))
          (drift p (clampR R y) + D' s • controlField Dmax p (clampR R y))
        ≤ dist (drift p (clampR R x)) (drift p (clampR R y)) +
          dist (D' s • controlField Dmax p (clampR R x))
            (D' s • controlField Dmax p (clampR R y)) := dist_add_add_le _ _ _ _
      _ = dist (drift p (clampR R x)) (drift p (clampR R y)) +
          |D' s| * dist (controlField Dmax p (clampR R x))
            (controlField Dmax p (clampR R y)) := by
          rw [dist_smul₀, Real.norm_eq_abs]
      _ ≤ L * dist x y + Dmax * (L * dist x y) :=
          add_le_add h1 (mul_le_mul (hD'b s) h2 dist_nonneg hDmax)
      _ = ((L + Real.toNNReal Dmax * L : NNReal) : ℝ) * dist x y := by
          push_cast [Real.coe_toNNReal _ hDmax]
          ring
  have hmeas : ∀ y : ℝ → (Fin n → ℝ), Continuous y →
      AEStronglyMeasurable (fun s => f s (y s)) volume := by
    intro y hy
    have hc := (continuous_clampR (n := n) R).comp hy
    exact ((contDiff_drift p).continuous.comp hc).aestronglyMeasurable.add
      (hD'm.aestronglyMeasurable.smul
        ((contDiff_controlField Dmax p).continuous.comp hc).aestronglyMeasurable)
  have hbd : ∀ R' : ℝ, ∃ M : ℝ, ∀ s, |s - 0| ≤ R' → ‖f s (initialState p)‖ ≤ M := by
    intro _
    refine ⟨‖drift p (clampR R (initialState p))‖ +
      Dmax * ‖controlField Dmax p (clampR R (initialState p))‖, fun s _ => ?_⟩
    simp only [hf, field]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hD'b s) (norm_nonneg _)
  have hlip : ∀ R' : ℝ, ∃ L' : NNReal, ∀ s, |s - 0| ≤ R' → LipschitzWith L' (f s) :=
    fun _ => ⟨_, fun s _ => hflip s⟩
  obtain ⟨X, hXc, hX⟩ := picard_exists f 0 (initialState p) hmeas hlip hbd
  have hii := picard_ii f 0 (initialState p) hmeas hlip hbd X hXc
  have hsol : ∀ τ ∈ Icc 0 T, (∀ s ∈ Icc 0 τ, ‖X s‖ ≤ R) →
      IsSolution Dmax p τ D (initialState p) X := by
    intro τ hτ hXR i
    have heq : ∀ᵐ s, s ∈ Icc 0 τ → f s (X s) i = field Dmax p (X s) (D s) i := by
      filter_upwards [hD'eq] with s hs hsτ
      simp only [hf, clampR_eq (hXR s hsτ), hs ⟨hsτ.1, hsτ.2.trans hτ.2⟩]
    have hcomp : ∀ t, X t i = initialState p i + ∫ s in (0 : ℝ)..t, f s (X s) i := by
      intro t
      rw [congrFun (hX t) i, Pi.add_apply]
      congr 1
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
        i).intervalIntegral_comp_comm (hii 0 t)
      exact h.symm
    refine ⟨?_, fun t ht => ?_⟩
    · have hint : IntegrableOn (fun s => f s (X s) i) (Icc 0 τ) := by
        have h := hii 0 τ
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτ.1] at h
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).integrable_comp h
      exact hint.congr_fun_ae ((ae_restrict_iff' measurableSet_Icc).2 heq)
    · have hcongr : ∫ s in (0 : ℝ)..t, f s (X s) i =
          ∫ s in (0 : ℝ)..t, field Dmax p (X s) (D s) i := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [heq] with s hs hs'
        rw [uIoc_of_le ht.1] at hs'
        exact hs ⟨hs'.1.le, hs'.2.trans ht.2⟩
      rw [hcomp t, hcongr]
  have hX0 : X 0 = initialState p := by simpa using hX 0
  have hKn : ∀ x ∈ stateSet p, ‖x‖ ≤ p.K := fun x hx => norm_le_of_mem_stateSet hK.le hx
  have hbound : ∀ s ∈ Icc 0 T, ‖X s‖ < p.K + 1 / 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₀, hs₀, hs₀'⟩ := hcon
    set B := Icc 0 T ∩ {t | p.K + 1 / 2 ≤ ‖X t‖} with hB
    have hBc : IsClosed B :=
      isClosed_Icc.inter (isClosed_le continuous_const (continuous_norm.comp hXc))
    have hBne : B.Nonempty := ⟨s₀, hs₀, hs₀'⟩
    have hBb : BddBelow B := ⟨0, fun t ht => ht.1.1⟩
    have hτB : sInf B ∈ B := hBc.csInf_mem hBne hBb
    have hlt : ∀ s ∈ Ico 0 (sInf B), ‖X s‖ < p.K + 1 / 2 := by
      intro s hs
      by_contra hns
      push Not at hns
      have : sInf B ≤ s := csInf_le hBb ⟨⟨hs.1, hs.2.le.trans hτB.1.2⟩, hns⟩
      linarith [hs.2]
    have hτpos : 0 < sInf B := by
      rcases hτB.1.1.eq_or_lt with h | h
      · exfalso
        have h2 := hτB.2
        rw [← h] at h2
        change p.K + 1 / 2 ≤ ‖X 0‖ at h2
        rw [hX0] at h2
        linarith [hKn _ h₀]
      · exact h
    have hτle : ‖X (sInf B)‖ ≤ p.K + 1 / 2 := by
      have htend : Tendsto (fun s => ‖X s‖) (𝓝[<] (sInf B)) (𝓝 ‖X (sInf B)‖) :=
        ((continuous_norm.comp hXc).tendsto (sInf B)).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hτpos] with s hs
      exact (hlt s ⟨hs.1.le, hs.2⟩).le
    have hs := hsol (sInf B) hτB.1 fun s hs => by
      rcases hs.2.lt_or_eq with h | h
      · linarith [hlt s ⟨hs.1, h⟩]
      · rw [h]
        linarith
    have hmem := hs.mapsTo_stateSet hK hdT hA hAI
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl hτB.1.2) hD) h₀ (sInf B)
      ⟨hτB.1.1, le_rfl⟩
    have h2 : p.K + 1 / 2 ≤ ‖X (sInf B)‖ := hτB.2
    linarith [hKn _ hmem]
  exact ⟨X, hsol T ⟨hT, le_rfl⟩ fun s hs => (hbound s hs).le.trans (by linarith)⟩

private theorem traj_spec {n : ℕ} {Dmax T Kmin Kmax : ℝ} {p : Params n} (hDmax : 0 ≤ Dmax)
    (hT : 0 ≤ T) (hKmin : 0 < Kmin) (hp : p.IsAdmissible Kmin Kmax) {D : ℝ → ℝ}
    (hD : D ∈ admissibleDoses T Dmax) :
    IsSolution Dmax p T D (initialState p) (trajectory Dmax p T D) ∧
      ∀ t ∈ Icc 0 T, trajectory Dmax p T D t ∈ Metric.closedBall 0 Kmax := by
  have h₀ := initialState_mem_stateSet hp
  obtain ⟨-, -, hdT, hA, hAI, -, -, hKI, -⟩ := hp
  have hK : 0 < p.K := hKmin.trans_le hKI.1
  obtain ⟨hs, hmem⟩ := trajectory_mem_stateSet hK hdT hA hAI hD.2 h₀
    (exists_isSolution hDmax hT hK hdT hA hAI h₀ hD.1.aestronglyMeasurable hD.2)
  exact ⟨hs, fun t ht => mem_closedBall_zero_iff.2
    ((norm_le_of_mem_stateSet hK.le (hmem t ht)).trans hKI.2)⟩

/-! ### Stability of trajectories -/

private theorem isSolution_continuousOn {n : ℕ} {Dmax T : ℝ} {p : Params n} {D : ℝ → ℝ}
    {x₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ} (hX : IsSolution Dmax p T D x₀ X) (hT : 0 ≤ T) :
    ContinuousOn X (Icc 0 T) := by
  refine continuousOn_pi.mpr fun i => ?_
  have hc := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
    (f := fun s => field Dmax p (X s) (D s) i) (by rw [uIcc_of_le hT]; exact (hX i).1)
  rw [uIcc_of_le hT] at hc
  exact (continuousOn_const.add hc).congr fun t ht => (hX i).2 t ht

private theorem stability {n : ℕ} {Dmax T L ω ρ R : ℝ} (hDmax : 0 ≤ Dmax) (hT : 0 ≤ T)
    (hL : 0 ≤ L) (hω : 0 ≤ ω) (hρ0 : 0 ≤ ρ) {p q : Params n} {D E : ℝ → ℝ}
    {x₀ y₀ : Fin n → ℝ} {X Y : ℝ → Fin n → ℝ}
    (hX : IsSolution Dmax p T D x₀ X) (hY : IsSolution Dmax q T E y₀ Y)
    (hXR : ∀ t ∈ Icc 0 T, X t ∈ Metric.closedBall 0 R)
    (hYR : ∀ t ∈ Icc 0 T, Y t ∈ Metric.closedBall 0 R)
    (hD : ∀ᵐ t ∂(volume.restrict (Icc 0 T)), D t ∈ Icc 0 Dmax)
    (hDi : IntegrableOn D (Icc 0 T)) (hEi : IntegrableOn E (Icc 0 T))
    (hL0 : ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R,
      ‖drift p x - drift p y‖ ≤ L * ‖x - y‖)
    (hL1 : ∀ x ∈ Metric.closedBall 0 R, ∀ y ∈ Metric.closedBall 0 R,
      ‖controlField Dmax p x - controlField Dmax p y‖ ≤ L * ‖x - y‖)
    (hω0 : ∀ x ∈ Metric.closedBall 0 R, ‖drift p x - drift q x‖ ≤ ω)
    (hω1 : ∀ x ∈ Metric.closedBall 0 R, ‖controlField Dmax p x - controlField Dmax q x‖ ≤ ω)
    (hρ : ∀ t ∈ Icc 0 T, ∀ i,
      |∫ s in (0 : ℝ)..t, (D s - E s) * controlField Dmax q (Y s) i| ≤ ρ) :
    ∀ t ∈ Icc 0 T, ‖X t - Y t‖ ≤
      (‖x₀ - y₀‖ + (1 + Dmax) * T * ω + ρ) * Real.exp ((1 + Dmax) * L * T) := by
  have hXc := isSolution_continuousOn hX hT
  have hYc := isSolution_continuousOn hY hT
  set u : ℝ → ℝ := fun t => ‖X t - Y t‖ with hu
  have huc : ContinuousOn u (Icc 0 T) := (hXc.sub hYc).norm
  have hui : IntegrableOn u (Icc 0 T) := huc.integrableOn_compact isCompact_Icc
  set a := ‖x₀ - y₀‖ + (1 + Dmax) * T * ω + ρ with ha
  have ha0 : 0 ≤ a := by positivity
  have hD' : ∀ᵐ s, s ∈ Icc 0 T → D s ∈ Icc 0 Dmax := (ae_restrict_iff' measurableSet_Icc).1 hD
  have hmain : ∀ t ∈ Icc 0 T, u t ≤ a + (1 + Dmax) * L * ∫ s in (0 : ℝ)..t, u s := by
    intro t ht
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have hint_u : IntervalIntegrable u volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 (hui.mono_set hsub)
    have hiu0 : 0 ≤ ∫ s in (0 : ℝ)..t, u s :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => norm_nonneg _
    refine (pi_norm_le_iff_of_nonneg (add_nonneg ha0 (by positivity))).2 fun i => ?_
    change ‖X t i - Y t i‖ ≤ _
    have hFi : IntervalIntegrable (fun s => field Dmax p (X s) (D s) i) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 ((hX i).1.mono_set hsub)
    have hGi : IntervalIntegrable (fun s => field Dmax q (Y s) (E s) i) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2 ((hY i).1.mono_set hsub)
    have hdiff : X t i - Y t i = (x₀ i - y₀ i) + ∫ s in (0 : ℝ)..t,
        (field Dmax p (X s) (D s) i - field Dmax q (Y s) (E s) i) := by
      rw [(hX i).2 t ht, (hY i).2 t ht, intervalIntegral.integral_sub hFi hGi]
      ring
    have hcf : ContinuousOn (fun s => controlField Dmax q (Y s) i) (Icc 0 T) :=
      ((continuous_apply i).comp (contDiff_controlField Dmax q).continuous).comp_continuousOn hYc
    have hH : IntervalIntegrable (fun s => (D s - E s) * controlField Dmax q (Y s) i)
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
        (((hDi.sub hEi).mono_set hsub).mul_continuousOn (hcf.mono hsub) isCompact_Icc)
    have hsplit : ∫ s in (0 : ℝ)..t,
        (field Dmax p (X s) (D s) i - field Dmax q (Y s) (E s) i) =
        (∫ s in (0 : ℝ)..t, (field Dmax p (X s) (D s) i - field Dmax q (Y s) (E s) i -
          (D s - E s) * controlField Dmax q (Y s) i)) +
        ∫ s in (0 : ℝ)..t, (D s - E s) * controlField Dmax q (Y s) i := by
      rw [← intervalIntegral.integral_add ((hFi.sub hGi).sub hH) hH]
      congr 1
      ext s
      ring
    have hbound : ‖∫ s in (0 : ℝ)..t, (field Dmax p (X s) (D s) i -
        field Dmax q (Y s) (E s) i - (D s - E s) * controlField Dmax q (Y s) i)‖ ≤
        ∫ s in (0 : ℝ)..t, (1 + Dmax) * (L * u s + ω) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_
        (((hint_u.const_mul L).add intervalIntegrable_const).const_mul (1 + Dmax))
      filter_upwards [hD'] with s hs hs'
      have hsT : s ∈ Icc 0 T := ⟨hs'.1.le, hs'.2.trans ht.2⟩
      have hd := hs hsT
      have key : field Dmax p (X s) (D s) i - field Dmax q (Y s) (E s) i -
          (D s - E s) * controlField Dmax q (Y s) i =
          (drift p (X s) - drift p (Y s)) i + (drift p (Y s) - drift q (Y s)) i +
            D s * ((controlField Dmax p (X s) - controlField Dmax p (Y s)) i +
              (controlField Dmax p (Y s) - controlField Dmax q (Y s)) i) := by
        simp only [field_eq, Pi.sub_apply]
        ring
      rw [key]
      have e1 := (norm_le_pi_norm (drift p (X s) - drift p (Y s)) i).trans
        (hL0 _ (hXR s hsT) _ (hYR s hsT))
      have e2 := (norm_le_pi_norm (drift p (Y s) - drift q (Y s)) i).trans (hω0 _ (hYR s hsT))
      have e3 := (norm_le_pi_norm (controlField Dmax p (X s) - controlField Dmax p (Y s)) i).trans
        (hL1 _ (hXR s hsT) _ (hYR s hsT))
      have e4 := (norm_le_pi_norm (controlField Dmax p (Y s) - controlField Dmax q (Y s)) i).trans
        (hω1 _ (hYR s hsT))
      have hdn : ‖D s‖ ≤ Dmax := by
        rw [Real.norm_eq_abs, abs_of_nonneg hd.1]
        exact hd.2
      calc ‖(drift p (X s) - drift p (Y s)) i + (drift p (Y s) - drift q (Y s)) i +
            D s * ((controlField Dmax p (X s) - controlField Dmax p (Y s)) i +
              (controlField Dmax p (Y s) - controlField Dmax q (Y s)) i)‖ ≤
            ‖(drift p (X s) - drift p (Y s)) i‖ + ‖(drift p (Y s) - drift q (Y s)) i‖ +
              ‖D s‖ * (‖(controlField Dmax p (X s) - controlField Dmax p (Y s)) i‖ +
                ‖(controlField Dmax p (Y s) - controlField Dmax q (Y s)) i‖) := by
            refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
        _ ≤ L * u s + ω + Dmax * (L * u s + ω) := by
            gcongr
        _ = (1 + Dmax) * (L * u s + ω) := by ring
    have hcomp : ∫ s in (0 : ℝ)..t, (1 + Dmax) * (L * u s + ω) =
        (1 + Dmax) * L * (∫ s in (0 : ℝ)..t, u s) + (1 + Dmax) * ω * t := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (hint_u.const_mul L) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        sub_zero]
      ring
    have hHb : ‖∫ s in (0 : ℝ)..t, (D s - E s) * controlField Dmax q (Y s) i‖ ≤ ρ := by
      rw [Real.norm_eq_abs]
      exact hρ t ht i
    have hx0 : ‖x₀ i - y₀ i‖ ≤ ‖x₀ - y₀‖ := norm_le_pi_norm (x₀ - y₀) i
    have htT : 0 ≤ (1 + Dmax) * ω * (T - t) :=
      mul_nonneg (mul_nonneg (by linarith) hω) (by linarith [ht.2])
    rw [hdiff, hsplit]
    calc ‖(x₀ i - y₀ i) + ((∫ s in (0 : ℝ)..t, (field Dmax p (X s) (D s) i -
          field Dmax q (Y s) (E s) i - (D s - E s) * controlField Dmax q (Y s) i)) +
          ∫ s in (0 : ℝ)..t, (D s - E s) * controlField Dmax q (Y s) i)‖ ≤
          ‖x₀ i - y₀ i‖ + (‖∫ s in (0 : ℝ)..t, (field Dmax p (X s) (D s) i -
            field Dmax q (Y s) (E s) i - (D s - E s) * controlField Dmax q (Y s) i)‖ +
            ‖∫ s in (0 : ℝ)..t, (D s - E s) * controlField Dmax q (Y s) i‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ a + (1 + Dmax) * L * ∫ s in (0 : ℝ)..t, u s := by
          rw [hcomp] at hbound
          linarith
  have hgr := MathlibExt.Analysis.ODE.le_mul_exp_of_le_add_integral (by positivity) hui
    (fun _ _ => norm_nonneg _) hmain
  intro t ht
  refine (hgr t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) ha0)
  exact mul_le_mul_of_nonneg_left ht.2 (by positivity)

/-! ### Costs of nearby trajectories -/

private theorem cost_close {n : ℕ} {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {R T ε : ℝ} (hT : 0 ≤ T)
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ X Y : ℝ → Fin n → ℝ, ContinuousOn X (Icc 0 T) → ContinuousOn Y (Icc 0 T) →
      (∀ t ∈ Icc 0 T, X t ∈ Metric.closedBall 0 R) →
      (∀ t ∈ Icc 0 T, Y t ∈ Metric.closedBall 0 R) →
      (∀ t ∈ Icc 0 T, ‖X t - Y t‖ < δ) →
      |(∫ t in (0 : ℝ)..T, ℓ (total (X t))) - ∫ t in (0 : ℝ)..T, ℓ (total (Y t))| ≤ ε * T := by
  have hc : Continuous fun x : Fin n → ℝ => ℓ (total x) :=
    hℓ.comp (continuous_finsetSum _ fun i _ => continuous_apply i)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : Fin n → ℝ) R).uniformContinuousOn_of_continuous
      hc.continuousOn) ε hε
  refine ⟨δ, hδ, fun X Y hX hY hXR hYR hXY => ?_⟩
  have hgc : ∀ Z : ℝ → Fin n → ℝ, ContinuousOn Z (Icc 0 T) →
      IntervalIntegrable (fun t => ℓ (total (Z t))) volume 0 T := fun Z hZ =>
    (hc.comp_continuousOn hZ).intervalIntegrable_of_Icc hT
  rw [← intervalIntegral.integral_sub (hgc X hX) (hgc Y hY), ← Real.norm_eq_abs]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := ε)
    (f := fun t => ℓ (total (X t)) - ℓ (total (Y t))) fun t ht => by
      rw [uIoc_of_le hT] at ht
      have htI : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
      have hlt := h _ (hXR t htI) _ (hYR t htI) (by rw [dist_eq_norm]; exact hXY t htI)
      rw [Real.dist_eq] at hlt
      rw [Real.norm_eq_abs]
      exact hlt.le
  rwa [sub_zero, abs_of_nonneg hT] at hle

/-! ### Uniform limits from pointwise limits on compact sets -/

private theorem eventually_forall_abs_le {ι α : Type*} [PseudoMetricSpace α] {s : Set α}
    (hs : IsCompact s) {l : Filter ι} {r : ι → α → ℝ} {M : ℝ}
    (hlip : ∀ k, ∀ x ∈ s, ∀ y ∈ s, |r k x - r k y| ≤ M * dist x y)
    (hpt : ∀ x ∈ s, Tendsto (fun k => r k x) l (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in l, ∀ x ∈ s, |r k x| ≤ ρ := by
  have hM1 : 0 < |M| + 1 := by positivity
  obtain ⟨t, hts, htf, hcov⟩ := finite_cover_balls_of_compact hs
    (e := ρ / (2 * (|M| + 1))) (by positivity)
  have hev : ∀ᶠ k in l, ∀ y ∈ t, |r k y| < ρ / 2 := by
    refine htf.eventually_all.2 fun y hy => ?_
    filter_upwards [(hpt y (hts hy)).eventually (Metric.ball_mem_nhds 0 (half_pos hρ))]
      with k hk
    simpa [Real.dist_eq] using hk
  filter_upwards [hev] with k hk x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
  have hd : dist x y < ρ / (2 * (|M| + 1)) := hxy
  have h3 : M * dist x y ≤ ρ / 2 := by
    calc M * dist x y ≤ |M| * dist x y := mul_le_mul_of_nonneg_right (le_abs_self M) dist_nonneg
      _ ≤ (|M| + 1) * (ρ / (2 * (|M| + 1))) := mul_le_mul (by linarith) hd.le dist_nonneg hM1.le
      _ = ρ / 2 := by field_simp
  have h1 := hlip k x hx y (hts hy)
  have h2 := hk y hy
  have h4 := abs_sub_abs_le_abs_sub (r k x) (r k y)
  linarith

/-! ### Weak convergence of doses -/

private theorem integrableOn_of_mem {T Dmax : ℝ} {D : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax) :
    IntegrableOn D (Icc 0 T) :=
  hD.1.integrable one_le_two

private theorem forcing_small {T Dmax : ℝ} (hDmax : 0 ≤ Dmax) {Ds : ℕ → ℝ → ℝ} {D g : ℝ → ℝ}
    (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax) (hD : D ∈ admissibleDoses T Dmax)
    (hw : WeakL2Tendsto T Ds D) (hg : ContinuousOn g (Icc 0 T)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ k in atTop, ∀ t ∈ Icc 0 T, |∫ s in (0 : ℝ)..t, (Ds k s - D s) * g s| ≤ ρ := by
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  have hii : ∀ {E : ℝ → ℝ}, E ∈ admissibleDoses T Dmax → ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T,
      IntervalIntegrable (fun s => E s * g s) volume a b := by
    intro E hE a ha b hb
    have hsub := uIcc_subset_Icc ha hb
    exact ((integrableOn_of_mem hE).mul_continuousOn hg isCompact_Icc).mono_set
      hsub |>.intervalIntegrable
  refine eventually_forall_abs_le (M := Dmax * G) isCompact_Icc ?_ ?_ hρ
  · intro k x hx y hy
    have hxy : IntervalIntegrable (fun s => (Ds k s - D s) * g s) volume 0 x := by
      simp_rw [sub_mul]
      exact (hii (hDs k) 0 ⟨le_rfl, hx.1.trans hx.2⟩ x hx).sub
        (hii hD 0 ⟨le_rfl, hx.1.trans hx.2⟩ x hx)
    have hyy : IntervalIntegrable (fun s => (Ds k s - D s) * g s) volume 0 y := by
      simp_rw [sub_mul]
      exact (hii (hDs k) 0 ⟨le_rfl, hx.1.trans hx.2⟩ y hy).sub
        (hii hD 0 ⟨le_rfl, hx.1.trans hx.2⟩ y hy)
    rw [intervalIntegral.integral_interval_sub_left hxy hyy, ← Real.norm_eq_abs, Real.dist_eq]
    refine intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_
    have h1 := (ae_restrict_iff' measurableSet_Icc).1 (hDs k).2
    have h2 := (ae_restrict_iff' measurableSet_Icc).1 hD.2
    filter_upwards [h1, h2] with s hs1 hs2 hs
    have hsI : s ∈ Icc 0 T := uIcc_subset_Icc hy hx (uIoc_subset_uIcc hs)
    have a1 := hs1 hsI
    have a2 := hs2 hsI
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (abs_sub_le_iff.2 ⟨by linarith [a1.2, a2.1], by linarith [a1.1, a2.2]⟩)
      (hG s hsI) (norm_nonneg _) hDmax
  · intro t ht
    set φ : ℝ → ℝ := (Ioc 0 t).indicator g with hφ
    have hφm : MemLp φ 2 (volume.restrict (Icc 0 T)) := by
      refine MemLp.of_bound ((hg.aestronglyMeasurable measurableSet_Icc).indicator
        measurableSet_Ioc) G ?_
      refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs => ?_)
      by_cases h : s ∈ Ioc 0 t
      · rw [hφ, indicator_of_mem h]
        exact hG s hs
      · rw [hφ, indicator_of_notMem h, norm_zero]
        exact (norm_nonneg _).trans (hG s hs)
    have key : ∀ {E : ℝ → ℝ}, E ∈ admissibleDoses T Dmax →
        ∫ s in (0 : ℝ)..t, E s * g s = ∫ s in Icc 0 T, E s * φ s := by
      intro E _
      rw [intervalIntegral.integral_of_le ht.1]
      have hfun : (fun s => E s * φ s) = (Ioc 0 t).indicator (fun s => E s * g s) := by
        ext s
        by_cases h : s ∈ Ioc 0 t <;> simp [hφ, h]
      rw [hfun, setIntegral_indicator measurableSet_Ioc,
        inter_eq_right.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))]
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    have heq : ∀ k, ∫ s in (0 : ℝ)..t, (Ds k s - D s) * g s =
        (∫ s in Icc 0 T, Ds k s * φ s) - ∫ s in Icc 0 T, D s * φ s := by
      intro k
      simp_rw [sub_mul]
      rw [intervalIntegral.integral_sub (hii (hDs k) 0 h0 t ht) (hii hD 0 h0 t ht),
        key (hDs k), key hD]
    simp_rw [heq]
    exact tendsto_sub_nhds_zero_iff.2 (hw.2 φ hφm)

private theorem clip_aux {Dmax d x : ℝ} (hDmax : 0 ≤ Dmax) (hd : d ∈ Icc 0 Dmax) :
    d * (x - max (min x Dmax) 0) ≤ max (min x Dmax) 0 * (x - max (min x Dmax) 0) := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right ((min_le_left _ _).trans h)]
    nlinarith [hd.1]
  · rcases le_total x Dmax with h' | h'
    · rw [min_eq_left h', max_eq_left h]
      simp
    · rw [min_eq_right h', max_eq_left hDmax]
      nlinarith [hd.2]

private theorem mem_admissibleDoses_of_weak {T Dmax : ℝ} (hDmax : 0 ≤ Dmax)
    {Ds : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax)
    (hw : WeakL2Tendsto T Ds D) : D ∈ admissibleDoses T Dmax := by
  set c : ℝ → ℝ := fun t => max (min (D t) Dmax) 0 with hc
  set g : ℝ → ℝ := fun t => D t - c t with hg
  have hcb : ∀ t, c t ∈ Icc 0 Dmax := fun t => ⟨le_max_right _ _, max_le (min_le_right _ _) hDmax⟩
  have hcm : MemLp c 2 (volume.restrict (Icc 0 T)) := by
    refine MemLp.of_bound (((continuous_id.min continuous_const).max
      continuous_const).comp_aestronglyMeasurable hw.1.aestronglyMeasurable) Dmax
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hcb t).1]
    exact (hcb t).2
  have hgm : MemLp g 2 (volume.restrict (Icc 0 T)) := hw.1.sub hcm
  have hle : ∀ k, ∫ t in Icc 0 T, Ds k t * g t ≤ ∫ t in Icc 0 T, c t * g t := by
    intro k
    refine integral_mono_ae ((hDs k).1.integrable_mul hgm) (hcm.integrable_mul hgm) ?_
    filter_upwards [(hDs k).2] with t ht
    exact clip_aux hDmax ht
  have hlim : ∫ t in Icc 0 T, D t * g t ≤ ∫ t in Icc 0 T, c t * g t :=
    le_of_tendsto' (hw.2 g hgm) hle
  have hgg : ∫ t in Icc 0 T, g t * g t = 0 := by
    have hsub : ∫ t in Icc 0 T, g t * g t =
        (∫ t in Icc 0 T, D t * g t) - ∫ t in Icc 0 T, c t * g t := by
      have h := integral_sub (hw.1.integrable_mul hgm) (hcm.integrable_mul hgm)
      simp only [Pi.mul_apply] at h
      rw [← h]
      congr 1
      ext t
      simp only [hg]
      ring
    have hnn : 0 ≤ ∫ t in Icc 0 T, g t * g t := integral_nonneg fun t => mul_self_nonneg _
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg (fun t => mul_self_nonneg (g t))
    (hgm.integrable_mul hgm)).1 hgg
  refine ⟨hw.1, ?_⟩
  filter_upwards [hae] with t ht
  have h0 : g t = 0 := mul_self_eq_zero.1 ht
  have hDc : D t = c t := by simp only [hg] at h0; linarith
  rw [hDc]
  exact hcb t

/-! ### The cost of one parameter -/

/-- The cost `∫₀ᵀ ℓ(N_D^θ(t)) dt` of the dose `D` at the parameter `θ`. -/
private noncomputable def cost {n : ℕ} {Θ : Type*} (P : Θ → Params n) (Dmax T : ℝ)
    (ℓ : ℝ → ℝ) (θ : Θ) (D : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T D t))

private theorem cost_bound {n : ℕ} {Θ : Type*} {P : Θ → Params n} {Kmin Kmax : ℝ}
    (hKmin : 0 < Kmin) (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ}
    (hDmax : 0 ≤ Dmax) (hT : 0 ≤ T) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) :
    ∃ C, ∀ θ, ∀ D ∈ admissibleDoses T Dmax, |cost P Dmax T ℓ θ D| ≤ C := by
  have hc : Continuous fun x : Fin n → ℝ => ℓ (total x) :=
    hℓ.comp (continuous_finsetSum _ fun i _ => continuous_apply i)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin n → ℝ) Kmax).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C * T, fun θ D hD => ?_⟩
  have hmem := (traj_spec hDmax hT hKmin (hadm θ) hD).2
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := C)
    (f := fun t => ℓ (total (trajectory Dmax (P θ) T D t))) fun t ht => by
      rw [uIoc_of_le hT] at ht
      exact hC _ (hmem t ⟨ht.1.le, ht.2⟩)
  rw [sub_zero, abs_of_nonneg hT, Real.norm_eq_abs] at h
  exact h

private theorem eventually_close {Θ X F : Type*} [TopologicalSpace Θ] [TopologicalSpace X]
    [SeminormedAddCommGroup F] {g : Θ × X → F} (hg : Continuous g) {K : Set X}
    (hK : IsCompact K) (θ₀ : Θ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ x ∈ K, ‖g (θ₀, x) - g (θ, x)‖ < η := by
  refine hK.eventually_forall_of_forall_eventually fun x _ => ?_
  have hc : Continuous fun z : Θ × X => ‖g (θ₀, z.2) - g z‖ :=
    ((hg.comp (continuous_const.prodMk continuous_snd)).sub hg).norm
  exact hc.continuousAt.eventually_lt continuousAt_const (by simp [hη])

private theorem cost_equicontinuous {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 ≤ Dmax) (hT : 0 ≤ T)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (θ₀ : Θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ θ in 𝓝 θ₀, ∀ D ∈ admissibleDoses T Dmax,
      |cost P Dmax T ℓ θ₀ D - cost P Dmax T ℓ θ D| ≤ ε := by
  have hK : ∀ θ, (P θ).K ≠ 0 := fun θ => (hKmin.trans_le (hadm θ).2.2.2.2.2.2.2.1.1).ne'
  obtain ⟨δ, hδ, hclose⟩ := cost_close (n := n) hℓ (R := Kmax) hT
    (ε := ε / (T + 1)) (by positivity)
  obtain ⟨L, hL1, hL2⟩ := exists_lipschitz Dmax (P θ₀) Kmax
  set C : ℝ := (1 + (1 + Dmax) * T) * Real.exp ((1 + Dmax) * L * T) with hC
  have hCpos : 0 < C := by positivity
  set η : ℝ := δ / (2 * C) with hη
  have hηpos : 0 < η := by positivity
  have hev0 := (continuous_initialState_family hP).continuousAt (x := θ₀) |>.eventually
    (Metric.ball_mem_nhds _ hηpos)
  have hev1 := eventually_close (continuous_drift_family hP hK)
    (isCompact_closedBall (0 : Fin n → ℝ) Kmax) θ₀ hηpos
  have hev2 := eventually_close (continuous_controlField_family hP hK Dmax)
    (isCompact_closedBall (0 : Fin n → ℝ) Kmax) θ₀ hηpos
  filter_upwards [hev0, hev1, hev2] with θ h0 h1 h2 D hD
  obtain ⟨hX, hXR⟩ := traj_spec hDmax hT hKmin (hadm θ₀) hD
  obtain ⟨hY, hYR⟩ := traj_spec hDmax hT hKmin (hadm θ) hD
  have hstab := stability (L := L) (ω := η) (ρ := 0) hDmax hT L.coe_nonneg hηpos.le le_rfl hX hY
    hXR hYR hD.2 (integrableOn_of_mem hD) (integrableOn_of_mem hD)
    (fun x hx y hy => by rw [← dist_eq_norm, ← dist_eq_norm]; exact hL1.dist_le_mul x hx y hy)
    (fun x hx y hy => by rw [← dist_eq_norm, ← dist_eq_norm]; exact hL2.dist_le_mul x hx y hy)
    (fun x hx => (h1 x hx).le) (fun x hx => (h2 x hx).le) (fun t _ i => by simp)
  have hx0 : ‖initialState (P θ₀) - initialState (P θ)‖ < η := by
    rw [← dist_eq_norm, dist_comm]
    exact h0
  have hlt : ∀ t ∈ Icc 0 T, ‖trajectory Dmax (P θ₀) T D t - trajectory Dmax (P θ) T D t‖ < δ := by
    intro t ht
    refine (hstab t ht).trans_lt ?_
    have hE : 0 < Real.exp ((1 + Dmax) * L * T) := Real.exp_pos _
    calc (‖initialState (P θ₀) - initialState (P θ)‖ + (1 + Dmax) * T * η + 0) *
          Real.exp ((1 + Dmax) * L * T) ≤ (η + (1 + Dmax) * T * η) *
            Real.exp ((1 + Dmax) * L * T) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ = η * C := by rw [hC]; ring
      _ = δ / 2 := by rw [hη]; field_simp
      _ < δ := half_lt_self hδ
  have hcl := hclose _ _ (isSolution_continuousOn hX hT) (isSolution_continuousOn hY hT) hXR hYR
    hlt
  calc |cost P Dmax T ℓ θ₀ D - cost P Dmax T ℓ θ D| ≤ ε / (T + 1) * T := hcl
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

private theorem cost_continuous {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 ≤ Dmax) (hT : 0 ≤ T)
    {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) {D : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax) :
    Continuous fun θ => cost P Dmax T ℓ θ D := by
  refine continuous_iff_continuousAt.2 fun θ₀ => Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [cost_equicontinuous hP hKmin hadm hDmax hT hℓ θ₀ (half_pos hε)] with θ hθ
  rw [Real.dist_eq, abs_sub_comm]
  exact (hθ D hD).trans_lt (half_lt_self hε)

private theorem cost_tendsto {n : ℕ} {Θ : Type*} {P : Θ → Params n} {Kmin Kmax : ℝ}
    (hKmin : 0 < Kmin) (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ}
    (hDmax : 0 ≤ Dmax) (hT : 0 ≤ T) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ) (θ : Θ)
    {Ds : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax)
    (hD : D ∈ admissibleDoses T Dmax) (hw : WeakL2Tendsto T Ds D) :
    Tendsto (fun k => cost P Dmax T ℓ θ (Ds k)) atTop (𝓝 (cost P Dmax T ℓ θ D)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hclose⟩ := cost_close (n := n) hℓ (R := Kmax) hT
    (ε := ε / (2 * (T + 1))) (by positivity)
  obtain ⟨L, hL1, hL2⟩ := exists_lipschitz Dmax (P θ) Kmax
  set C : ℝ := Real.exp ((1 + Dmax) * L * T) with hC
  have hCpos : 0 < C := Real.exp_pos _
  set ρ : ℝ := δ / (2 * C) with hρ
  have hρpos : 0 < ρ := by positivity
  obtain ⟨hY, hYR⟩ := traj_spec hDmax hT hKmin (hadm θ) hD
  have hYc := isSolution_continuousOn hY hT
  have hev : ∀ᶠ k in atTop, ∀ i : Fin n, ∀ t ∈ Icc 0 T,
      |∫ s in (0 : ℝ)..t, (Ds k s - D s) *
        controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i| ≤ ρ := by
    refine eventually_all.2 fun i => forcing_small hDmax hDs hD hw ?_ hρpos
    exact ((continuous_apply i).comp
      (contDiff_controlField Dmax (P θ)).continuous).comp_continuousOn hYc
  filter_upwards [hev] with k hk
  obtain ⟨hX, hXR⟩ := traj_spec hDmax hT hKmin (hadm θ) (hDs k)
  have hstab := stability (L := L) (ω := 0) (ρ := ρ) hDmax hT L.coe_nonneg le_rfl hρpos.le hX hY
    hXR hYR (hDs k).2 (integrableOn_of_mem (hDs k)) (integrableOn_of_mem hD)
    (fun x hx y hy => by rw [← dist_eq_norm, ← dist_eq_norm]; exact hL1.dist_le_mul x hx y hy)
    (fun x hx y hy => by rw [← dist_eq_norm, ← dist_eq_norm]; exact hL2.dist_le_mul x hx y hy)
    (fun x _ => by simp) (fun x _ => by simp) (fun t ht i => hk i t ht)
  have hlt : ∀ t ∈ Icc 0 T,
      ‖trajectory Dmax (P θ) T (Ds k) t - trajectory Dmax (P θ) T D t‖ < δ := by
    intro t ht
    refine (hstab t ht).trans_lt ?_
    calc (‖initialState (P θ) - initialState (P θ)‖ + (1 + Dmax) * T * 0 + ρ) *
          Real.exp ((1 + Dmax) * L * T) = ρ * C := by simp [hC]
      _ = δ / 2 := by rw [hρ]; field_simp
      _ < δ := half_lt_self hδ
  have hcl := hclose _ _ (isSolution_continuousOn hX hT) hYc hXR hYR hlt
  rw [Real.dist_eq]
  calc |cost P Dmax T ℓ θ (Ds k) - cost P Dmax T ℓ θ D| ≤ ε / (2 * (T + 1)) * T := hcl
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-! ### Uniform convergence of the ensemble costs -/

private theorem uniform_convergence {n : ℕ} {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    [MeasurableSpace Θ] [OpensMeasurableSpace Θ] {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax : ℝ} (hKmin : 0 < Kmin) (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {Dmax T : ℝ} (hDmax : 0 ≤ Dmax) (hT : 0 ≤ T) {ℓ : ℝ → ℝ} (hℓ : Continuous ℓ)
    {μ : ProbabilityMeasure Θ} {μs : ℕ → ProbabilityMeasure Θ} (hμ : Tendsto μs atTop (𝓝 μ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ D ∈ admissibleDoses T Dmax,
      |ensembleCost (μs k : Measure Θ) P Dmax T ℓ D - ensembleCost (μ : Measure Θ) P Dmax T ℓ D|
        ≤ ε := by
  obtain ⟨C, hC⟩ := cost_bound hKmin hadm hDmax hT hℓ (P := P)
  let F : admissibleDoses T Dmax → (Θ →ᵇ ℝ) := fun D =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun θ => cost P Dmax T ℓ θ D.1, cost_continuous hP hKmin hadm hDmax hT hℓ D.2⟩
  have hF : ∀ D θ, F D θ = cost P Dmax T ℓ θ D.1 := fun _ _ => rfl
  set A : Set (Θ →ᵇ ℝ) := range F with hA
  have hAc : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-C) C) isCompact_Icc A ?_ ?_
    · rintro _ θ ⟨D, rfl⟩
      exact abs_le.1 (hC θ D.1 D.2)
    · intro θ₀
      refine Metric.equicontinuousAt_iff_right.2 fun ε hε => ?_
      filter_upwards [cost_equicontinuous hP hKmin hadm hDmax hT hℓ θ₀ (half_pos hε)]
        with θ hθ
      rintro ⟨_, D, rfl⟩
      rw [Real.dist_eq]
      exact (hθ D.1 D.2).trans_lt (half_lt_self hε)
  have hev := eventually_forall_abs_le (M := 2) (l := atTop) hAc
    (r := fun k (f : Θ →ᵇ ℝ) => ∫ θ, f θ ∂(μs k : Measure Θ) - ∫ θ, f θ ∂(μ : Measure Θ))
    (fun k f _ g _ => by
      have h1 : ∀ ν : ProbabilityMeasure Θ,
          |∫ θ, f θ ∂(ν : Measure Θ) - ∫ θ, g θ ∂(ν : Measure Θ)| ≤ dist f g := by
        intro ν
        rw [← integral_sub (f.integrable _) (g.integrable _), dist_eq_norm, ← Real.norm_eq_abs]
        have h := (f - g).norm_integral_le_norm (ν : Measure Θ)
        simpa only [FunLike.coe_sub, Pi.sub_apply] using h
      have h2 := h1 (μs k)
      have h3 := h1 μ
      have h4 := abs_sub (∫ θ, f θ ∂(μs k : Measure Θ) - ∫ θ, g θ ∂(μs k : Measure Θ))
        (∫ θ, f θ ∂(μ : Measure Θ) - ∫ θ, g θ ∂(μ : Measure Θ))
      calc |(∫ θ, f θ ∂(μs k : Measure Θ) - ∫ θ, f θ ∂(μ : Measure Θ)) -
            (∫ θ, g θ ∂(μs k : Measure Θ) - ∫ θ, g θ ∂(μ : Measure Θ))| =
            |(∫ θ, f θ ∂(μs k : Measure Θ) - ∫ θ, g θ ∂(μs k : Measure Θ)) -
              (∫ θ, f θ ∂(μ : Measure Θ) - ∫ θ, g θ ∂(μ : Measure Θ))| := by ring_nf
        _ ≤ 2 * dist f g := by linarith)
    (fun f _ => tendsto_sub_nhds_zero_iff.2
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ f)) hε
  filter_upwards [hev] with k hk D hD
  exact hk (F ⟨D, hD⟩) (subset_closure ⟨⟨D, hD⟩, rfl⟩)

/-- **Γ-convergence of ensemble costs** (Scagliotti et al., Theorem 2.2, second part). Let `Θ`
be a compact metrizable space with its Borel σ-algebra, and let `P : Θ → Params n` be a
continuous family (`IsContinuousFamily`) of parameter vectors that are admissible
(`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let `D_max > 0`,
`T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Let probability measures `μₖ` converge
weakly-∗ to `μ` (convergence in `ProbabilityMeasure Θ`), and let each `D⋆ₖ` be an admissible dose
(`admissibleDoses`) that minimises the cost `𝒥ₖ` for `μₖ` (`ensembleCost`) over the admissible
doses. Then `𝒥ₖ(D⋆ₖ)` converges to the infimum of the cost `𝒥` for `μ` over the admissible doses,
and every weak `L²(0, T)` limit `D` of a subsequence of `(D⋆ₖ)` (`WeakL2Tendsto`) is an
admissible dose that minimises `𝒥`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Theorem 2.2. -/
public theorem tendsto_ensembleCost_of_tendsto {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ)
    (μs : ℕ → ProbabilityMeasure Θ) (hμ : Tendsto μs atTop (𝓝 μ)) (Dstar : ℕ → ℝ → ℝ)
    (hDstar : ∀ k, Dstar k ∈ admissibleDoses T Dmax)
    (hmin : ∀ k, IsMinOn (ensembleCost (μs k : Measure Θ) P Dmax T ℓ)
      (admissibleDoses T Dmax) (Dstar k)) :
    Tendsto (fun k => ensembleCost (μs k : Measure Θ) P Dmax T ℓ (Dstar k)) atTop
        (𝓝 (sInf (ensembleCost (μ : Measure Θ) P Dmax T ℓ '' admissibleDoses T Dmax))) ∧
      ∀ (φ : ℕ → ℕ) (D : ℝ → ℝ), StrictMono φ → WeakL2Tendsto T (fun k => Dstar (φ k)) D →
        D ∈ admissibleDoses T Dmax ∧
          IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) D
    := by
  have hT0 : 0 ≤ T := hT.le
  have hDmax0 : 0 ≤ Dmax := hDmax.le
  have hℓc : Continuous ℓ := hℓ.continuous
  have hunif := fun ε (hε : 0 < ε) =>
    uniform_convergence hP hKmin hadm hDmax0 hT0 hℓc hμ hε
  have h0U : (0 : ℝ → ℝ) ∈ admissibleDoses T Dmax :=
    ⟨memLp_const 0, Eventually.of_forall fun _ => ⟨le_rfl, hDmax0⟩⟩
  have hne : (ensembleCost (μ : Measure Θ) P Dmax T ℓ '' admissibleDoses T Dmax).Nonempty :=
    ⟨_, mem_image_of_mem _ h0U⟩
  have hbdd : BddBelow (ensembleCost (μ : Measure Θ) P Dmax T ℓ '' admissibleDoses T Dmax) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨D, -, rfl⟩
    exact integral_nonneg fun θ => intervalIntegral.integral_nonneg hT0 fun t _ => hℓ0 _
  set m := sInf (ensembleCost (μ : Measure Θ) P Dmax T ℓ '' admissibleDoses T Dmax) with hm
  have hpart1 : Tendsto (fun k => ensembleCost (μs k : Measure Θ) P Dmax T ℓ (Dstar k)) atTop
      (𝓝 m) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hunif (ε / 2) (half_pos hε)] with k hk
    have hup : ensembleCost (μs k : Measure Θ) P Dmax T ℓ (Dstar k) - ε / 2 ≤ m := by
      refine le_csInf hne ?_
      rintro _ ⟨D, hD, rfl⟩
      have h1 := isMinOn_iff.1 (hmin k) D hD
      have h2 := (abs_le.1 (hk D hD)).2
      linarith
    have hlow : m ≤ ensembleCost (μ : Measure Θ) P Dmax T ℓ (Dstar k) :=
      csInf_le hbdd (mem_image_of_mem _ (hDstar k))
    have h3 := abs_le.1 (hk (Dstar k) (hDstar k))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h3.1, h3.2]
  refine ⟨hpart1, fun φ D hφ hw => ?_⟩
  have hDU : D ∈ admissibleDoses T Dmax :=
    mem_admissibleDoses_of_weak hDmax0 (fun k => hDstar (φ k)) hw
  refine ⟨hDU, isMinOn_iff.2 fun D' hD' => ?_⟩
  have hlim1 : Tendsto (fun k => ensembleCost (μ : Measure Θ) P Dmax T ℓ (Dstar (φ k))) atTop
      (𝓝 (ensembleCost (μ : Measure Θ) P Dmax T ℓ D)) := by
    obtain ⟨C, hC⟩ := cost_bound hKmin hadm hDmax0 hT0 hℓc (P := P)
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun k => ?_)
      (integrable_const C) (fun k => Eventually.of_forall fun θ => ?_)
      (Eventually.of_forall fun θ => ?_)
    · exact (cost_continuous hP hKmin hadm hDmax0 hT0 hℓc (hDstar (φ k))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact hC θ _ (hDstar (φ k))
    · exact cost_tendsto hKmin hadm hDmax0 hT0 hℓc θ (fun k => hDstar (φ k)) hDU hw
  have hlim2 : Tendsto (fun k => ensembleCost (μ : Measure Θ) P Dmax T ℓ (Dstar (φ k))) atTop
      (𝓝 m) := by
    have hp1 := hpart1.comp hφ.tendsto_atTop
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [hφ.tendsto_atTop.eventually (hunif (ε / 2) (half_pos hε)),
      Metric.tendsto_nhds.1 hp1 (ε / 2) (half_pos hε)] with k hk1 hk2
    have h := abs_le.1 (hk1 (Dstar (φ k)) (hDstar (φ k)))
    simp only [Function.comp_apply, Real.dist_eq] at hk2
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hk2
    constructor <;> linarith [h.1, h.2, hk2.1, hk2.2]
  rw [tendsto_nhds_unique hlim1 hlim2]
  exact csInf_le hbdd (mem_image_of_mem _ hD')

end WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted
