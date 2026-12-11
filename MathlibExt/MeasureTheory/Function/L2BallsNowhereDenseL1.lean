/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Balls of `L²` are closed and nowhere dense in `L¹([0,1])`

For $n\ge1$ let $A_n$ be the set of $f\in L^1([0,1])$ with $\int_0^1|f|^2\le n$. If $f_j\in A_n$
tend to $f$ in $L^1$, a subsequence converges almost everywhere and Fatou's lemma gives
$\int|f|^2\le n$. If $f\in A_n$ and $g=x^{-3/4}$, which lies in $L^1$ but not in $L^2$, then
$f+\varepsilon g$ is not square integrable for any $\varepsilon\ne0$, so $A_n$ has empty interior.
-/

public section

open MeasureTheory Set Filter Topology ENNReal

namespace L2BallsNowhereDenseL1

local notation "μ" => (volume.restrict (Icc (0 : ℝ) 1))

private theorem memLp_two_iff {h : ℝ → ℝ} (hm : AEStronglyMeasurable h μ) :
    MemLp h 2 μ ↔ ∫⁻ x, ‖h x‖ₑ ^ 2 ∂μ < ∞ := by
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ofNat_ne_top hm]
  simp

/-- The function `x ^ (-3/4)` is integrable on `[0, 1]` but not square integrable. -/
private theorem integrable_g : Integrable (fun x : ℝ ↦ x ^ (-(3 / 4) : ℝ)) μ := by
  rw [← IntegrableOn, integrableOn_Icc_iff_integrableOn_Ioo]
  exact (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)

private theorem not_memLp_g : ¬ MemLp (fun x : ℝ ↦ x ^ (-(3 / 4) : ℝ)) 2 μ := by
  intro h
  have hsq : IntegrableOn (fun x : ℝ ↦ (x ^ (-(3 / 4) : ℝ)) ^ 2) (Icc 0 1) :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mp h
  have : IntegrableOn (fun x : ℝ ↦ x ^ (-(3 / 2) : ℝ)) (Ioo 0 1) := by
    refine (hsq.mono_set Ioo_subset_Icc_self).congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    change (x ^ (-(3 / 4) : ℝ)) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]
    norm_num
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp this
  norm_num at this

/-- **Balls of $L^2$ are closed and nowhere dense in $L^1([0,1])$.** For every natural number
$n$, the set $A_n$ of $f\in L^1([0,1])$ with $\int_0^1|f(x)|^2\,dx\le n$ is a closed subset of
$L^1([0,1])$ with empty interior.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 18.5, p. 193, for positive $n$, with a hint on p. 449 (a subsequence converging
almost everywhere and Fatou's lemma; perturbation by $x^{-3/4}$), https://bass.math.uconn.edu/.
The statement for every natural $n$ and the Lean proof are derived here. -/
theorem isClosed_and_interior_eq_empty (n : ℕ) :
    IsClosed {f : Lp ℝ 1 μ | ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ n} ∧
      interior {f : Lp ℝ 1 μ | ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ n} = ∅ := by
  set A := {f : Lp ℝ 1 μ | ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ ≤ n} with hA
  have hmemLp : ∀ f ∈ A, MemLp f 2 μ := fun f hf ↦
    (memLp_two_iff (Lp.aestronglyMeasurable f)).mpr (hf.trans_lt (natCast_lt_top n))
  constructor
  · -- closedness: a subsequence converges a.e., then Fatou
    refine IsSeqClosed.isClosed fun f F hf hlim ↦ ?_
    have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' f F).mp hlim
    obtain ⟨ns, -, hns⟩ :=
      (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero h1).exists_seq_tendsto_ae
    have hpt : ∀ᵐ x ∂μ, ‖F x‖ₑ ^ 2 = liminf (fun k ↦ ‖f (ns k) x‖ₑ ^ 2) atTop :=
      hns.mono fun x hx ↦
        (((ENNReal.continuous_pow 2).tendsto _).comp
          ((continuous_eNorm.tendsto _).comp hx)).liminf_eq.symm
    change ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ ≤ n
    calc ∫⁻ x, ‖F x‖ₑ ^ 2 ∂μ = ∫⁻ x, liminf (fun k ↦ ‖f (ns k) x‖ₑ ^ 2) atTop ∂μ :=
          lintegral_congr_ae hpt
      _ ≤ liminf (fun k ↦ ∫⁻ x, ‖f (ns k) x‖ₑ ^ 2 ∂μ) atTop :=
          lintegral_liminf_le' fun k ↦
            ((Lp.aestronglyMeasurable (f (ns k))).eNorm.pow_const 2)
      _ ≤ n := liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ hf (ns k))
  · -- empty interior: perturb by a function in `L¹ \ L²`
    rw [eq_empty_iff_forall_notMem]
    intro f hf
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior f hf
    set g : Lp ℝ 1 μ := integrable_g.toL1 _
    set δ : ℝ := ε / (2 * (‖g‖ + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    have hclose : f + δ • g ∈ Metric.ball f ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le,
        hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg g]
    have h1 := hmemLp _ (interior_subset (hball hclose))
    have h2 := hmemLp f (interior_subset hf)
    have h3 : MemLp (fun x ↦ δ⁻¹ * ((f + δ • g : Lp ℝ 1 μ) x - f x)) 2 μ :=
      (h1.sub h2).const_mul δ⁻¹
    apply not_memLp_g
    refine h3.ae_eq ?_
    filter_upwards [Lp.coeFn_add f (δ • g), Lp.coeFn_smul δ g, integrable_g.coeFn_toL1]
      with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, ← mul_assoc,
      inv_mul_cancel₀ hδ0.ne', one_mul, hx3]

end L2BallsNowhereDenseL1
