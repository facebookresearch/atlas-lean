/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Testing continuity of a periodic function at infinity

The change of variables from $(-1,1)$ to the real line takes the two ends of a period to
opposite infinities. Continuity of the transformed function tests the inside of the period;
its two limits test the endpoint where successive periods meet.
-/

public section

open Function Filter Set Topology

namespace Real

local notation "I" => Ioo (-1 : ℝ) 1

private lemma denom_pos (t : I) : 0 < 1 - (t : ℝ) ^ 2 := by
  have hl : 0 < 1 + (t : ℝ) := by linarith [t.2.1]
  nlinarith [mul_pos hl (sub_pos.mpr t.2.2)]

private lemma strictMono_chart : StrictMono (fun t : I ↦ 2 * (t : ℝ) / (1 - (t : ℝ) ^ 2)) := by
  intro s t hst
  change (s : ℝ) < (t : ℝ) at hst
  apply (div_lt_div_iff₀ (denom_pos s) (denom_pos t)).mpr
  have hpos : 0 < 1 + (s : ℝ) * (t : ℝ) := by
    have hs : 0 < 1 + (s : ℝ) := by linarith [s.2.1]
    have ht : 0 < 1 + (t : ℝ) := by linarith [t.2.1]
    nlinarith [mul_pos hs ht, mul_pos (sub_pos.mpr s.2.2) (sub_pos.mpr t.2.2)]
  nlinarith [mul_pos (sub_pos.mpr hst) hpos]

private lemma inverse_mem (x : ℝ) : x / (sqrt (x ^ 2 + 1) + 1) ∈ I := by
  have hu : x < sqrt (x ^ 2 + 1) := lt_sqrt_of_sq_lt (by linarith)
  have hl : -x < sqrt (x ^ 2 + 1) := lt_sqrt_of_sq_lt (by nlinarith)
  have hd : 0 < sqrt (x ^ 2 + 1) + 1 := by positivity
  exact ⟨(lt_div_iff₀ hd).mpr (by linarith), (div_lt_iff₀ hd).mpr (by linarith)⟩

private lemma chart_right_inv (x : ℝ) :
    let t := x / (sqrt (x ^ 2 + 1) + 1)
    2 * t / (1 - t ^ 2) = x := by
  apply (div_eq_iff (denom_pos ⟨_, inverse_mem x⟩).ne').mpr
  have hs := sq_sqrt (by positivity : 0 ≤ x ^ 2 + 1)
  have hd : sqrt (x ^ 2 + 1) + 1 ≠ 0 := by positivity
  field_simp
  nlinarith [congrArg (fun r : ℝ ↦ x * r) hs]

/-- **An increasing rational coordinate from the open interval to the line.**
The map $t\mapsto 2t/(1-t^2)$ is an order isomorphism from $(-1,1)$ onto $\mathbb R$;
its inverse sends $x$ to $x/(\sqrt{x^2+1}+1)$.

Source: Finding the inverse change of variables is posed as an exercise in Jiří Lebl,
*Basic Analysis I*, v6.3, §3.5, Exercise 3.5.9(a), p. 148, https://www.jirka.org/ra/.
The order-isomorphism formulation and the rationalized expression are derived here. -/
@[expose] noncomputable def periodicIntervalChart : I ≃o ℝ where
  toFun t := 2 * (t : ℝ) / (1 - (t : ℝ) ^ 2)
  invFun x := ⟨x / (sqrt (x ^ 2 + 1) + 1), by exact inverse_mem x⟩
  left_inv t := by
    exact strictMono_chart.injective (chart_right_inv (2 * (t : ℝ) / (1 - (t : ℝ) ^ 2)))
  right_inv := by exact chart_right_inv
  map_rel_iff' := by exact strictMono_chart.le_iff_le

/-- **The square-root quotient for the inverse interval coordinate.**
At $x\ne0$ the inverse of $t\mapsto 2t/(1-t^2)$, for $-1<t<1$, is
$(\sqrt{x^2+1}-1)/x$. At $x=0$ the inverse is $0$; the same formula has this value
when division by zero is assigned the value zero.

Source: Jiří Lebl, *Basic Analysis I*, v6.3, §3.5, Exercise 3.5.9(a), p. 148,
https://www.jirka.org/ra/, specifies the square-root quotient away from zero and asks for its
inverse. The identity at zero with the stated division convention is derived here. -/
theorem periodicIntervalChart_symm_coe (x : ℝ) :
    (periodicIntervalChart.symm x : ℝ) = (sqrt (x ^ 2 + 1) - 1) / x := by
  change x / (sqrt (x ^ 2 + 1) + 1) = _
  by_cases hx : x = 0
  · simp [hx]
  have hd : sqrt (x ^ 2 + 1) + 1 ≠ 0 := by positivity
  field_simp
  nlinarith [sq_sqrt (by positivity : 0 ≤ x ^ 2 + 1)]

private theorem continuous_of_period_window {f : ℝ → ℝ} (hp : Periodic f 2)
    (hc : ContinuousOn f (Icc (-1) 1)) : Continuous f := by
  let : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  have he := AddCircle.liftIco_continuous (p := (2 : ℝ)) (a := -1) (hp (-1)).symm
    (by norm_num; exact hc)
  have hf : hp.lift = AddCircle.liftIco (2 : ℝ) (-1) f := by
    funext y
    let t := AddCircle.equivIco (2 : ℝ) (-1) y
    have hy : ((t : ℝ) : AddCircle (2 : ℝ)) = y := AddCircle.coe_equivIco
    rw [← hy, hp.lift_coe, AddCircle.liftIco_coe_apply t.property]
  rw [← hf] at he
  exact he.comp (AddCircle.continuous_mk' (2 : ℝ))

/-- **A two-periodic continuity test using both limits at infinity.**
Let $f:\mathbb R\to\mathbb R$ have period $2$. Suppose $g(0)=f(0)$ and
$g(x)=f((\sqrt{x^2+1}-1)/x)$ away from zero. Continuity of $f$ is equivalent to these
conditions: $g$ is continuous, its limits at $+\infty$ and $-\infty$ are $f(1)$ and $f(-1)$
respectively, and these endpoint values agree.

Source: Posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §3.5,
Exercise 3.5.9(b), p. 148, https://www.jirka.org/ra/. -/
theorem continuous_periodic_iff_interval_chart {f g : ℝ → ℝ} (hp : Periodic f 2)
    (hg₀ : g 0 = f 0) (hg : ∀ x ≠ 0, g x = f ((sqrt (x ^ 2 + 1) - 1) / x)) :
    Continuous f ↔ Continuous g ∧ Tendsto g atTop (𝓝 (f 1)) ∧
      Tendsto g atBot (𝓝 (f (-1))) ∧ f 1 = f (-1) := by
  have h : (-1 : ℝ) < 1 := by norm_num
  have hcomp (x : ℝ) : g x = f (periodicIntervalChart.symm x) := by
    rw [periodicIntervalChart_symm_coe]
    by_cases hx : x = 0
    · simpa [hx] using hg₀
    · exact hg x hx
  have hrecover (t : I) : g (periodicIntervalChart t) = f (t : ℝ) := by simp [hcomp]
  constructor
  · intro hc
    refine ⟨(hc.comp (continuous_subtype_val.comp periodicIntervalChart.symm.continuous)).congr
      (fun x ↦ (hcomp x).symm), ?_, ?_, by convert hp (-1) using 1; norm_num⟩
    · have ht := ((tendsto_comp_coe_Ioo_atTop h).mpr
        (hc.continuousAt (x := 1)).continuousWithinAt).comp periodicIntervalChart.symm.tendsto_atTop
      exact ht.congr (fun x ↦ (hcomp x).symm)
    · have hb := ((tendsto_comp_coe_Ioo_atBot h).mpr
        (hc.continuousAt (x := -1)).continuousWithinAt).comp
          periodicIntervalChart.symm.tendsto_atBot
      exact hb.congr (fun x ↦ (hcomp x).symm)
  · rintro ⟨hc, ht, hb, -⟩
    have hI : ContinuousOn f I := continuousOn_iff_continuous_domRestrict.mpr
      ((hc.comp periodicIntervalChart.continuous).congr hrecover)
    have hR : ContinuousWithinAt f (Iio 1) 1 := (tendsto_comp_coe_Ioo_atTop h).mp
      ((ht.comp periodicIntervalChart.tendsto_atTop).congr hrecover)
    have hL : ContinuousWithinAt f (Ioi (-1)) (-1) := (tendsto_comp_coe_Ioo_atBot h).mp
      ((hb.comp periodicIntervalChart.tendsto_atBot).congr hrecover)
    apply continuous_of_period_window hp
    intro x hx
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hx with rfl | rfl | hi
    · exact (continuousWithinAt_Ioi_iff_Ici.mp hL).mono Icc_subset_Ici_self
    · exact (continuousWithinAt_Iio_iff_Iic.mp hR).mono Icc_subset_Iic_self
    · exact (isOpen_Ioo.continuousOn_iff.mp hI hi).continuousWithinAt

end Real
