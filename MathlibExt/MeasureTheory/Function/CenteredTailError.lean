/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Pointwise Cauchy convergence from centered tail errors

At a fixed tolerance, points where every tail is bad lie in every one of the bad sets.
Their outer measure is thus bounded by the infimum of those outer measures. A countable
collection of tolerances suffices to obtain the pointwise Cauchy condition.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace MeasureTheory

variable {X Y : Type*} [PseudoMetricSpace Y]

/-- **The centered tail error of a sequence of functions.**
For maps $f_n:X\to Y$ into a pseudometric space, the centered error at $x$ and index $n$ is
the supremum of $d(f_m(x),f_n(x))$ over all $m\ge n$. It takes values in $[0,\infty]$;
an unbounded tail has infinite error.

Source: the real-valued formula is part of the problem posed as an exercise in Richard F. Bass,
*Real Analysis for Graduate Students*, version 5.0, §10.2, Exercise 10.7, p. 87,
https://bass.math.uconn.edu/. The pseudometric version is derived here. -/
@[expose] noncomputable def centeredTailError (f : ℕ → X → Y) (n : ℕ) (x : X) : ℝ≥0∞ :=
  ⨆ k : ℕ, ENNReal.ofReal (dist (f (n + k) x) (f n x))

variable [MeasurableSpace X] {μ : Measure X}

/-- **Arbitrarily small bad-tail masses imply the pointwise Cauchy property almost everywhere.**
Let $f_n:X\to Y$ on a measure space $(X,\mathcal A,\mu)$ with pseudometric target $Y$.
Write $G_n(x)=\sup_{m\ge n}d(f_m(x),f_n(x))$. If for every $a>0$ the infimum over $n$ of
the outer measures of $\{G_n>a\}$ is zero, then $(f_n(x))_n$ is Cauchy for almost every $x$.
No finite-total-mass or measurability assumption is needed.

Source: derived here. The convergence-in-measure condition for real measurable functions is
posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version 5.0,
§10.2, Exercise 10.7, p. 87, https://bass.math.uconn.edu/. -/
theorem ae_cauchySeq_of_iInf_centeredTailError {f : ℕ → X → Y}
    (h : ∀ a : ℝ, 0 < a → (⨅ n, μ {x | ENNReal.ofReal a < centeredTailError f n x}) = 0) :
    ∀ᵐ x ∂μ, CauchySeq (fun n ↦ f n x) := by
  let r (k : ℕ) : ℝ := 1 / (k + 1)
  let bad (k n : ℕ) := {x | ENNReal.ofReal (r k) < centeredTailError f n x}
  have hn (k : ℕ) : μ (⋂ n, bad k n) = 0 := by
    refine le_antisymm ?_ zero_le
    calc
      _ ≤ ⨅ n, μ (bad k n) := le_iInf fun n ↦ measure_mono (iInter_subset _ n)
      _ = 0 := h _ (by dsimp [r]; positivity)
  filter_upwards [ae_all_iff.mpr (fun k ↦ measure_eq_zero_iff_ae_notMem.mp (hn k))] with x hx
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hnot := hx k
  simp only [mem_iInter, not_forall] at hnot
  obtain ⟨n, hnx⟩ := hnot
  refine ⟨n, fun m hm ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have htail : centeredTailError f n x ≤ ENNReal.ofReal (r k) := le_of_not_gt hnx
  have hterm := (le_iSup (fun j ↦ ENNReal.ofReal (dist (f (n + j) x) (f n x))) j).trans htail
  have hr : 0 ≤ r k := by dsimp [r]; positivity
  exact ((ENNReal.ofReal_le_ofReal_iff hr).mp hterm).trans_lt hk

/-- **Convergence in measure of the centered tail errors gives almost-everywhere convergence.**
For a sequence of measurable real functions $f_n$ on $(X,\mathcal A,\mu)$, put
$G_n(x)=\sup_{m\ge n}|f_m(x)-f_n(x)|$. If $\mu\{G_n>a\}$ tends to zero for each real
$a>0$, then there is a measurable real function $g$ such that $f_n(x)\to g(x)$ almost
everywhere. In particular it is the full sequence, not just a subsequence, that converges.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, §10.2, Exercise 10.7, p. 87, https://bass.math.uconn.edu/. The hint on p. 433 first extracts
a subsequence that is Cauchy almost everywhere and then controls the whole tail. The proof here
instead bounds the set where every centered tail is bad. -/
theorem exists_measurable_limit_of_centeredTailError {f : ℕ → X → ℝ} (hf : ∀ n, Measurable (f n))
    (h : ∀ a : ℝ, 0 < a → Tendsto (fun n ↦ μ {x | ENNReal.ofReal a < centeredTailError f n x})
      atTop (𝓝 0)) :
    ∃ g : X → ℝ, Measurable g ∧ ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  have hc := ae_cauchySeq_of_iInf_centeredTailError (μ := μ) (f := f) (fun a ha ↦
    le_antisymm (ge_of_tendsto' (h a ha) (fun n ↦ iInf_le _ n)) zero_le)
  exact measurable_limit_of_tendsto_metrizable_ae (fun n ↦ (hf n).aemeasurable)
    (hc.mono fun _ hC ↦ cauchySeq_tendsto_of_complete hC)

end MeasureTheory
