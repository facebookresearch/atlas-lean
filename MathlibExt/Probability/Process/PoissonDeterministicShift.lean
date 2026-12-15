/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.PoissonProcess
import Mathlib.Tactic.Ring

/-! # Deterministic shifts of a Poisson process -/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal

namespace ProbabilityTheory

/-- **Restarting a Poisson clock at a deterministic time.** If $N$ is a Poisson process of
rate $r$, then $t\mapsto N(s+t)-N(s)$ is a Poisson process of the same rate for any fixed
$s\ge 0$. This statement is about the shifted process's law, not a random stopping time.

Source: derived here by shifting the deterministic indices in the Poisson process axioms. -/
theorem IsPoissonProcess.shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0} (hN : IsPoissonProcess N r P) (s : ℝ≥0) :
    IsPoissonProcess (fun t ω ↦ N (s + t) ω - N s ω) r P := by
  have hsub {u v : ℝ≥0} (huv : u ≤ v) : ∀ᵐ ω ∂P,
      (N (s + v) ω - N s ω) - (N (s + u) ω - N s ω) = N (s + v) ω - N (s + u) ω := by
    filter_upwards [hN.ae_monotone] with ω hm
    have ha : N s ω ≤ N (s + u) ω := hm (le_add_of_nonneg_right zero_le)
    have hb := hm (add_le_add_right huv s)
    omega
  refine ⟨Eventually.of_forall (fun ω ↦ by simp), hN.ae_monotone.mono ?_, ?_, ?_⟩
  · intro ω hω u v huv
    exact Nat.sub_le_sub_right (hω (add_le_add_right huv s)) _
  · intro n t ht
    have horig := hN.hasIndepIncrements n (fun i ↦ s + t i)
      (fun i j hij ↦ add_le_add_right (ht hij) s)
    refine iIndepFun.congr (fun i ↦ ?_) horig
    apply EventuallyEq.symm
    have hcast : i.castSucc ≤ i.succ := by
      change i.val ≤ i.val + 1
      exact Nat.le_succ _
    exact hsub (ht hcast)
  · intro u v huv
    have he : (s + v) - (s + u) = v - u := by
      apply NNReal.coe_injective
      rw [NNReal.coe_sub (add_le_add_right huv s), NNReal.coe_sub huv]
      simp only [NNReal.coe_add]
      ring
    rw [← he]
    exact (hN.hasLaw_sub (add_le_add_right huv s)).congr (hsub huv)

end ProbabilityTheory
