/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.HamiltonJacobiLimit.ModelVar

/-!
# Probability of the bad event from a fixed initial population

Draft. From a fixed initial population, the probability that some log-count martingale reaches
`c θ / 2`, or that some alive jump has a clock above `y`, is at most
`m · 4 G₀ (t + 1) / (c₀ (c θ / 2)²) + e^{-y} Q (t + 1) / c₀`.
-/

@[expose] public section

namespace WantedExt.Biology.HamiltonJacobiLimitWanted

open MeasureTheory ProbabilityTheory Set
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion MathlibExt.Probability.Process
open scoped ENNReal

namespace GoodEvent

variable {m : ℕ+} {K : ℕ} {b d p : Trait → ℝ} {G : ℝ → ℝ} {a M L' : ℝ}

/-- The bad event from the initial population `x`. -/
def bad (K : ℕ) (m : ℕ+) (b d p : Trait → ℝ) (G : ℝ → ℝ) (a M L' t θ y : ℝ)
    (x : Population m) : Set (Noise m) :=
  {ω | (∃ i j, Real.log K * θ / 2 ≤ |Close.logMart K m b d p G a M L' t x i j ω|) ∨
    ∃ j, ω ∈ Compensated.alive (EventJumpHold.holdRate (eventRate K m b d p G)) x
      (Close.U K m a M L') t j ∧ y < (ω j).2}

/-- **The bad event is unlikely.** -/
theorem measure_bad_le (hK : 1 < K) (hb : ∀ x, 0 ≤ b x) (hd : ∀ x, 0 ≤ d x)
    (hp : ∀ x, 0 ≤ p x) (hG0 : ∀ y, 0 ≤ G y) {bbar dbar pbar CRin bmin t θ y : ℝ}
    (hbb : ∀ x, b x ≤ bbar) (hdb : ∀ x, d x ≤ dbar) (hpb : ∀ x, p x ≤ pbar)
    (hbmin0 : 0 < bmin) (hbmin : ∀ x, bmin ≤ b x) (hKb : 1 ≤ bmin * (K : ℝ) ^ a)
    (hC : 0 ≤ bbar + dbar + pbar * CRin)
    (hRin : ∀ s : Finset ℤ, ∑ ℓ ∈ s, spacing m * Real.log K *
      (G (spacing m * Real.log K * ℓ) * Real.exp (L' * |spacing m * Real.log K * ℓ|)) ≤ CRin)
    (ht : 0 ≤ t) (hθ : 0 < θ) (hy : 0 ≤ y) (x : Population m) :
    JumpHold.inputMeasure (jumpKernel K m b d p G) (bad K m b d p G a M L' t θ y x) ≤
      ENNReal.ofReal ((m : ℝ) * (4 * ((8 * (bbar + dbar + pbar * CRin) / (K : ℝ) ^ a +
          16 * (bbar + dbar + pbar * CRin) ^ 2 / (bmin * (K : ℝ) ^ a)) * (t + 1)) /
        ((∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure (jumpKernel K m b d p G)) *
          (Real.log K * θ / 2) ^ 2))) +
      ENNReal.ofReal (Real.exp (-y) * ((1 + (m : ℝ) * ((K : ℝ) ^ M *
          (bbar + dbar + pbar * CRin))) * (t + 1)) /
        ∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure (jumpKernel K m b d p G)) := by
  set P := jumpKernel K m b d p G
  set q := EventJumpHold.holdRate (eventRate K m b d p G)
  have hq0 : ∀ y, 0 < q y := EventJumpHold.holdRate_pos _ (fun e y => le_max_left _ _)
  have hlogK : 0 < Real.log K := Real.log_pos (by exact_mod_cast hK)
  have hN0 : (0 : ℝ) < (K : ℝ) ^ a := by positivity
  have hq1 : ∀ z ∈ Close.U K m a M L', 1 ≤ q z := fun z hz => by
    have hN := Good.rpow_le_of_le_exponent hK (by have := hz.1 0; omega) (hz.2.1 0)
    refine hKb.trans ((le_of_eq (mul_comm _ _)).trans ?_ |>.trans (ModelVar.holdRate_ge hb z 0))
    exact mul_le_mul hN (hbmin _) hbmin0.le (hN0.le.trans hN)
  set G₀ := 8 * (bbar + dbar + pbar * CRin) / (K : ℝ) ^ a +
    16 * (bbar + dbar + pbar * CRin) ^ 2 / (bmin * (K : ℝ) ^ a)
  have hG₀ : 0 ≤ G₀ := by positivity
  have hκ : (0 : ℝ) ≤ 2 / (K : ℝ) ^ a := by positivity
  have hη : 0 < Real.log K * θ / 2 := by positivity
  have hmart : ∀ i, JumpHold.inputMeasure P {ω | ∃ j, Real.log K * θ / 2 ≤
      |Close.logMart K m b d p G a M L' t x i j ω|} ≤
      ENNReal.ofReal (4 * (G₀ * (t + 1)) / ((∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P) *
        (Real.log K * θ / 2) ^ 2)) := fun i =>
    Compensated.measure_exists_ge (P := P) (f := fun n => Real.log (n i)) hκ x q hq0 hq1 hG₀
      (fun z hz => ModelVar.test_var_le hK hb hd hp hG0 hbb hdb hpb hbmin0 hbmin hRin z hz i)
      ht hη
  have hclock := CompTime.measure_exists_clock_gt P hq0 x hq1 (by positivity)
    (fun z hz => ModelVar.holdRate_le_good hK hb hd hp hG0 hbb hdb hpb hC hRin z hz) ht hy
  have hsplit : bad K m b d p G a M L' t θ y x ⊆ (⋃ i, {ω | ∃ j, Real.log K * θ / 2 ≤
      |Close.logMart K m b d p G a M L' t x i j ω|}) ∪
      {ω | ∃ j, ω ∈ Compensated.alive q x (Close.U K m a M L') t j ∧ y < (ω j).2} := by
    rintro ω (⟨i, j, h⟩ | h)
    · exact Or.inl (mem_iUnion.2 ⟨i, j, h⟩)
    · exact Or.inr h
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans (add_le_add ?_ hclock))
  refine (measure_iUnion_fintype_le _ _).trans ?_
  calc ∑ i, JumpHold.inputMeasure P {ω | ∃ j, Real.log K * θ / 2 ≤
        |Close.logMart K m b d p G a M L' t x i j ω|}
      ≤ ∑ _i : Fin (m : ℕ), ENNReal.ofReal (4 * (G₀ * (t + 1)) /
          ((∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P) * (Real.log K * θ / 2) ^ 2)) :=
        Finset.sum_le_sum fun i _ => hmart i
    _ = ENNReal.ofReal ((m : ℝ) * (4 * (G₀ * (t + 1)) /
          ((∫ e, min (max e.2 0) 1 ∂JumpHold.stepMeasure P) * (Real.log K * θ / 2) ^ 2))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ = _ := by congr 2

end GoodEvent

end WantedExt.Biology.HamiltonJacobiLimitWanted
