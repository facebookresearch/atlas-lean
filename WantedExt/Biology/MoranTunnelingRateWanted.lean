/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Moran
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public section

namespace WantedExt.Biology.MoranTunnelingRateWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Moran
open scoped ENNReal

/-- The continuous-time Moran generator `N (M - I)`, where `M` is the existing discrete
Moran transition matrix. Its upward and downward rates are respectively
`(N - i) * i * r / (i * r + N - i)` and `i * (N - i) / (i * r + N - i)`;
`0` and `N` absorb. -/
noncomputable def moranRateMatrix (N : ℕ) (r : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  fun i j => (N : ℝ) * (moranProb r N i j - if i = j then 1 else 0)

/-- Positive intermediate fitness makes the continuous-time Moran generator a rate matrix. -/
theorem moranRateMatrix_isRateMatrix (N : ℕ) (r : ℝ) (hr : 0 < r) :
    IsRateMatrix (moranRateMatrix N r) where
  nonneg_of_ne := by
    intro i j hij
    rw [moranRateMatrix, ite_eq_right hij, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg N) ((moranMatrix N hr).nonneg i j)
  sum_row := by
    intro i
    have hunfold : ∀ j, moranRateMatrix N r i j
        = ↑N * (moranProb r N i j - (if i = j then 1 else 0)) := fun j => rfl
    have hsum : ∑ j, moranRateMatrix N r i j
        = ∑ j, ↑N * (moranProb r N i j - (if i = j then 1 else 0)) :=
      Finset.sum_congr rfl (fun j _ => hunfold j)
    rw [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hrow : ∑ j, moranProb r N i j = 1 := (moranMatrix N hr).row_sum i
    rw [hrow]
    have hite : ∑ j, (if i = j then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_ite_eq Finset.univ i (fun _ => (1 : ℝ)),
        ite_eq_left (Finset.mem_univ i)]
    rw [hite, sub_self, mul_zero]

/-- The sample space `ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ` of the inputs driving a Moran lineage: a
sequence of steps, each pairing a jump map of the states `{0, …, N}` with a real clock value. The
type carries no probability law. -/
abbrev MoranNoise (N : ℕ) := ℕ → (Fin (N + 1) → Fin (N + 1)) × ℝ

/-- Total mutant occupation over nonnegative time, retaining infinity for divergent paths. -/
noncomputable def occupationTime (N : ℕ) (r : ℝ) (i : Fin (N + 1))
    (ω : MoranNoise N) : ℝ≥0∞ :=
  ∫⁻ t : ℝ in Set.Ici 0,
    ((ctmcPath (moranRateMatrix N r) i ω t.toNNReal).val : ℝ≥0∞)

/-- The quantity `P` of Iwasa, Michor and Nowak (2004), equation (2), for the Moran lineage started
at `i` and driven by `ω`: `exp(-r u₂ ρ(a) T)`, where `T = occupationTime N r i ω` and
`ρ(a) = moranFixation a N 1`, and `0` when `T` is infinite. For `a > 1`, `moranFixation a N 1` is
`(1 - 1 / a) / (1 - 1 / a ^ N)`. -/
noncomputable def noSuccessfulMutation (N : ℕ) (r a u₂ : ℝ) (i : Fin (N + 1))
    (ω : MoranNoise N) : ℝ :=
  if occupationTime N r i ω = ∞ then 0
  else Real.exp (-r * u₂ * moranFixation a N 1 * (occupationTime N r i ω).toReal)

/-- Absorption at zero, expressed as a finite hitting time of the absorbing state. -/
noncomputable def zeroAbsorption (N : ℕ) (r : ℝ) (i : Fin (N + 1)) : Set (MoranNoise N) :=
  {ω | ctmcHittingTime (moranRateMatrix N r) i {0} ω < ∞}

/-- **Tunneling through a neutral or deleterious intermediate in the Moran process.**
Let `N ≥ 2`, `0 < r ≤ 1`, `a > 1`, and `u₁, u₂ > 0`. Under the continuous-time
Moran law, put `P = noSuccessfulMutation`, `V i = Eᵢ[P]`, and let `A` be absorption
at zero from one intermediate cell. With the conditional law `μ[|A]`, define
`R = N * u₁ * Pr(A) * E₁[1 - P | A]`. Then
`R = N * u₁ * (Pr(A) - V 1)`, `R > 0`, `V 0 = 1`, `V N = 0`, and every
interior state satisfies the displayed backward equation below.

The occupation integral uses Lebesgue measure on `[0,∞)` and retains divergence;
`P = 0` for infinite occupation, including fixation at `N`. The law is constructed
from the existing Moran transitions with the continuous-time factor `N`.
Starting the path at `i` implements conditioning on the deterministic initial state.

Source: Y. Iwasa, F. Michor and M. A. Nowak, "Stochastic tunnels in evolutionary
dynamics", Genetics 166 (2004), 1571–1579, pp. 1573–1574, equations (4) and (7),
https://doi.org/10.1534/genetics.166.3.1571. -/
theorem_wanted moran_tunneling_rate (N : ℕ) (r a u₁ u₂ : ℝ)
    (hN : 2 ≤ N) (hr : 0 < r) (hr₁ : r ≤ 1) (ha : 1 < a)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) :
    let μ := ctmcInputMeasure (moranRateMatrix_isRateMatrix N r hr)
    let one : Fin (N + 1) := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_lt hN)⟩
    let A := zeroAbsorption N r one
    let V := fun i : Fin (N + 1) => ∫ ω, noSuccessfulMutation N r a u₂ i ω ∂μ
    let R := (N : ℝ) * u₁ * μ.real A *
      (∫ ω, 1 - noSuccessfulMutation N r a u₂ one ω ∂μ[|A])
    R = (N : ℝ) * u₁ * (μ.real A - V one) ∧
    0 < R ∧
    V 0 = 1 ∧
    V (Fin.last N) = 0 ∧
    ∀ (i : ℕ) (hi₀ : 0 < i) (hiN : i < N),
      0 = -r * u₂ * moranFixation a N 1 * V ⟨i, Nat.lt_succ_of_lt hiN⟩ +
        (r * (V ⟨i + 1, Nat.succ_lt_succ hiN⟩ - V ⟨i, Nat.lt_succ_of_lt hiN⟩) +
          (V ⟨i - 1, Nat.lt_of_le_of_lt (Nat.sub_le i 1) (Nat.lt_succ_of_lt hiN)⟩ -
            V ⟨i, Nat.lt_succ_of_lt hiN⟩)) *
          ((N : ℝ) - i) / ((i : ℝ) * r + ((N : ℝ) - i))

end WantedExt.Biology.MoranTunnelingRateWanted
