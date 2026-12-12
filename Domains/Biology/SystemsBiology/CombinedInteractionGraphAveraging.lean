/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.ComparablePaths
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# A reducible fast chain with two opposite transport velocities

The chain switches within two closed pairs. Speeding up both pairs does not mix their
velocities. The standard Cauchy density, initially the same in each state, is transported
in opposite directions. Its marginal is not the transport by the stationary mean velocity.
This concerns the unconditioned assertion, not an averaging theorem with mixing hypotheses.
-/

@[expose] public section

namespace CombinedInteractionGraph

open Filter Matrix ProbabilityTheory
open scoped Real

/-- On four states `(class, bit)`, the bit flips at rate `1/ε` in each closed class, with
no transitions between classes. This is a Markov generator for `ε > 0`.
Sources: constructed here for the scaling of Kirkilionis and Sbano, arXiv:0803.0635, Eq. (1). -/
noncomputable def pairGenerator (ε : ℝ) : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  fun i j => if i.1 = j.1 then (if i.2 = j.2 then -ε⁻¹ else ε⁻¹) else 0

/-- In state `(false, b)` the velocity is `+1`; in state `(true, b)` it is `-1`.
Sources: constructed here for the state-dependent fields of arXiv:0803.0635, Eq. (2). -/
def pairVelocity (i : Bool × Bool) : ℝ := if i.1 then -1 else 1

/-- At time `t`, position `x` and state `i`, one quarter of the standard Cauchy density is
translated by `pairVelocity i * t`. Time and position are real; each of four states starts
with weight one quarter and the same conditional density.
Sources: derived here by characteristics for the master equation of arXiv:0803.0635, Eq. (1). -/
noncomputable def pairDensity (t x : ℝ) (i : Bool × Bool) : ℝ :=
  cauchyPDFReal 0 1 (x - pairVelocity i * t) / 4

open MeasureTheory in
/-- At every real time the four state densities are nonnegative at every position. Each has
Lebesgue integral one quarter over the real line, so their total probability mass is one.
Sources: derived here from the translated Cauchy densities in the two-pair construction for
Kirkilionis and Sbano, arXiv:0803.0635v3, Eq. (1), and Mathlib's Cauchy normalization. -/
theorem pairDensity_probability (t : ℝ) :
    (∀ x i, 0 ≤ pairDensity t x i) ∧
    (∀ i, (∫ x : ℝ, pairDensity t x i) = 1 / 4) ∧
    (∑ i : Bool × Bool, ∫ x : ℝ, pairDensity t x i) = 1 := by
  have shift (i : Bool × Bool) (x : ℝ) :
      pairDensity t x i = cauchyPDFReal (pairVelocity i * t) 1 x / 4 := by
    simp only [pairDensity, cauchyPDFReal, sub_zero]
  have mass (i : Bool × Bool) : (∫ x : ℝ, pairDensity t x i) = 1 / 4 := by
    simp_rw [shift]
    rw [integral_div, integral_cauchyPDFReal_eq_one _ one_ne_zero]
  refine ⟨fun x i => ?_, mass, ?_⟩
  · rw [shift]
    exact div_nonneg (cauchyPDF_pos _ one_ne_zero x).le (by norm_num)
  · simp_rw [mass]
    norm_num

/-- At a frozen concentration, suppose the velocity in state `(i,j)` is the sum of a term
`a * f i` and a term `b * g j`. Averaging any such scalar component over finite state spaces
with joint weights `p` gives the corresponding linear combination of its marginal averages.
The algebraic identity holds even for unnormalized or signed real weights.
Sources: Kirkilionis and Sbano, arXiv:0803.0635v3, §3.1, Eqs. (12)–(15). -/
theorem average_separable_velocity {I J : Type*} [Fintype I] [Fintype J]
    (p : I × J → ℝ) (f : I → ℝ) (g : J → ℝ) (a b : ℝ) :
    (∑ s, p s * (a * f s.1 + b * g s.2)) =
      a * (∑ i, (∑ j, p (i, j)) * f i) + b * (∑ j, (∑ i, p (i, j)) * g j) := by
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, p (i, j) * (a * f i)) = _
    rw [← Finset.sum_mul]
    ring
  · rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (∑ i, p (i, j) * (b * g j)) = _
    rw [← Finset.sum_mul]
    ring

private theorem switching_cancels (ε : ℝ) (g : Bool → ℝ) :
    (fun i : Bool × Bool => g i.1) ᵥ* pairGenerator ε = 0 := by
  funext ⟨a, b⟩
  cases a <;> cases b <;> simp [vecMul, dotProduct, pairGenerator, Fintype.sum_prod_type]

private theorem cauchy_diff (z : ℝ) : DifferentiableAt ℝ (cauchyPDFReal 0 1) z := by
  unfold cauchyPDFReal
  simp only [NNReal.coe_one, sub_zero, one_pow, mul_one]
  fun_prop (disch := positivity)

private theorem transport (ε t x : ℝ) (i : Bool × Bool) :
    DifferentiableAt ℝ (fun y => pairDensity t y i) x ∧
    HasDerivAt (fun s => pairDensity s x i)
      ((pairDensity t x ᵥ* pairGenerator ε) i -
        pairVelocity i * deriv (fun y => pairDensity t y i) x) t := by
  have hs := congrFun (switching_cancels ε (fun a => pairDensity t x (a, false))) i
  change (pairDensity t x ᵥ* pairGenerator ε) i = 0 at hs
  let v := pairVelocity i
  have hg := (cauchy_diff (x - v * t)).hasDerivAt
  have ht := (hg.comp t (((hasDerivAt_id t).const_mul v).const_sub x)).div_const 4
  have hx := (hg.comp x ((hasDerivAt_id x).sub_const (v * t))).div_const 4
  have hsp : HasDerivAt (fun y => pairDensity t y i)
      (deriv (cauchyPDFReal 0 1) (x - v * t) / 4) x := by
    simpa only [Function.comp_apply, id_eq, mul_one, pairDensity, v] using hx
  refine ⟨hsp.differentiableAt, ?_⟩
  rw [hs, hsp.deriv, zero_sub]
  have htime : HasDerivAt (fun s => pairDensity s x i)
      (deriv (cauchyPDFReal 0 1) (x - v * t) * -v / 4) t := by
    simpa only [Function.comp_apply, id_eq, mul_one, pairDensity, v] using ht
  convert htime using 1
  change -(v * (_ / 4)) = _
  ring

/-- **Fast switching need not give transport at the stationary mean velocity.** For every
`ε > 0` the four-state two-pair matrix is a rate matrix, the uniform probability row is
stationary and has mean velocity zero. The displayed joint densities solve the switching
transport equation at all real times and positions with uniform standard-Cauchy initial data.
At time one and position zero the actual marginal is `1/(2π)`, strictly less than the `1/π`
predicted by transport of the same initial density at velocity zero.
Sources: counterexample derived here to dropping the applicability assumption following Eq. (2)
of Kirkilionis and Sbano, arXiv:0803.0635v3, §1; switching equation (1), averaged flow (9). -/
theorem twoPair_switching_counterexample {ε : ℝ} (hε : 0 < ε) :
    IsRateMatrix (pairGenerator ε) ∧
    (fun _ : Bool × Bool => (1 / 4 : ℝ)) ᵥ* pairGenerator ε = 0 ∧
    (∑ i : Bool × Bool, (1 / 4 : ℝ) * pairVelocity i) = 0 ∧
    (∀ x i, pairDensity 0 x i = cauchyPDFReal 0 1 x / 4) ∧
    (∀ t x i, DifferentiableAt ℝ (fun y => pairDensity t y i) x ∧
      HasDerivAt (fun s => pairDensity s x i) ((pairDensity t x ᵥ* pairGenerator ε) i -
        pairVelocity i * deriv (fun y => pairDensity t y i) x) t) ∧
    (∑ i, pairDensity 1 0 i) = 1 / (2 * π) ∧ cauchyPDFReal 0 1 0 = 1 / π ∧
    (∑ i, pairDensity 1 0 i) < cauchyPDFReal 0 1 0 := by
  have hval : (∑ i, pairDensity 1 0 i) = 1 / (2 * π) := by
    norm_num [Fintype.sum_prod_type, Fintype.sum_bool, pairDensity, pairVelocity, cauchyPDFReal]
    ring
  have hbase : cauchyPDFReal 0 1 0 = 1 / π := by simp [cauchyPDFReal, one_div]
  refine ⟨⟨?_, ?_⟩, switching_cancels ε (fun _ => 1 / 4), ?_, ?_, transport ε, hval, hbase, ?_⟩
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    cases a <;> cases b <;> cases c <;> cases d <;> simp_all [pairGenerator, inv_nonneg.mpr hε.le]
  · rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [Fintype.sum_prod_type, pairGenerator]
  · norm_num [Fintype.sum_prod_type, Fintype.sum_bool, pairVelocity]
  · intro x i
    simp [pairDensity]
  · rw [hval, hbase]
    exact one_div_lt_one_div_of_lt Real.pi_pos (by linarith [Real.pi_pos])

/-- If each frozen real rate matrix on the nonempty finite state space has positive-rate
reachability comparable in either direction, then for each concentration `x` there is a unique
vector expressible as the mean of the state velocities `F s x` under a stationary probability
row of that frozen matrix. This specifies the field, not convergence to its trajectories.
Sources: Kirkilionis and Sbano, arXiv:0803.0635v3, Eq. (2) and Prop. 2.1. -/
theorem existsUnique_frozen_average {S : Type*} [Fintype S] [Nonempty S] {n : ℕ}
    (Q : (Fin n → ℝ) → Matrix S S ℝ) (F : S → (Fin n → ℝ) → Fin n → ℝ)
    (hQ : ∀ x, IsRateMatrix (Q x)) (hc : ∀ x i j,
      Relation.ReflTransGen (fun a b => 0 < Q x a b) i j ∨
      Relation.ReflTransGen (fun a b => 0 < Q x a b) j i) (x : Fin n → ℝ) :
    ∃! v : Fin n → ℝ, ∃ p : S → ℝ, (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      p ᵥ* Q x = 0 ∧ v = ∑ s, p s • F s x := by
  obtain ⟨p, ⟨hp, hm, hs⟩, hu⟩ := (hQ x).existsUnique_stationary_of_comparable_paths (hc x)
  refine ⟨_, ⟨p, hp, hm, hs, rfl⟩, ?_⟩
  rintro v ⟨q, hq, hm', hs', rfl⟩
  rw [hu q ⟨hq, hm', hs'⟩]

/-- At time one the two-pair model's marginal density is strictly smaller than the
zero-velocity prediction throughout a neighborhood of the origin, not just at a single point.
The marginal is independent of the positive switching time-scale parameter.
Sources: derived here by continuity from the two-class example for arXiv:0803.0635v3, Eq. (2). -/
theorem density_gap_near_origin :
    ∀ᶠ x in nhds (0 : ℝ), (∑ i, pairDensity 1 x i) < cauchyPDFReal 0 1 x := by
  obtain ⟨_, _, _, _, ht, _, _, hlt⟩ := twoPair_switching_counterexample (ε := 1) zero_lt_one
  have hsum : ContinuousAt (fun x => ∑ i, pairDensity 1 x i) 0 :=
    tendsto_finsetSum _ fun i _ => (ht 1 0 i).1.continuousAt.tendsto
  exact hsum.eventually_lt (cauchy_diff 0).continuousAt hlt

end CombinedInteractionGraph
