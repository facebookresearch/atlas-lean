/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Product Poisson balance for open systems of independent particles

The one-site Poisson recursion gives pointwise global balance for immigration, removal, and
first-order transport. Neither the rates nor the intensities need to be divided by a stationary
mean, so unoccupied sites are included.
-/

@[expose] public section

open MeasureTheory Finset Function
open scoped NNReal

namespace ProbabilityTheory

/-- **Predecessor weight for an arrival.** On a vector `x` of natural counts, this is zero
when `x j = 0`, and otherwise the weight `w` with one particle removed from site `j`.

Sources: derived from the incoming terms of the chemical master equation; Jahnke and Huisinga,
*Journal of Mathematical Biology* 54 (2007), 1–26, §2, https://doi.org/10.1007/s00285-006-0034-x. -/
noncomputable def arrivalPredecessor {I : Type*} [DecidableEq I] (w : (I → ℕ) → ℝ)
    (x : I → ℕ) (j : I) : ℝ := if x j = 0 then 0 else w (update x j (x j - 1))

private theorem poisson_succ (c : ℝ≥0) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (poissonMeasure c).real {n + 1} =
      (c : ℝ) * (poissonMeasure c).real {n} := by
  simp only [poissonMeasure_real_singleton, pow_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp

/-- **Global balance for immigration, removal, and transport.** For a finite set of sites and a
measure `Q` on natural count vectors, write `w x = Q.real {x}`. At every state, the sum of the
incoming immigration, transfer, and removal fluxes equals `w x` times the total outgoing rate.
`b` and `d` are the immigration and per-particle removal coefficients; `T i j` is the
per-particle rate from `i` to `j`. As an equality the definition applies also to signed rates.

Sources: Jahnke and Huisinga, *Journal of Mathematical Biology* 54 (2007), §2,
https://doi.org/10.1007/s00285-006-0034-x. -/
noncomputable def OpenTransportBalance {I : Type*} [Fintype I] [DecidableEq I]
    (b d : I → ℝ) (T : I → I → ℝ) (Q : Measure (I → ℕ)) : Prop :=
  let w := fun y : I → ℕ => Q.real {y}
  ∀ x, (∑ j, (b j * arrivalPredecessor w x j + arrivalPredecessor (fun y =>
        ∑ i, T i j * (y i + 1 : ℕ) * w (update y i (y i + 1))) x j +
        d j * (x j + 1 : ℕ) * w (update x j (x j + 1)))) =
      ∑ i, (b i + (d i + ∑ j, T i j) * x i) * w x

/-- **Pointwise stationary product law for an open transport network.** On a finite set of sites,
let `b` be the immigration rates, `d` the per-particle death rates, and `T i j` the per-particle
transfer rates. If each nonnegative intensity `c j` balances its total incoming and outgoing
flux, the product of the Poisson laws of these intensities satisfies global balance at every
count state. The three terms on the left are immigration, transfer, and removal into that state;
the right is its mass times its total exit rate. In a stochastic model the rates are nonnegative;
the algebraic identity also holds for real coefficients. Zero intensities are allowed.

Sources: Filatova, Popović and Grima (2021), constitutive limit following Eq. (9), citing
Jahnke and Huisinga, *Journal of Mathematical Biology* 54 (2007), 1–26,
https://doi.org/10.1007/s00285-006-0034-x; the pointwise verification is derived here. -/
theorem poisson_pi_transport_balance {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℝ≥0)
    (b d : I → ℝ) (T : I → I → ℝ)
    (h : ∀ j, b j + ∑ i, T i j * c i = (d j + ∑ i, T j i) * c j) :
    OpenTransportBalance b d T (Measure.pi fun i => poissonMeasure (c i)) := by
  classical
  intro x
  let w (y : I → ℕ) := (Measure.pi (fun i => poissonMeasure (c i))).real {y}
  have mass (y : I → ℕ) : w y = ∏ i, (poissonMeasure (c i)).real {y i} := by
    simp [w, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  have up (y : I → ℕ) (i : I) : ((y i + 1 : ℕ) : ℝ) * w (update y i (y i + 1)) = c i * w y := by
    rw [mass, mass, ← mul_prod_erase univ _ (mem_univ i),
      ← mul_prod_erase univ (fun s => (poissonMeasure (c s)).real {y s}) (mem_univ i),
      update_self, ← mul_assoc, poisson_succ, mul_assoc]
    congr 2
    apply prod_congr rfl
    intro j hj
    rw [update_of_ne (ne_of_mem_erase hj)]
  have down (j : I) : c j * arrivalPredecessor w x j = (x j : ℝ) * w x := by
    cases hn : x j with
    | zero => simp [arrivalPredecessor, hn]
    | succ n =>
      have e := up (update x j n) j
      simp only [update_self, update_idem] at e
      have hu : update x j (n + 1) = x := by rw [← hn, update_eq_self]
      rw [hu] at e
      simpa [arrivalPredecessor, hn] using e.symm
  have moves (j : I) : arrivalPredecessor (fun y =>
      ∑ i, T i j * (y i + 1 : ℕ) * w (update y i (y i + 1))) x j =
      (∑ i, T i j * c i) * arrivalPredecessor w x j := by
    unfold arrivalPredecessor
    split_ifs
    · simp
    · simp_rw [mul_assoc, up]
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      ring
  have total : ∑ j, d j * (c j : ℝ) = ∑ j, b j := by
    have H := sum_congr (s₁ := univ) rfl (fun j _ => h j)
    simp only [add_mul, sum_add_distrib, sum_mul] at H
    have t : (∑ j, ∑ i, T i j * (c i : ℝ)) = ∑ i, ∑ j, T i j * c i := sum_comm
    linarith only [H, t]
  change ∑ j, (b j * arrivalPredecessor w x j + _ + _) = _
  calc _ = ∑ j, ((d j + ∑ i, T j i) * (x j : ℝ) * w x + d j * c j * w x) := by
          apply sum_congr rfl
          intro j _
          rw [moves, ← add_mul, h, mul_assoc (d j + _) (c j : ℝ), down,
            mul_assoc (d j) _ _, up]
          ring
       _ = _ := by
          simp only [add_mul, sum_add_distrib, ← sum_mul]
          rw [total]
          ring

end ProbabilityTheory
