/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Integrating one substitute supplier into a buyer -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.IntegratedSupplierPivots
open MeasureTheory

/-- **Pivotal share from a conditional roll-call probability.** Assign a separate
independent uniform arrival time to each voting identity. Given the arrival time of
the name under consideration, write $u$ for the chance another name has not arrived.
Integrating the conditional chance that the arriving name enables production gives
its share of the single unit of surplus. After integration of two firms their one
surviving identity has one arrival time, not the earlier of their two former times.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, concerns coalition
resources. The purchasing technology and its roll-call valuation are specified here. -/
def share (conditional : ℝ → ℝ) := ∫ u in (0 : ℝ)..1, conditional u

/-- **Acquiring a supplier can reverse sign when a substitute enters the market.**
Production requires one designated buyer and at least one supplier from each of
two disjoint classes. There are $a+1$ suppliers of the purchased class and $n>0$
of the other. Integrate one supplier of the first class into the buyer, retiring
its separate vote. Compare the integrated pivotal share with the two former shares
added together. The gain equals $F(a)-F(a+n)$ for $F(j)=j/((j+1)(j+2))$.
Acquiring the sole supplier of its class strictly loses power; with one substitute
and one other-class supplier there is no gain or loss. Every other case with a
substitute strictly gains. All arrival times are independent in each organization.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares coalition
returns. The substitution and integration comparison is derived here. -/
theorem integration (a n : ℕ) (other : 0 < n) :
    let buyer := share (fun u => (1 - u ^ (a + 1)) * (1 - u ^ n))
    let vendor := share (fun u => (1 - u) * u ^ a * (1 - u ^ n))
    let unified := share (fun u => 1 - u ^ n)
    let F := fun j : ℕ => (j : ℝ) / ((j + 1) * (j + 2))
    let gain := unified - buyer - vendor
    gain=F a - F (a + n) ∧ (gain<0 ↔ a=0) ∧ (gain=0 ↔ a=1 ∧ n=1) ∧
      (0<gain ↔ 2≤a ∨ (a=1 ∧ 2≤n)) := by
  intro buyer vendor unified F gain
  have moment (j : ℕ) : share (fun u => u ^ j)=1 / ((j : ℝ) + 1) := by
    dsimp [share]; rw [integral_pow]; simp
  have split (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q) :
      share p - share q=share (fun u => p u - q u) := by
    dsimp [share]
    rw [intervalIntegral.integral_sub (hp.intervalIntegrable ..) (hq.intervalIntegrable ..)]
  have part (j : ℕ) : share (fun u => (2 * u - 1) * u ^ j)=F j := by
    have eq : (fun u : ℝ => (2 * u - 1) * u ^ j)=(fun u => 2 * u ^ (j + 1) - u ^ j) := by
      funext u; rw [pow_succ]; ring
    rw [eq,← split _ _ (by fun_prop) (by fun_prop)]
    have dbl : share (fun u : ℝ => 2 * u ^ (j + 1))=2 * share (fun u => u ^ (j + 1)) := by
      dsimp [share]; rw [intervalIntegral.integral_const_mul]
    rw [dbl, moment, moment]; dsimp [F]; push_cast
    field_simp; ring
  have value : gain=F a - F (a + n) := by
    dsimp only [gain, unified, buyer, vendor]
    rw [split _ _ (by fun_prop) (by fun_prop), split _ _ (by fun_prop) (by fun_prop),
      ← part a,← part (a + n), split _ _ (by fun_prop) (by fun_prop)]
    congr 1; funext u; rw [pow_add, pow_succ]; ring
  have sign : gain * ((a : ℝ) + 1) * (a + 2) * (a + n + 1) * (a + n + 2)=
      (n : ℝ) * (a ^ 2 + a * n - 2) := by
    rw [value]; dsimp [F]; push_cast; field_simp; ring
  have den : 0<((a : ℝ) + 1) * (a + 2) * (a + n + 1) * (a + n + 2) := by positivity
  have eq : gain * (((a : ℝ) + 1) * (a + 2) * (a + n + 1) * (a + n + 2))=
      (n : ℝ) * (a ^ 2 + a * n - 2) := by
    linear_combination sign
  have np : (0 : ℝ)<n := by exact_mod_cast other
  refine ⟨value, ?_⟩; rcases a with _|a
  · have neg : gain<0 := neg_of_mul_neg_left (by rw [eq]; norm_num; exact other) den.le
    simp [neg, neg.ne, not_lt.mpr neg.le]
  rcases a with _|a
  · by_cases one : n=1
    · subst n; norm_num at eq; simp [eq]
    · have two : 2≤n := by omega
      have nr : (2 : ℝ)≤n := by exact_mod_cast two
      have pos : 0<gain := pos_of_mul_pos_left (by
        rw [eq]; apply mul_pos np; push_cast; linarith only [nr]) den.le
      simp [pos, pos.ne', not_lt.mpr pos.le, one, two]
  · have ar : (2 : ℝ)≤(a.succ.succ : ℕ) := by exact_mod_cast (show 2≤a + 2 by omega)
    have inner : 0<(a.succ.succ : ℝ) ^ 2 + a.succ.succ * n - 2 := by
      nlinarith only [ar, sq_nonneg ((a.succ.succ : ℝ) - 2),
        mul_pos (by positivity : (0 : ℝ)<a.succ.succ) np]
    have pos : 0<gain := pos_of_mul_pos_left (by rw [eq]; exact mul_pos np inner) den.le
    simp [pos, pos.ne', not_lt.mpr pos.le]

end MathlibExt.GameTheory.IntegratedSupplierPivots
