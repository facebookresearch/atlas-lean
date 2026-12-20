/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Optimal stationary stopping by mass filling

Sources: Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., §6.4 (Remark 6.8,
Lemma 6.12) and §6.7 (Proposition 6.21 and its proof; Exercise 6.4 for monotonicity), after
Aldous and Diaconis (1987) (not read; unverified). The Lean states the mass-level form for a
general initial law. Background: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.4.2, Definition 2.48 and Lemma 2.51, pp. 35–37, for
transition matrices acting on row distributions.
-/

@[expose] public section
namespace MathlibExt.Probability.StationaryFillStoppingMasses
open Finset
variable {I : Type*} [Fintype I] [Nonempty I]

/-- **Propagate a row mass.** Apply one step of a finite transition kernel to a vector of
masses at the starting states. The operation also applies to unnormalized surviving mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and Lemma 2.51, pp. 35–37. The source describes transition matrices
acting on row distributions. This notation is local. -/
noncomputable def push (P : I → I → ℝ) (m : I → ℝ) (j : I) := ∑ i, m i*P i j

/-- **Amount of stationary mass that fits.** For a strictly positive target law on a
nonempty finite space, take the minimum of the current-to-target density ratios. By `fits`,
when the target is strictly positive this is the largest multiple of that law that fits under
the current mass at every state.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48 and Lemma 2.51, pp. 35–37. The source uses distance to the uniform law.
This lower density ratio is used for stopping rather than a spectral norm. -/
noncomputable def filled (π m : I → ℝ) := univ.inf' univ_nonempty (fun i ↦ m i/π i)

/-- **Canonical residual mass.** From each site's incoming mass subtract the same maximal
multiple of the target profile, namely `filled`. By `fits`, when the target is strictly
positive every residual is nonnegative and at least one site is exhausted.

Source: Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., §6.4 (Remark 6.8,
Lemma 6.12) and §6.7 (Proposition 6.21 and its proof; Exercise 6.4 for monotonicity), after
Aldous and Diaconis (1987) (not read; unverified). The residual is the unstopped mass of the
filling schedule. -/
noncomputable def remMass (π m : I → ℝ) (j : I) := m j-filled π m*π j

/-- **Pointwise filling certificate.** Given a positive target profile on a finite nonempty
state set, a scalar fits under the incoming mass iff it is no larger than the minimum ratio.
Subtracting this amount leaves nonnegative residuals, one of which is exactly zero.

Source: Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., §6.4 (Remark 6.8,
Lemma 6.12) and §6.7 (Proposition 6.21 and its proof; Exercise 6.4 for monotonicity), after
Aldous and Diaconis (1987) (not read; unverified). -/
theorem fits (π m : I → ℝ) (hπ : ∀ i, 0 < π i) :
    (∀ c : ℝ, (∀ i, c*π i ≤ m i) ↔ c ≤ filled π m) ∧
      (∀ i, 0 ≤ remMass π m i) ∧ ∃ i, remMass π m i=0 := by
  have eq (c : ℝ) : (∀ i, c*π i ≤ m i) ↔ c ≤ filled π m := by
    constructor
    · intro h; exact le_inf' _ _ fun i _ ↦ (le_div_iff₀ (hπ i)).mpr (h i)
    · intro h i; exact (le_div_iff₀ (hπ i)).mp (h.trans (inf'_le _ (mem_univ i)))
  obtain ⟨j,_,minim⟩ := exists_mem_eq_inf' (univ_nonempty (α := I)) (fun i ↦ m i/π i)
  refine ⟨eq,fun i ↦ sub_nonneg.mpr ((eq _).mpr le_rfl i),j,?_⟩
  unfold remMass; change m j - univ.inf' _ _ * π j = 0
  rw [minim,div_mul_cancel₀ _ (hπ j).ne',sub_self]

/-- **Fastest cumulative stationary stopping schedule.** For a finite stochastic kernel,
let a normalized starting law evolve without stopping, with a strictly positive normalized
stationary target. At each horizon the filled fraction is between zero and one, increases
with time, every residual is nonnegative, and subtracting the increment times the stationary
target from the propagated residual gives the next residual. Any competing schedule whose initial
and subsequent stopped masses have that same stationary profile and whose survivors stay
nonnegative cannot stop a larger fraction at any horizon. The result is an exact mass
schedule; it does not assert a finite expected runtime.

Source: Levin, Peres and Wilmer, *Markov Chains and Mixing Times*, 2nd ed., §6.4 (Remark 6.8,
Lemma 6.12) and §6.7 (Proposition 6.21 and its proof; Exercise 6.4 for monotonicity), after
Aldous and Diaconis (1987) (not read; unverified). The Lean states the mass-level form for a
general initial law. -/
theorem fastest (P : I → I → ℝ) (π m : I → ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (rows : ∀ i, ∑ j, P i j = 1) (pos : ∀ i, 0 < π i) (norm : ∑ i, π i = 1)
    (stationary : push P π = π) (hm : ∀ i, 0 ≤ m i) (total : ∑ i, m i = 1) :
    let v := fun n : ℕ ↦ (push P)^[n] m; let F := fun n ↦ filled π (v n)
    let r := fun n ↦ remMass π (v n)
    (∀ n, 0 ≤ F n ∧ F n ≤ 1 ∧ F n ≤ F (n+1) ∧ (∀ j, 0 ≤ r n j) ∧
      ∀ j, push P (r n) j - (F (n+1)-F n)*π j = r (n+1) j) ∧
    ∀ (G : ℕ → ℝ) (u : ℕ → I → ℝ), (∀ j, u 0 j=m j-G 0*π j) →
      (∀ n j, u (n+1) j=push P (u n) j-(G (n+1)-G n)*π j) → (∀ n j, 0 ≤ u n j) →
      ∀ n, G n ≤ F n := by
  intro v F r
  have step n : v (n+1) = push P (v n) := Function.iterate_succ_apply' ..
  have sub (w : I → ℝ) (a : ℝ) j : push P (fun i ↦ w i-a*π i) j = push P w j-a*π j := by
    unfold push; simp_rw [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    rw [← congrFun stationary j]; rfl
  have mass n : (∀ j, 0 ≤ v n j) ∧ (∑ j, v n j) = 1 := by
    induction n with
    | zero => exact ⟨hm,total⟩
    | succ n ih => rw [step]; refine ⟨fun j ↦ sum_nonneg fun i _ ↦ mul_nonneg (ih.1 i) (hP i j),?_⟩
                   unfold push; rw [sum_comm]; simp_rw [← mul_sum,rows,mul_one]; exact ih.2
  constructor
  · intro n; have ok := (fits π (v n) pos).1 (F n) |>.mpr le_rfl
    have le : F n ≤ F (n+1) := by
      apply ((fits π _ pos).1 _).mp; intro j; rw [step]
      have h := sum_le_sum (s := univ) fun i _ ↦ mul_le_mul_of_nonneg_right (ok i) (hP i j)
      simp_rw [mul_assoc,← mul_sum] at h
      exact (congrArg (F n * ·) (congrFun stationary j)).symm.le.trans h
    refine ⟨((fits π _ pos).1 0).mp (fun j ↦ by simpa using (mass n).1 j),?_,le,
      (fits π (v n) pos).2.1,?_⟩
    · have h := sum_le_sum (s := univ) fun i _ ↦ ok i
      rw [← mul_sum,norm,mul_one,(mass n).2] at h; exact h
    · intro j
      change push P (fun i ↦ v n i-F n*π i) j - _ = v (n+1) j-F (n+1)*π j
      rw [sub,← step]; ring
  · intro G u ini adv nn n
    have eq (k : ℕ) : u k = fun i ↦ v k i-G k*π i := by
      induction k with
      | zero => exact funext ini
      | succ k ih => funext j; rw [adv,ih,sub,← step]; ring
    apply ((fits π _ pos).1 _).mp; intro i; have e := nn n i; rw [eq n] at e; exact sub_nonneg.mp e

end MathlibExt.Probability.StationaryFillStoppingMasses
