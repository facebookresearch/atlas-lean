/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.BirthDeathStationary
public import Mathlib.LinearAlgebra.Matrix.Block
import MathlibExt.Probability.Queueing.ErlangLoss
import Mathlib.Order.SuccPred.Relation
import Mathlib.Order.SuccPred.Fin

/-! # The invariant law of the Erlang loss chain -/

public section

open Finset Matrix

namespace ProbabilityTheory

private noncomputable abbrev weight (a : ℝ) (k : ℕ) := a ^ k / k.factorial
private noncomputable abbrev total (a : ℝ) (k : ℕ) := ∑ i ∈ range (k + 1), weight a i

private lemma ratio_update {u v z d a : ℝ} (hz : 0 < z) (hv : 0 ≤ v) (hd : 0 < d + a * (u / z))
    (h : v * d = a * u) : v / (z + v) = a * (u / z) / (d + a * (u / z)) := by
  apply (eq_div_iff hd.ne').mpr
  field_simp [hz.ne', (add_pos_of_pos_of_nonneg hz hv).ne']
  linear_combination z * h

private lemma erlang_recursion {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    let B := fun n ↦ weight a n / total a n
    B (k + 1) = a * B k / (k + 1 + a * B k) := by
  intro B
  have hw (i : ℕ) : 0 ≤ weight a i := div_nonneg (pow_nonneg ha _) (by positivity)
  have hZ (n : ℕ) : 0 < total a n := sum_pos' (fun i _ ↦ hw i)
    ⟨0, mem_range.mpr (Nat.succ_pos _), by simp [weight]⟩
  have hstep : weight a (k + 1) * ((k : ℝ) + 1) = a * weight a k := by
    dsimp only [weight]; rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  have hB : 0 ≤ B k := div_nonneg (hw k) (hZ k).le
  have hd : 0 < (k : ℝ) + 1 + a * B k := by positivity
  change weight a (k + 1) / total a (k + 1) = _
  rw [show total a (k + 1) = total a k + weight a (k + 1) from sum_range_succ ..]
  exact ratio_update (hZ k) (hw (k + 1)) hd hstep

private lemma erlang_connected {c : ℕ} {Q : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ}
    (hu : ∀ k : Fin c, 0 < Q k.castSucc k.succ) (hd : ∀ k : Fin c, 0 < Q k.succ k.castSucc) :
    Q.IsIndecomposable := by
  rw [isIndecomposable_iff_reflTransGen]; intro i j
  apply reflTransGen_of_succ
  · intro n hn
    cases n using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last _)) hn.2)
    | cast k => simpa only [Fin.orderSucc_castSucc] using (hu k).ne'
  · intro n hn
    cases n using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last _)) hn.2)
    | cast k => simpa only [Fin.orderSucc_castSucc] using (hd k).ne'

-- The existing generator criterion uses all real times. Invariance at nonnegative times
-- suffices, since a negative-time matrix is the inverse of a positive-time one.
private lemma generator_balance_of_invariant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {p : ι → ℝ} (h : ∀ t : ℝ, 0 ≤ t → p ᵥ* ctmcTransition Q t = p) :
    p ᵥ* Q = 0 := by
  apply (vecMul_eq_zero_iff_forall_vecMul_ctmcTransition p Q).mpr; intro t
  by_cases ht : 0 ≤ t
  · exact h _ ht
  · calc p ᵥ* ctmcTransition Q t = (p ᵥ* ctmcTransition Q (-t)) ᵥ* ctmcTransition Q t := by
           rw [h (-t) (neg_nonneg.mpr (le_of_not_ge ht))]
         _ = p := by rw [vecMul_vecMul, ← ctmcTransition_add, neg_add_cancel, ctmcTransition_zero,
                      vecMul_one]

/-- **Stationarity and the Erlang-B recursion.**
Consider a loss chain of capacity $c\ge0$, with arrival rate $\lambda\ge0$ below capacity
and departure rate $n\mu$ in state $n$, where $\mu>0$. For $a=\lambda/\mu$, the probability
vector $\pi_n=(a^n/n!)/\sum_{j=0}^c a^j/j!$ is in detailed balance with its rate matrix $Q$
and satisfies $\pi e^{tQ}=\pi$ for $t\ge0$. For positive arrival rate the chain is irreducible
and this stationary probability is unique. The full-state mass $B(c,a)=\pi_c$ has $B(0,a)=1$
and $B(k+1,a)=a B(k,a)/(k+1+aB(k,a))$; at zero load it vanishes for every positive capacity.

Source: I. Adan and J. Resing, *Queueing Systems* (2015),
[§11.2, Example 11.2.1 and (11.2); §11.3, (11.3), pp. 115–116](https://www.win.tue.nl/~iadan/queueing.pdf#page=115).
The source gives the equilibrium masses and recursion; the semigroup identity, uniqueness for
positive arrival rate and zero-load case are not stated in the source and are proved here. -/
theorem erlang_loss_stationarity (c : ℕ) {arrival service : ℝ} (ha : 0 ≤ arrival)
    (hs : 0 < service) {Q : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ} (hQ : IsRateMatrix Q)
    (hup : ∀ k : Fin c, Q k.castSucc k.succ = arrival)
    (hdown : ∀ k : Fin c, Q k.succ k.castSucc = (k.succ.val : ℝ) * service)
    (hband : ∀ i j, i ≠ j → i.val + 1 ≠ j.val → j.val + 1 ≠ i.val → Q i j = 0) :
    let a := arrival / service
    let w := fun n : ℕ ↦ a ^ n / n.factorial
    let Z := fun k : ℕ ↦ ∑ j ∈ range (k + 1), w j
    let π := fun i : Fin (c + 1) ↦ w i / Z c
    let B := fun k : ℕ ↦ w k / Z k
    (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ IsDetailedBalance π Q ∧
      (∀ t : ℝ, 0 ≤ t → π ᵥ* ctmcTransition Q t = π) ∧
      (0 < arrival → Q.IsIndecomposable ∧ ∀ p : Fin (c + 1) → ℝ,
        (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ t : ℝ, 0 ≤ t → p ᵥ* ctmcTransition Q t = p) → p = π) ∧
      π (Fin.last c) = B c ∧ B 0 = 1 ∧
      (∀ k : ℕ, B (k + 1) = a * B k / (k + 1 + a * B k)) ∧ (a = 0 → ∀ k : ℕ, B (k + 1) = 0) := by
  intro a w Z π B
  have hd (k : Fin c) : 0 < Q k.succ k.castSucc := by
    rw [hdown, Fin.val_succ, Nat.cast_succ]; positivity
  let p := fun i ↦ finiteBirthDeathWeight Q i / ∑ j, finiteBirthDeathWeight Q j
  obtain ⟨hbal, hstat, huniq, _⟩ := finite_birth_death_stationary_law hQ hband hd
  obtain ⟨hp0, hp1, _⟩ := (huniq p).mpr rfl
  have hπ : p = π := by
    by_cases hc : 1 ≤ c
    · have hadj (k : Fin c) : arrival * p k.castSucc = (k.succ.val : ℝ) * service * p k.succ := by
        have h : p k.castSucc * Q k.castSucc k.succ = p k.succ * Q k.succ k.castSucc :=
          hbal k.castSucc k.succ
        rw [hup, hdown] at h
        simpa only [mul_comm (p _) _] using h
      have h := (erlang_loss_balance_iff c hc ha hs p).mp ⟨hp0, hp1, hadj⟩
      funext i; exact (h i).trans (congrArg (fun z ↦ w i / z) (Fin.sum_univ_eq_sum_range w _))
    · obtain rfl : c = 0 := by omega
      funext i
      have hi : i = 0 := Fin.ext (by simp)
      subst i
      have hp : p 0 = 1 := by
        rw [Fin.sum_univ_castSucc] at hp1
        simpa using hp1
      simpa [π, w, Z] using hp
  refine ⟨hπ ▸ hp0, hπ ▸ hp1, hπ ▸ hbal, fun t _ ↦ hπ ▸ hstat t, ?_, rfl, by simp [B, w, Z],
    erlang_recursion (div_nonneg ha hs.le), ?_⟩
  · intro hp
    refine ⟨erlang_connected (fun k ↦ (hup k).symm ▸ hp) hd, ?_⟩
    intro ν hn hsum hν
    exact ((huniq ν).mp ⟨hn, hsum, generator_balance_of_invariant hν⟩).trans hπ
  · intro h k; simp [B, w, h]

end ProbabilityTheory
