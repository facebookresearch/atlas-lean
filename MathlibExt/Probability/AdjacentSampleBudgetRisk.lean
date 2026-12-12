/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Adjacent sample sizes at a mean budget

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance calculation, pp.
68–69. Vadhan analyzes fixed numbers of samples. The random-budget optimization here assumes the
conditional variance law and records the full penalty for sampling outside the two adjacent sizes.
-/

@[expose] public section
namespace MathlibExt.Probability.AdjacentSampleBudgetRisk
open Finset

/-- **Line through two adjacent reciprocal sample sizes.** At sizes $k$ and $k+1$
this line has values $1/k$ and $1/(k+1)$. For positive integral $k$, no integer lies
strictly between its contact points. This fact, not just continuous convexity, determines
the optimal randomization at a fractional budget.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance calculation, pp.
68–69. Vadhan estimates a mean with a fixed sample count. Here expected sample count is
prescribed instead, and the line compares feasible positive integer budgets. -/
noncomputable def line (k : ℕ) (x : ℝ) := (2*k+1-x)/((k:ℝ)*(k+1))

/-- **Exact price of a dispersed independent budget.** Let a positive sample count
be drawn from a finite law before any observations are seen. Suppose conditional mean
squared error is $v/N$ (as for an iid mean of variance $v$). If the expected count is
between the adjacent positive integers $k,k+1$, a lottery on just those sizes attains the
stated risk. The excess for any other budget has a nonnegative summand at each count and,
when $v$ is positive, vanishes exactly when only the two adjacent sizes receive mass.
No assertion is made for stopping based on observed values.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23 and Algorithm 2.24, p. 24; §3.5.4, variance calculation, pp.
68–69. The source gives fixed-budget second-moment calculations. The supporting line, exact
excess and equality condition are derived here for independent budget randomization. -/
theorem optimal {S : Type*} [Fintype S] (w : S → ℝ) (h : S → ℕ) (pw : ∀ s, 0 ≤ w s)
    (norm : ∑ s, w s = 1) (positive : ∀ s, 0 < h s) (k : ℕ) (hk : 0 < k) (v : ℝ) (hv : 0 < v)
    (θ : ℝ) (unit : θ ∈ Set.Icc (0 : ℝ) 1) (mean : (∑ s, w s * h s) = k + θ) :
    let risk := ∑ s,w s*(v/(h s:ℝ)); let best := (1-θ)*(v/k)+θ*(v/((k:ℝ)+1))
    let gap := fun n : ℕ ↦ ((n:ℝ)-k)*((n:ℝ)-k-1)/((n:ℝ)*k*(k+1))
    (1-θ ≥ 0 ∧ 0 ≤ θ ∧ (1-θ)*k+θ*(k+1)=k+θ) ∧
      risk-best=v*(∑ s,w s*gap (h s)) ∧ best ≤ risk ∧
      (risk=best ↔ ∀ s,0 < w s → h s=k ∨ h s=k+1) := by
  intro risk best gap
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have scalar (n : ℕ) (hn : 0<n) : 1/(n:ℝ)-line k n=gap n := by
    have np : (0:ℝ)<n := by exact_mod_cast hn
    dsimp [line,gap]; field_simp; ring
  have sign n (hn : 0<n) : 0 ≤ gap n ∧ (gap n=0 ↔ n=k ∨ n=k+1) := by
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have den : (0:ℝ)<n*k*((k:ℝ)+1) := by positivity
    have num : 0 ≤ ((n:ℝ)-k)*((n:ℝ)-k-1) := by
      by_cases le : n ≤ k
      · have l : (n:ℝ) ≤ k := by exact_mod_cast le
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have l : (k:ℝ)+1 ≤ n := by exact_mod_cast (by omega : k+1 ≤ n)
        exact mul_nonneg (by linarith) (by linarith)
    refine ⟨div_nonneg num den.le,?_⟩; dsimp [gap]; rw [div_eq_zero_iff,mul_eq_zero]
    constructor
    · rintro ((z|z)|z)
      · left; exact_mod_cast sub_eq_zero.mp z
      · right; exact_mod_cast (show (n:ℝ)=k+1 by linarith)
      · exact (den.ne' z).elim
    · rintro (rfl|rfl) <;> simp
  have average : (∑ s,w s*line k (h s))=line k (k+θ) := by
    unfold line; simp only [← mul_div_assoc,mul_sub,← sum_div,sum_sub_distrib,← sum_mul,mean,norm]
    ring
  have val : v*line k (k+θ)=best := by dsimp [line,best]; field_simp; ring
  have id : risk-best=v*(∑ s,w s*gap (h s)) := by
    dsimp only [risk]; rw [← val,← average,mul_sum,mul_sum,← sum_sub_distrib]; apply sum_congr rfl
    intro s _; rw [← scalar _ (positive s)]; ring
  have non s := mul_nonneg (pw s) (sign _ (positive s)).1
  have bnd : 0 ≤ v*∑ s,w s*gap (h s) := mul_nonneg hv.le (sum_nonneg (fun s _ ↦ non s))
  refine ⟨⟨by linarith [unit.2],unit.1,by ring⟩,id,by linarith,⟨?_,?_⟩⟩
  · intro eq s pos; rw [eq,sub_self] at id; have z := (mul_eq_zero.mp id.symm).resolve_left hv.ne'
    have hs := (sum_eq_zero_iff_of_nonneg (fun s _ ↦ non s)).mp z s (mem_univ _)
    exact (sign _ (positive s)).2.mp ((mul_eq_zero.mp hs).resolve_left pos.ne')
  · intro supp; have z s : w s*gap (h s)=0 := by
      by_cases e : w s=0; · simp [e]
      rw [(sign _ (positive s)).2.mpr (supp _ (lt_of_le_of_ne (pw s) (Ne.symm e))),mul_zero]
    simp_rw [z,sum_const_zero,mul_zero] at id; linarith

end MathlibExt.Probability.AdjacentSampleBudgetRisk
