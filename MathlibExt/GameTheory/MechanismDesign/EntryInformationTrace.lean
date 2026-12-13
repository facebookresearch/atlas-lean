/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Pricing perfect information before project entry -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.EntryInformationTrace
open Finset

/-- **Price of observing a project's return before paying an entry fee.** On a finite
state space with real probability weights $p$ and integer returns $x$, compare entry
after seeing the state with committing at the mean $m$. At an integer fee $k$, entry
yields return less that fee, and rejection pays zero. The table subtracts the best
uninformed payoff from the expected informed payoff. Here the mean is integral too.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns payoff
comparisons. The two decision times and entry-fee experiment are specified here. -/
def premium {I : Type*} [Fintype I] (p : I → ℝ) (x : I → ℤ) (m k : ℤ) :=
  (∑ i, p i * max 0 ((x i : ℝ) - k)) - max 0 ((m : ℝ) - k)

/-- **The information-premium table identifies a nonconstant integer return law.**
Take a finite state space with nonnegative weights summing to one, integer returns
and an integer-valued expectation. Strictly less than unit mass lies at the mean.
At each integer fee, add the two neighboring premiums and subtract twice the central
premium. Exactly one fee has a negative result: the unreported expected return.
At any fee the centered difference plus one at that distinguished fee, or unchanged
elsewhere, is the probability of that return. In contrast, every constant-return
project has an identically zero table regardless of its level. Renaming states or
splitting the mass of one return between states need not be identifiable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares feasible
payoffs. Identification from the value of learning before entry is derived here. -/
theorem recover {I : Type*} [Fintype I] (p : I → ℝ) (x : I → ℤ) (m : ℤ)
    (pn : ∀ i, 0 ≤ p i) (prob : (∑ i, p i) = 1) (mean : (∑ i, p i * x i) = m)
    (spread : (∑ i, if x i = m then p i else 0) < 1) :
    let T := premium p x ⌊∑ i, p i * x i⌋
    let D := fun k : ℤ => T (k - 1) + T (k + 1) - 2 * T k
    (∀ k, D k<0 ↔ k=m) ∧
      (∀ k, (∑ i, if x i=k then p i else 0)=D k + (if k=m then 1 else 0)) ∧
      ∀ c k : ℤ, premium p (fun _ => c) c k=0 := by
  classical
  intro T D
  let call := fun a k : ℤ => max (0 : ℝ) ((a : ℝ) - k)
  have atom a k : call a (k - 1) + call a (k + 1) - 2 * call a k=if a=k then 1 else 0 := by
    dsimp [call]; push_cast; rcases lt_trichotomy a k with l|e|g
    · have le : (a : ℝ)≤(k : ℝ) - 1 := by exact_mod_cast (show a≤k - 1 by omega)
      rw [ite_eq_right l.ne]; repeat rw [max_eq_left (by linarith)]; ring
    · subst a; simp
    · have le : (k : ℝ) + 1≤a := by exact_mod_cast (show k + 1≤a by omega)
      rw [ite_eq_right g.ne']; repeat rw [max_eq_right (by linarith)]; ring
  have curv k : D k=(∑ i, if x i=k then p i else 0) - (if m=k then 1 else 0) := by
    have part i : p i * call (x i) (k - 1) + p i * call (x i) (k + 1) - 2 * (p i * call (x i) k)=
        if x i=k then p i else 0 := by
      by_cases eq : x i=k <;> have z := atom (x i) k <;> simp only [eq,↓reduceIte] at z ⊢ <;>
        linear_combination p i * z
    have sum := sum_congr (s₁ := univ) rfl (fun i _ => part i)
    simp only [sum_sub_distrib, sum_add_distrib,← mul_sum] at sum
    dsimp only [D, T]; rw [mean, Int.floor_intCast]
    change ((∑ i, p i * call (x i) (k - 1)) - call m (k - 1)) + _ - 2 * _=_
    dsimp only [premium]; dsimp only [call] at sum; have z := atom m k; dsimp only [call] at z ⊢
    linarith only [sum, z]
  refine ⟨?_, ?_, ?_⟩
  · intro k; rw [curv]; by_cases e : m=k
    · subst k; simp only [↓reduceIte, iff_true]; linarith only [spread]
    · rw [ite_eq_right e, sub_zero]; apply iff_of_false _ (Ne.symm e)
      exact not_lt.mpr (sum_nonneg (fun i _ => by split_ifs <;> first | exact pn i | exact le_rfl))
  · intro k; rw [curv]; by_cases e : m=k <;> simp [e, Ne.symm]
  · intro c k; dsimp [premium]; rw [← sum_mul, prob, one_mul, sub_self]

end MathlibExt.GameTheory.EntryInformationTrace
