/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-! # A support-size barrier for coordinated alternative strategies -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DiverseEntrantBarrier
open Finset

/-- **Payoff advantage of a heterogeneous group of alternative strategies.** In a
symmetric random-matching game the resident earns zero against every strategy, and
each alternative earns zero against the resident. Two independent alternative draws
of distinct labels each earn one; equal labels each earn $3/2-n$, with $n$ available
alternative labels. A fraction $e$ of opponents use the entrant mixture $p$. The
double average below is the entrant payoff minus the resident payoff.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.1.1, p. 139, compares a resident
with pure alternative strategies. The diversity-dependent game is defined here. -/
def advantage {n : ℕ} (e : ℝ) (p : Fin n → ℝ) :=
  e*∑ i, p i * (∑ j, p j * (if i=j then 3 / 2 - (n : ℝ) else 1))

/-- **Every proper subcollection can fail although the full mixture gains at any entry share.**
Take $n≥3$ alternatives and any positive entrant fraction $e≤1$. For every probability
mixture omitting even one label, the entrant earns strictly less than the resident.
Yet a uniform mixture of all $n$ labels earns exactly $e/(2n)$ above the resident.
In particular no smaller support can profit, and an entrant with the full support
can profit even when the entering fraction is arbitrarily small. The claim concerns
the mixture's average payoff, not profitable deviations by each constituent separately.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.1.1, p. 139, tests resident
stability. The arbitrarily large minimum support for a profitable mixture is proved here. -/
theorem barrier (n : ℕ) (many : 3 ≤ n) (e : ℝ) (share : e ∈ Set.Ioc 0 1) :
    (∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i)=1 → (∃ i, p i=0) → advantage e p<0) ∧
      advantage e (fun _ : Fin n => 1 / (n : ℝ))=e / (2 * n) ∧ 0<e / (2 * n) := by
  classical
  have np : 0<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have form (p : Fin n → ℝ) (mass : (∑ i, p i)=1) :
      advantage e p=e * (1 - ((n : ℝ) - 1 / 2)*∑ i, p i ^ 2) := by
    have row i : (∑ j, p j * (if i=j then 3 / 2 - (n : ℝ) else 1))=1 - ((n : ℝ) - 1 / 2) * p i := by
      calc
        _ = ∑ j, (p j - (if j=i then ((n : ℝ) - 1 / 2) * p i else 0)) := by
          apply sum_congr rfl; intro j _; by_cases eq : i=j
          · subst j; simp; ring
          · simp [eq, Ne.symm eq]
        _ = _ := by rw [sum_sub_distrib, mass]; simp
    dsimp [advantage]; simp_rw [row]; congr 1
    calc
      _ = ∑ i, (p i - ((n : ℝ) - 1 / 2) * p i ^ 2) := by apply sum_congr rfl; intro i _; ring
      _ = _ := by rw [sum_sub_distrib, mass,← mul_sum]
  refine ⟨?_, ?_, div_pos share.1 (by positivity)⟩
  · rintro p _ mass ⟨i, zero⟩; rw [form _ mass]; apply mul_neg_of_pos_of_neg share.1
    let S := (univ : Finset (Fin n)).erase i
    have mS : (∑ j ∈ S, p j)=1 := by
      dsimp [S]; rw [sum_erase_eq_sub (mem_univ i), mass, zero]; ring
    have vS : (∑ j ∈ S, p j ^ 2)=∑ j, p j ^ 2 := by
      dsimp [S]; rw [sum_erase_eq_sub (mem_univ i), zero]; ring
    have count : (S.card : ℝ)=(n : ℝ) - 1 := by
      dsimp [S]
      rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, Nat.cast_sub (by omega)]
      norm_num
    have cs := sq_sum_le_card_mul_sum_sq (s := S) (f := p)
    rw [mS, vS, count, one_pow] at cs
    have pos : 0<∑ j, p j ^ 2 := by
      by_contra! le; nlinarith only [cs, mul_nonpos_of_nonneg_of_nonpos
        (show 0≤(n : ℝ) - 1 by apply sub_nonneg.mpr; exact_mod_cast (show 1≤n by omega)) le]
    linarith only [cs, pos]
  · have norm : (∑ _ : Fin n, 1 / (n : ℝ))=1 := by simp [np.ne']
    rw [form _ norm]; simp; field_simp; ring

end MathlibExt.GameTheory.DiverseEntrantBarrier
