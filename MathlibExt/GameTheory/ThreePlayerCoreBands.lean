/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! # Signed least-core tolerance in a three-player game -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ThreePlayerCoreBands

open Finset

/-- **Three-player proper-coalition tests.** Singleton $i$ has worth $s_i$ and the pair
not containing $i$ has worth $p_i$. The grand coalition has worth $G$. A transferable
allocation of total $G$ permits excess at most $e$ if each singleton and each pair gets
at least its worth minus $e$. Payoffs and tolerance are real; there is no separate
individual-rationality constraint. Negative optimal tolerance is meaningful here.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, gives efficiency and coalitional
stability. This signed proper-coalition convention is defined here. -/
def Fits (s p : Fin 3 → ℝ) (G e : ℝ) (x : Fin 3 → ℝ) :=
  (∑ i, x i) = G ∧ ∀ i, s i - e ≤ x i ∧ p i - e ≤ G - x i

private theorem fill {I : Type*} [Fintype I] (l u : I → ℝ) (G : ℝ) (ord : ∀ i, l i ≤ u i)
    (low : (∑ i, l i) ≤ G) (high : G ≤ ∑ i, u i) :
    ∃ x : I → ℝ, (∑ i, x i) = G ∧ ∀ i, x i ∈ Set.Icc (l i) (u i) := by
  let L := ∑ i, l i; let U := ∑ i, u i; change L ≤ G at low; change G ≤ U at high
  by_cases eq : L=U
  · exact ⟨l, le_antisymm low (by linarith), fun i => ⟨le_rfl, ord i⟩⟩
  · have pos : 0 < U - L := sub_pos.mpr ((low.trans high).lt_of_ne eq)
    let t := (G - L) / (U - L); have nt : 0 ≤ t := div_nonneg (sub_nonneg.mpr low) pos.le
    have cap : t ≤ 1 := (div_le_one pos).2 (by linarith)
    refine ⟨fun i => l i + t * (u i - l i), ?_, ?_⟩
    · rw [sum_add_distrib,← mul_sum, sum_sub_distrib]; change L + t * (U - L)=G
      dsimp only [t]; rw [div_mul_cancel₀ _ pos.ne']; ring
    · intro i; have nn := sub_nonneg.mpr (ord i)
      exact ⟨by linarith [mul_nonneg nt nn], by nlinarith [mul_nonneg (sub_nonneg.mpr cap) nn]⟩

/-- **Exact signed least-core radius.** The least feasible $e$ is the largest of the
three numbers $(s_i+p_i-G)/2$ and the two numbers $(\sum s_i-G)/3$ and $(\sum p_i-2G)/3$.
Every larger tolerance is also feasible. This formula treats all three pairs individually;
it does not assume that worth depends only on coalition size.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Chapter 12 Notes, p. 213, describes minimizing
the largest excess. The three-player formula is proved here. -/
theorem radius (s p : Fin 3 → ℝ) (G e : ℝ) :
    let r := max (univ.sup' univ_nonempty (fun i => (s i + p i - G) / 2))
      (max (((∑ i, s i) - G) / 3) (((∑ i, p i) - 2 * G) / 3))
    ((∃ x, Fits s p G e x) ↔ r ≤ e) ∧ IsLeast {t | ∃ x, Fits s p G t x} r := by
  intro r
  have test (t : ℝ) : (∃ x, Fits s p G t x) ↔ r ≤ t := by
    dsimp only [r]; rw [max_le_iff, max_le_iff, sup'_le_iff]; simp only [mem_univ, true_implies]
    constructor
    · rintro ⟨x, m, h⟩; have a := sum_le_sum (s := univ) (fun i _ => (h i).1)
      have b := sum_le_sum (s := univ) (fun i _ => (h i).2)
      simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at a b
      norm_num at a b
      exact ⟨fun i => by linarith [(h i).1, (h i).2], by linarith, by linarith⟩
    · rintro ⟨ht, lo, hi⟩
      obtain ⟨x, m, h⟩ := fill (fun i => s i - t) (fun i => G + t - p i) G
        (fun i => by linarith [ht i])
        (by simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num; linarith)
        (by simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            norm_num; linarith)
      exact ⟨x, m, fun i => ⟨(h i).1, by linarith [(h i).2]⟩⟩
  exact ⟨test e,⟨(test r).2 le_rfl, fun t h => (test t).1 h⟩⟩

/-- **All attainable allocations to one player.** At any feasible tolerance set
$L_i=s_i-e$, $U_i=G+e-p_i$. Given player $i$, its possible payoffs form the closed interval
from $\max(L_i,G-\sum_{j≠i}U_j)$ to $\min(U_i,G-\sum_{j≠i}L_j)$. Each point in this interval
extends to one efficient allocation satisfying all six coalitional inequalities.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, defines core allocations.
The prescribed-coordinate projection is proved here. -/
theorem projection (s p : Fin 3 → ℝ) (G e : ℝ) (i : Fin 3) (z : ℝ)
    (feasible : ∃ x, Fits s p G e x) :
    let L := fun j => s j - e; let U := fun j => G + e - p j
    (∃ x, Fits s p G e x ∧ x i=z) ↔ z ∈ Set.Icc (max (L i) (G-∑ j ∈ univ.erase i, U j))
      (min (U i) (G-∑ j ∈ univ.erase i, L j)) := by
  intro L U
  have sched (x) : Fits s p G e x ↔ (∑ j, x j)=G ∧ ∀ j, x j ∈ Set.Icc (L j) (U j) := by
    dsimp [Fits, L, U]; constructor <;>
      rintro ⟨m, h⟩ <;> refine ⟨m, fun j => ⟨(h j).1, ?_⟩⟩ <;> linarith [(h j).2]
  obtain ⟨old, h⟩ := feasible; have ord (j) := ((sched old).1 h).2 j
  have repl (v : Fin 3 → ℝ) : (∑ j, Function.update v i z j) = (∑ j ∈ univ.erase i, v j) + z := by
    rw [← sum_erase_add univ _ (mem_univ i), Function.update_self]; congr 1
    apply sum_congr rfl; intro j hj; exact Function.update_of_ne (ne_of_mem_erase hj) ..
  constructor
  · rintro ⟨x, h, rfl⟩; obtain ⟨m, cap⟩ := (sched x).1 h
    have lo := sum_le_sum (s := univ.erase i) fun j _ => (cap j).1
    have hi := sum_le_sum (s := univ.erase i) fun j _ => (cap j).2
    have a := sum_erase_add univ x (mem_univ i)
    exact ⟨max_le (cap i).1 (by linarith), le_min (cap i).2 (by linarith)⟩
  · rintro ⟨lo, hi⟩; obtain ⟨li, lm⟩ := max_le_iff.mp lo; obtain ⟨ui, um⟩ := le_min_iff.mp hi
    obtain ⟨x, m, cap⟩ := fill (Function.update L i z) (Function.update U i z) G (by
      intro j; by_cases eq : j=i <;> simp [eq, (ord j).1.trans (ord j).2])
      (by rw [repl]; linarith) (by rw [repl]; linarith)
    have X := cap i; simp only [Function.update_self] at X; have eq := le_antisymm X.2 X.1
    refine ⟨x, (sched x).2 ⟨m, ?_⟩, eq⟩; intro j; by_cases q : j=i
    · subst j; rw [eq]; exact ⟨li, ui⟩
    · simpa [Function.update_of_ne q] using cap j

end MathlibExt.GameTheory.ThreePlayerCoreBands
