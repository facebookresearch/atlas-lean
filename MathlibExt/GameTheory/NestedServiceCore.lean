/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # Coalitional deficits when the largest service requirement sets the cost -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.NestedServiceCore

open Finset

/-- **Excess charge for nested service.** Each user $i$ has a nonnegative integer service
requirement $d_i$ and a proposed real charge $x_i$, possibly negative. A coalition needs
only the largest of its requirements and pays that many cost units if it provides its own
service. The empty coalition costs zero. Its excess charge is its proposed total charge
minus this cost; a strictly positive excess means that leaving would save the coalition money.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, defines coalitional stability and
efficiency for profit games. This service-cost excess is defined here. -/
def excess {I : Type*} (d : I → ℕ) (x : I → ℝ) (S : Finset I) :=
  (∑ i ∈ S, x i) - ((S.sup d : ℕ) : ℝ)

/-- **Threshold certificate for the largest deficit.** For each service level $t$, sum the
positive proposed charges of all users requiring at most $t$, then subtract $t$. The largest
excess charge of any coalition is the largest of these scores over zero and all observed
requirements. Some coalition of positive-charge users below one such threshold attains it.
In particular, an efficient charge vector is in the cost core precisely when none of these
scores exceeds zero; with tolerance $e$, replace zero by $e$. Negative charges need no
special treatment, and the population may be empty.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, gives the all-coalitions stability
condition. The threshold reduction and exact worst excess are proved here. -/
theorem worst {I : Type*} [Fintype I] (d : I → ℕ) (x : I → ℝ) :
    let P := fun t => univ.filter (fun i => d i ≤ t ∧ 0 < x i)
    let G := fun t => (∑ i ∈ P t, x i) - (t : ℝ); let levels := insert 0 (univ.image d)
    (∀ e : ℝ, (∀ S, excess d x S ≤ e) ↔ ∀ t ∈ levels, G t ≤ e) ∧
      ∃ t ∈ levels, IsGreatest (Set.range (excess d x)) (G t) ∧ excess d x (P t) = G t := by
  classical
  intro P G levels
  have threshold (t : ℕ) : G t ≤ excess d x (P t) := by
    have le : (P t).sup d ≤ t := Finset.sup_le fun i hi => (mem_filter.mp hi).2.1
    dsimp [G, excess]; exact sub_le_sub_left (Nat.cast_le.mpr le) _
  have index (S : Finset I) : S.sup d ∈ levels := by
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp [levels]
    · obtain ⟨i, hi, eq⟩ := exists_mem_eq_sup S ne d
      exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, eq.symm⟩)
  have up (S : Finset I) : excess d x S ≤ G (S.sup d) := by
    let Q := S.filter (fun i => 0 < x i)
    have sub : Q ⊆ P (S.sup d) := by
      intro i hi; obtain ⟨mem, pos⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _, le_sup mem, pos⟩
    apply sub_le_sub_right
    calc
      _ ≤ ∑ i ∈ S, max 0 (x i) := sum_le_sum fun i _ => le_max_right ..
      _ = ∑ i ∈ Q, x i := by rw [sum_filter]; apply sum_congr rfl; intro i _; split_ifs <;> grind
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun i hi _ => (mem_filter.mp hi).2.2.le
  have cover (e : ℝ) : (∀ S, excess d x S ≤ e) ↔ ∀ t ∈ levels, G t ≤ e := by
    exact ⟨fun all t _ => (threshold t).trans (all _), fun all S => (up S).trans (all _ (index S))⟩
  obtain ⟨t, mem, top⟩ := exists_max_image levels G (Finset.insert_nonempty ..)
  have all := (cover (G t)).2 top
  have e := le_antisymm (all (P t)) (threshold t)
  refine ⟨cover, t, mem,⟨⟨P t, e⟩, ?_⟩, e⟩
  rintro _ ⟨S, rfl⟩; exact all S

end MathlibExt.GameTheory.NestedServiceCore
