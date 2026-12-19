/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# First common destination time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed walks and transition matrices, pp. 35–36. Vadhan defines the transition matrix
and studies access to vertices. The first common-column time for positive holding is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.FirstCommonColumnClock
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Weight of an exact-length walk.** Multiply nonnegative transition weights
along every path of the given length and add the weights ending at the target vertex.
For stochastic rows this is the transition probability at the given time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed walks and transition matrices, pp. 35–36. Vadhan defines finite transition
matrices and uses their powers. This recurrence is the entrywise walk calculation. -/
noncomputable def weight (P : I → I → ℝ) : ℕ → I → I → ℝ
  | 0,i,j => if i=j then 1 else 0
  | n+1,i,j => ∑ k,P i k*weight P n k j

/-- **Arrival within a step budget.** Two vertices agree at budget zero. Each extra
unit either leaves the previous budget unused or prepends a positive transition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed walks and transition matrices, pp. 35–36. Vadhan considers access to a vertex by
a finite walk. This predicate concerns possible paths, not the median hitting time. -/
def arrives (P : I → I → ℝ) : ℕ → I → I → Prop
  | 0,i,j => i=j
  | n+1,i,j => arrives P n i j ∨ ∃ k,0<P i k ∧ arrives P n k j

/-- **Shortest positive arrival time.** On a finite graph take the least budget that admits a
path between the given vertices. Use zero for an unreachable target as a default only;
the radius formula is used only for vertices reachable from every start.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed walks and transition matrices, pp. 35–36. Vadhan describes finite graph walks.
This distance counts steps. -/
noncomputable def distance (P : I → I → ℝ) (i j : I) : ℕ := by
  classical
  exact if h : ∃ n,arrives P n i j then Nat.find h else 0

/-- **Minimax clock for the first positive column.** In a finite walk
with nonnegative weights and positive holding weight at every vertex, a column first
becomes positive in all rows at the maximum of the shortest arrival times to its
vertex. A common column ever exists exactly when some vertex is reachable from every
start. The first time among all common columns is attained by one of these vertices
and is no greater than the worst-start distance to any other common destination.
Stochastic normalization is unnecessary for these support statements.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, directed walks and transition matrices, pp. 35–36. Vadhan studies transition powers of
finite graph walks. The positive-column clock and its minimax characterization are proved here.
-/
theorem clock (P : I → I → ℝ) (nn : ∀ i j, 0 ≤ P i j) (loop : ∀ i, 0 < P i i) :
    let good := fun j ↦ ∀ i,∃ n,arrives P n i j
    let radius := fun j ↦ univ.sup (fun i ↦ distance P i j)
    (∀ n i j,0<weight P n i j ↔ arrives P n i j) ∧
      (∀ j,good j → ∀ n,(∀ i,0<weight P n i j) ↔ radius j ≤ n) ∧
      ((∃ n j,∀ i,0<weight P n i j) ↔ ∃ j,good j) ∧ ((∃ j,good j) →
        ∃ j,good j ∧ IsLeast {n | ∃ b,∀ i,0<weight P n i b} (radius j) ∧
          ∀ b,good b → radius j ≤ radius b) := by
  classical
  intro good radius
  have non n i j : 0 ≤ weight P n i j := by
    induction n generalizing i with
    | zero => simp [weight]; split_ifs <;> norm_num
    | succ n ih => exact sum_nonneg fun k _ ↦ mul_nonneg (nn ..) (ih k)
  have support n i j : 0<weight P n i j ↔ arrives P n i j := by
    induction n generalizing i with
    | zero => simp [weight,arrives]; split_ifs <;> simp_all
    | succ n ih =>
      change 0<(∑ k,P i k*weight P n k j) ↔ _
      rw [sum_pos_iff_of_nonneg (fun k _ ↦ mul_nonneg (nn ..) (non ..))]
      constructor
      · rintro ⟨k,_,pos⟩; right
        exact ⟨k,pos_of_mul_pos_left pos (non ..), (ih k).mp (pos_of_mul_pos_right pos (nn ..))⟩
      · intro h; rcases h with h|⟨k,edge,h⟩
        · exact ⟨i,mem_univ _,mul_pos (loop i) ((ih i).mpr h)⟩
        · exact ⟨k,mem_univ _,mul_pos edge ((ih k).mpr h)⟩
  have mono i j {a b} (le : a≤b) (h : arrives P a i j) : arrives P b i j := by
    induction le with | refl => exact h | step _ ih => exact Or.inl ih
  have column j (g : good j) n : (∀ i,0<weight P n i j) ↔ radius j ≤ n := by
    have dist i : distance P i j=Nat.find (g i) := by classical simp [distance,g i]
    constructor
    · intro all; apply Finset.sup_le; intro i _
      rw [dist]; exact Nat.find_min' (g i) ((support ..).mp (all i))
    · intro h i; apply (support ..).mpr
      have le := (Finset.le_sup (f := fun a ↦ distance P a j) (mem_univ i)).trans h
      rw [dist] at le; exact mono i j le (Nat.find_spec (g i))
  have equiv : (∃ n j,∀ i,0<weight P n i j) ↔ ∃ j,good j := by
    constructor
    · rintro ⟨n,j,h⟩; exact ⟨j,fun i ↦ ⟨n,(support ..).mp (h i)⟩⟩
    · rintro ⟨j,g⟩; exact ⟨_,j,(column j g _).mpr le_rfl⟩
  refine ⟨support,column,equiv,?_⟩; intro existsG; let e := equiv.mpr existsG
  obtain ⟨j,col⟩ := Nat.find_spec e
  have g : good j := fun i ↦ ⟨_,(support ..).mp (col i)⟩
  have eq : radius j=Nat.find e := le_antisymm ((column j g _).mp col)
    (Nat.find_min' e ⟨j,(column j g _).mpr le_rfl⟩)
  refine ⟨j,g,⟨⟨j,(column j g _).mpr le_rfl⟩,?_⟩,?_⟩
  · intro n h; rw [eq]; exact Nat.find_min' e h
  · intro b hb; rw [eq]; exact Nat.find_min' e ⟨b,(column b hb _).mpr le_rfl⟩

end MathlibExt.Probability.FirstCommonColumnClock
