/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Matchup masses behind final-round tournament winner reports -/

@[expose] public section
namespace FinalMargins
open Finset

/-- **A final report keeps the winning entrant but not the opponent in the final match.**
The joint finalist mass in a cell is split into the left entrant's winning mass and
the remainder for the right entrant. Independent subbrackets give product joint mass.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies finite random
choices. This censored match report is local. Defined here. -/
def report {I J : Type*} [Fintype I] [Fintype J] (q p : I → J → ℚ) :=
  (fun i => ∑ j,p i j,fun j => ∑ i,(q i j-p i j))

private theorem remaining {K : Type*} [Fintype K] (z : K → ℚ) k
        (sum : ∑ j, z j = 0) (rest : ∀ j, j ≠ k → z j = 0) : z k = 0 := by
      classical
      rwa [sum_eq_single k (fun j _ ne => rest j ne) (fun m => (m (mem_univ k)).elim)] at sum

/-- **Winner frequencies determine all matchup margins but leave a four-cell interior ambiguity.**
For finitely many left and right entrants with known finalist masses, all entries outside one
selected row and one selected
column, together with the report, specify the missing cross uniquely. Conversely an
interior table can be perturbed on any two distinct rows and columns with no change
to the report or any other matchup. Singleton sides leave no ambiguity. For positive
joint masses, division by each cell mass gives the conditional left-win probabilities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, finite random computations, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite random
computations. The reconstruction and transfer are local. Proved here. -/
theorem fibers {I J : Type*} [Fintype I] [Fintype J] (q p : I → J → ℚ) (a : I) (b : J) :
    (∀ v,report q p=report q v ↔ (∀ i,∑ j,(p i j-v i j)=0) ∧ (∀ j,∑ i,(p i j-v i j)=0)) ∧
      (∀ v,report q p=report q v → (∀ i j,i≠a → j≠b → p i j=v i j) → p=v) ∧
      ∀ c d,c≠a → d≠b → (∀ i j,0<p i j ∧ p i j<q i j) →
        ∃ v,report q p=report q v ∧ p a b<v a b ∧ (∀ i j,0<v i j ∧ v i j<q i j) ∧
          ∀ i j,(i≠a ∧ i≠c) ∨ (j≠b ∧ j≠d) → v i j=p i j := by
  classical
  have margins v : report q p=report q v ↔
      (∀ i,∑ j,(p i j-v i j)=0) ∧ (∀ j,∑ i,(p i j-v i j)=0) := by
    simp only [report,Prod.mk.injEq,funext_iff,sum_sub_distrib,sub_eq_zero]; constructor <;>
      rintro ⟨l,r⟩ <;> refine ⟨l,?_⟩ <;> intro j <;> have h := r j <;> linarith
  refine ⟨margins,?_,?_⟩
  · intro v rep off; obtain ⟨row,col⟩ := (margins v).1 rep
    have line i (ne : i≠a) j : p i j=v i j := by
      by_cases e : j=b
      · subst j; exact sub_eq_zero.mp (remaining (fun k => p i k-v i k) b (row i)
          (fun k diff => sub_eq_zero.mpr (off i k ne diff)))
      exact off i j ne e
    funext i j; by_cases e : i=a
    · subst i; exact sub_eq_zero.mp (remaining (fun k => p k j-v k j) a (col j)
        (fun k ne => sub_eq_zero.mpr (line k ne j)))
    · exact line i e j
  · intro c d ca db interior
    let slack := fun i j => min (p i j) (q i j-p i j)
    let e := min (min (slack a b) (slack a d)) (min (slack c b) (slack c d))/2
    have pos i j : 0<slack i j := lt_min (interior ..).1 (sub_pos.mpr (interior ..).2)
    have ep : 0<e :=
      div_pos (lt_min (lt_min (pos ..) (pos ..)) (lt_min (pos ..) (pos ..))) (by decide)
    let row := fun i => (if i=a then (1:ℚ) else 0)-(if i=c then 1 else 0)
    let col := fun j => (if j=b then (1:ℚ) else 0)-(if j=d then 1 else 0)
    have rs : ∑ i,row i=0 := by simp [row,sum_sub_distrib]
    have cs : ∑ j,col j=0 := by simp [col,sum_sub_distrib]
    let v := fun i j => p i j+e*row i*col j
    have diff i j : p i j-v i j= -(e*row i*col j) := by dsimp [v]; ring
    have unchanged i j (out : (i≠a ∧ i≠c) ∨ (j≠b ∧ j≠d)) : v i j=p i j := by
      rcases out with h|h <;> simp [v,row,col,h.1,h.2]
    refine ⟨v,(margins _).2 ⟨?_,?_⟩,by simp [v,row,col,(Ne.symm ca),(Ne.symm db),ep],?_,unchanged⟩
    · intro i; simp_rw [diff]; rw [sum_neg_distrib,←mul_sum,cs]; ring
    · intro j; simp_rw [diff]; rw [sum_neg_distrib,←sum_mul,←mul_sum,rs]; ring
    · intro i j; by_cases xi : i=a ∨ i=c <;> by_cases yj : j=b ∨ j=d
      · have posAB := pos a b; have posAD := pos a d; have posCB := pos c b; have posCD := pos c d
        have bound : e < slack i j := by
          rcases xi with rfl|rfl <;> rcases yj with rfl|rfl <;> dsimp only [e] <;> grind
        have lo : e<p i j := bound.trans_le (min_le_left ..)
        have hi : e<q i j-p i j := bound.trans_le (min_le_right ..)
        rcases xi with rfl|rfl <;> rcases yj with rfl|rfl <;>
          simp [v,row,col,ca,Ne.symm ca,db,Ne.symm db] <;> constructor <;> linarith
      all_goals rw [unchanged _ _ (by tauto)]; exact interior ..

end FinalMargins
