/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Calibrating noisy joint neighborhood losses under a vertex merge

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite neighborhoods and vertex expansion, pp. 81–82. Vadhan counts the distinct
neighbors of left sets. The common-merge experiment, reserved vertices and calibration are derived
here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PaddedNeighborhoodComergeAudit
open Finset
variable {I : Type*} [DecidableEq I]

/-- **Noisy flag for a simultaneous loss in two neighborhoods.** Of $D$ possible
ordered pairs of distinct right vertices, a common neighborhood of size $c$ contains
$c(c-1)$ such pairs. The readout floor and gain are the same at every padding level.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite neighborhoods and vertex expansion, pp. 81–82. Vadhan measures distinct
bipartite neighbors. The faulty common-merge experiment is defined here. -/
noncomputable def flag (D c floor gain : ℝ) := floor+gain*c*(c-1)/D

/-- **A merge shrinks a neighborhood exactly when it contains both endpoints.**
Identify two distinct right vertices by replacing the second with the first. The first
need not already be in the neighborhood. Removing a present vertex without losing a neighbor
is possible only when its new name was unused before the merge.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite neighborhoods and vertex expansion, pp. 81–82. Vadhan counts distinct
neighbors. The effect of a single right-vertex identification is proved here. -/
theorem mergeLoss (S : Finset I) (x y : I) (ne : x ≠ y) :
    let merged := if y∈S then insert x (S.erase y) else S
    merged.card+(if x∈S ∧ y∈S then 1 else 0)=S.card := by
  intro merged; by_cases hy : y∈S
  · have count := card_erase_of_mem hy; have pos := card_pos.mpr ⟨y,hy⟩
    dsimp only [merged]; rw [ite_eq_left hy]; by_cases hx : x∈S
    · rw [insert_eq_of_mem (mem_erase.mpr ⟨ne,hx⟩),ite_eq_left ⟨hx,hy⟩]; omega
    · rw [card_insert_of_notMem (by simp [hx]),ite_eq_right (fun h ↦ hx h.1)]; omega
  · simp [merged,hy]

/-- **Two reserved vertices separate hidden overlap from both detector levels.**
Take two finite neighborhoods and two distinct reserved sites outside their intersection.
Keep the population of ordered candidate pairs fixed and positive across all experiments.
A pair is flagged when identifying its endpoints reduces both neighborhood sizes; there
are three settings, with zero, one or both reserves inserted into each neighborhood.
For a common positive gain, the second difference identifies that gain. The first difference
then gives the overlap even when zero, and the baseline gives the floor. Unpadded readings
at overlaps zero and one are always identical.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, bipartite neighborhoods and vertex expansion, pp. 81–82. Vadhan defines bipartite
neighborhood expansion. The three padded common-merge readings and the calibration formulas are
proved here. -/
theorem calibrate (A B : Finset I) (u v : I) (ne : u ≠ v) (ua : u ∉ A ∩ B)
    (va : v ∉ A ∩ B) (D f g : ℝ) (den : 0 < D) (pos : 0 < g) :
    let K := A∩B; let K₁ := insert u A ∩ insert u B
    let K₂ := insert v (insert u A) ∩ insert v (insert u B)
    let c := (K.card:ℝ); let h := fun S : Finset I ↦ flag D S.card f g
    let x := h K; let y := h K₁; let z := h K₂
    let G := D*(z-2*y+x)/2; let C := D*(y-x)/(2*G)
    (∀ S : Finset I,(∑ i ∈ S, ((S.erase i).card:ℝ))=(S.card:ℝ)*(S.card-1:ℝ)) ∧
      G=g ∧ C=c ∧ x-G*C*(C-1)/D=f ∧ flag D 0 f g=flag D 1 f g := by
  intro K K₁ K₂ c h x y z G C
  have k₁ : K₁=insert u K := by ext i; simp [K₁,K]; tauto
  have k₂ : K₂=insert v K₁ := by ext i; simp [K₂,K₁]; tauto
  have hu : u∉K := ua
  have hv : v∉K₁ := by rw [k₁]; simp [Ne.symm ne,show v∉K from va]
  have s₁ : (K₁.card:ℝ)=c+1 := by rw [k₁,card_insert_of_notMem hu,Nat.cast_add,Nat.cast_one]
  have s₂ : (K₂.card:ℝ)=c+2 := by
    rw [k₂,card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one,s₁]; ring
  have X : x=flag D c f g := rfl
  have Y : y=flag D (c+1) f g := by dsimp only [y,h]; rw [s₁]
  have Z : z=flag D (c+2) f g := by dsimp only [z,h]; rw [s₂]
  have gain : G=g := by dsimp only [G]; rw [X,Y,Z]; dsimp [flag]; field_simp [den.ne']; ring
  have count : C=c := by
    dsimp only [C]; rw [gain,Y,X]; dsimp [flag]; field_simp [den.ne',pos.ne']; ring
  refine ⟨?_,gain,count,?_,by simp [flag]⟩
  · intro S; have term i (hi : i∈S) : ((S.erase i).card:ℝ)=(S.card:ℝ)-1 := by
      rw [card_erase_of_mem hi,Nat.cast_sub (card_pos.mpr ⟨i,hi⟩),Nat.cast_one]
    rw [sum_congr rfl term,sum_const,nsmul_eq_mul]
  · rw [gain,count,X]; dsimp [flag]; ring

end MathlibExt.Combinatorics.PaddedNeighborhoodComergeAudit
