/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Pairwise rectangular disagreements versus common area

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret question model, p. 163. Vadhan considers a question answered by
either secret. The rectangular disagreement model and the sharp common-area floor are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.RectangularSecretOverlapFloor
open Finset

/-- **The length on one axis shared by two rectangular disagreement regions.** Each
axis has its own lower and upper endpoint. Empty intersections have length zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret question model, p. 163. Vadhan asks for a list meeting a hidden
pair of secrets. This rectangular disagreement statistic is defined here. -/
def span {I : Type*} (L H : I → Bool → ℝ) (i j : I) (d : Bool) :=
  max 0 (min (H i d) (H j d)-max (L i d) (L j d))

/-- **Pairwise overlap at least $t$ has exact worst common area $t^2$.** In a
nonempty finite catalog in the unit square, assume the area shared by every two
rectangles (including equal indices) is at least $t$, where $0<t<1$. The area
of the intersection of the whole catalog is at least $t^2$. Four genuine planar
rectangles achieve this value with the same pairwise guarantee. The threshold is an
area, not a separate promise on horizontal and vertical lengths.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.7, two-secret question model, p. 163. Vadhan studies two-secret answer
compatibility. The sharp planar common-evidence floor for rectangular disagreements is derived
here. -/
theorem sharp (t : ℝ) (ht : 0 < t) (lt : t < 1) :
    let ok := fun {I : Type} (L H : I → Bool → ℝ) ↦
      (∀ i d,0≤L i d ∧ L i d≤H i d ∧ H i d≤1) ∧
      ∀ i j,t≤span L H i j false*span L H i j true
    let area := fun {I : Type} [Fintype I] [Nonempty I] (L H : I → Bool → ℝ) ↦
      let len := fun d ↦ max 0
        (univ.inf' univ_nonempty (fun i ↦ H i d)-univ.sup' univ_nonempty (fun i ↦ L i d))
      len false*len true
    (∀ {I : Type} [Fintype I] [Nonempty I] (L H : I → Bool → ℝ),ok L H → t^2≤area L H) ∧
      ∃ L H : Bool × Bool → Bool → ℝ,ok L H ∧ area L H=t^2 := by
  classical
  intro ok area; constructor
  · intro I _ _ L H good; obtain ⟨inside,pairs⟩ := good
    have bound i j d : 0≤span L H i j d ∧ span L H i j d≤1 := by
      obtain ⟨p,_,q⟩ := inside i d; dsimp only [span]; constructor <;> grind
    have side i j d : t≤span L H i j d := by
      have b := pairs i j; have x := bound i j false; have y := bound i j true
      cases d
      · nlinarith only [b,mul_nonneg x.1 (sub_nonneg.mpr y.2)]
      · nlinarith only [b,mul_nonneg y.1 (sub_nonneg.mpr x.2)]
    have all d : t≤max 0
        (univ.inf' univ_nonempty (fun i ↦ H i d)-univ.sup' univ_nonempty (fun i ↦ L i d)) := by
      obtain ⟨i,_,ei⟩ := exists_mem_eq_inf' (s := univ) univ_nonempty (fun i ↦ H i d)
      obtain ⟨j,_,ej⟩ := exists_mem_eq_sup' (s := univ) univ_nonempty (fun i ↦ L i d)
      have k := side i j d; dsimp only [span] at k; rw [ei,ej]; grind
    dsimp only [area]; rw [pow_two]
    exact mul_le_mul (all false) (all true) ht.le (ht.le.trans (all false))
  · let L := fun (i : Bool × Bool) d ↦ if i.1=d ∧ i.2=true then (1-t)/2 else 0
    let H := fun (i : Bool × Bool) d ↦ if i.1=d ∧ i.2=false then (1+t)/2 else 1
    have lo : 0<(1-t)/2 := by linarith
    have hi : (1+t)/2<1 := by linarith
    have ord : (1-t)/2<(1+t)/2 := by linarith
    have full : (1-(1-t)/2)=(1+t)/2 := by ring
    have cross : t≤((1+t)/2)*((1+t)/2) := by nlinarith only [sq_nonneg (1-t)]
    have dif : (1+t)/2-(1-t)/2=t := by ring
    have half : 0≤(1+t)/2 := by linarith
    have th : t≤(1+t)/2 := by linarith
    have good : ok L H := by
      constructor
      · rintro ⟨i,j⟩ d; cases i <;> cases j <;> cases d <;> simp [L,H] <;> constructor <;> linarith
      · rintro ⟨i,j⟩ ⟨k,l⟩; cases i <;> cases j <;> cases k <;> cases l <;>
          simp [span,L,H,min_eq_left hi.le,min_eq_right hi.le,max_eq_left lo.le,
            max_eq_right lo.le,dif,full,max_eq_right half,max_eq_right ht.le,th,cross]
    have inf (d : Bool) : univ.inf' univ_nonempty (fun i ↦ H i d)=(1+t)/2 := by
      apply le_antisymm
      · calc _ ≤ H (d,false) d := inf'_le (fun i ↦ H i d) (mem_univ (d,false))
             _ = _ := by simp [H]
      · apply le_inf'; intro i _; dsimp only [H]; split <;> linarith
    have sup (d : Bool) : univ.sup' univ_nonempty (fun i ↦ L i d)=(1-t)/2 := by
      apply le_antisymm
      · apply sup'_le; intro i _; dsimp only [L]; split <;> linarith
      · calc _ = L (d,true) d := by simp [L]
             _ ≤ _ := le_sup' (fun i ↦ L i d) (mem_univ (d,true))
    refine ⟨L,H,good,?_⟩; dsimp only [area]; rw [inf,inf,sup,sup]
    rw [show (1+t)/2-(1-t)/2=t by ring,max_eq_right ht.le,pow_two]

end MathlibExt.InformationTheory.RectangularSecretOverlapFloor
