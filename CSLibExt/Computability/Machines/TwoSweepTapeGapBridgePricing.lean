/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Pricing gap bridges in a two-sweep tape printer -/

@[expose] public section
namespace GapInk

/-- **A stroke starts when a head switches from inactive to active.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
a tape and a moving head. The stroke counter is local. Defined here. -/
def starts (prior : Bool) : List Bool → Nat
  | [] => 0 | x::xs => ((!prior) && x).toNat+starts x xs

/-- **A gap action records each cell's extra ink toll and the activity of both sweeps.**
The ink head is active on the two bordering wanted islands. The eraser is inactive
on them. Its run count inside the gap therefore starts from an inactive state. The
first ink stroke of the entire print job is paid once outside the gap contributions.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
local moves and writes. The two-sweep contribution is local. Defined here. -/
def bill (ink clear : Nat) (g : List (Nat × Bool × Bool)) :=
  ink*starts true ((g.map (fun z => z.2.1))++[true])+clear*starts false (g.map (fun z => z.2.2))+
    (g.map (fun z => if z.2.1 then z.1 else 0)).sum

/-- **A blank gap is either left untouched or completely bridged and erased in every optimum.**
There is at least one cell in the gap. The charges are per ink restart
and per eraser run; the latter is positive. Tolls on inked gap cells are nonnegative. Every inked
cell must be erased. The least gap contribution is the cheaper of an ink restart
and the eraser charge plus the sum of tolls. Ties allow both full masks, but no
partial bridge. Gaps are separated by required ink, so these contributions add.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
addressed writes. The gap-pricing and optimal-mask tests are local. Proved here. -/
theorem bridge (fees : List Nat) (nonempty : fees ≠ []) (A B : Nat) (pb : 0 < B) :
    let valid := fun (g : List (Nat × Bool × Bool)) => g.map Prod.fst=fees ∧
      ∀ z ∈ g,z.2.1=true → z.2.2=true
    let paint := fun (b : Bool) => fees.map (fun x => (x,b,b))
    let best := min A (B+fees.sum)
    IsLeast {n | ∃ g,valid g ∧ bill A B g=n} best ∧
      ∀ g,valid g → (bill A B g=best ↔
        (g=paint false ∧ A≤B+fees.sum) ∨ (g=paint true ∧ B+fees.sum≤A)) := by
  intro valid paint best
  have off (l : List Bool) : (starts false l=0 ↔ true ∉ l) := by
    induction l with
    | nil => simp [starts]
    | cons b l ih => cases b <;> simp [starts,ih]
  have rest (l : List Bool) : starts true (l++[true])=0 ↔ false ∉ l := by
    induction l with
    | nil => simp [starts]
    | cons b l ih => cases b <;> simp [starts,ih,off]
  have idle (b : Bool) (k : Nat) : starts b (List.replicate k b)=0 := by
    induction k with
    | zero => rfl
    | succ k ih => cases b <;> simp_all [List.replicate_succ,starts]
  have afterGap (b : Bool) (k : Nat) : starts b (List.replicate k b++[true])=(!b).toNat := by
    induction k with
    | zero => cases b <;> rfl
    | succ k ih => cases b <;> simp_all [List.replicate_succ,starts]
  have maps (b : Bool) : valid (paint b) ∧ bill A B (paint b)=(if b then B+fees.sum else A) := by
    obtain ⟨c,l,eq⟩ := List.exists_cons_of_ne_nil nonempty; subst fees
    constructor
    · simp [valid,paint,List.map_map,Function.comp_def]
    · cases b <;> simp [bill,paint,List.map_map,Function.comp_def,starts,afterGap,idle]
  have price (g : List (Nat × Bool × Bool)) (v : valid g) : best≤bill A B g ∧
      (bill A B g=best → (g=paint false ∧ A≤B+fees.sum) ∨ (g=paint true ∧ B+fees.sum≤A)) := by
    let i := g.map (fun z => z.2.1); let e := g.map (fun z => z.2.2)
    have uniformG b (u : ∀ z ∈ g,z.2.1=b) (v' : ∀ z ∈ g,z.2.2=b) : g=paint b := by
      dsimp only [paint]; rw [←v.1,List.map_map]
      refine (List.map_id g).symm.trans (List.map_congr_left ?_); intro z m
      exact Prod.ext rfl (Prod.ext (u z m) (v' z m))
    by_cases allInk : false ∉ i
    · have u (z) (m : z ∈ g) : z.2.1=true := by
        cases h : z.2.1; · exact (allInk (List.mem_map.mpr ⟨z,m,h⟩)).elim
        rfl
      have eq := uniformG true u (fun z m => v.2 z m (u z m))
      rw [eq,(maps true).2]
      exact ⟨min_le_right ..,fun h => Or.inr ⟨rfl,by dsimp [best] at h; omega⟩⟩
    · have restart : 1≤starts true (i++[true]) := by
        exact Nat.pos_of_ne_zero (fun z => allInk ((rest i).1 z))
      by_cases none : true ∉ e
      · have v' z (m : z ∈ g) : z.2.2=false := by
          cases h : z.2.2; · rfl
          exact (none (List.mem_map.mpr ⟨z,m,h⟩)).elim
        have u z (m : z ∈ g) : z.2.1=false := by
          cases h : z.2.1; · rfl
          have q := v.2 z m h; rw [v' z m] at q; contradiction
        have eq := uniformG false u v'
        rw [eq,(maps false).2]
        exact ⟨min_le_left ..,fun h => Or.inl ⟨rfl,by dsimp [best] at h; omega⟩⟩
      · have er : 1≤starts false e := by
          exact Nat.pos_of_ne_zero (fun z => none ((off e).1 z))
        have ink := Nat.mul_le_mul_left A restart; have clr := Nat.mul_le_mul_left B er
        change best≤A*starts true (i++[true])+B*starts false e+_ ∧ _
        have strict : best<bill A B g := by
          dsimp only [bill]; change best<A*starts true (i++[true])+B*starts false e+_
          have lim : best≤A := min_le_left ..; omega
        exact ⟨strict.le,fun h => (strict.ne h.symm).elim⟩
  refine ⟨⟨?_,?_⟩,?_⟩
  · by_cases h : A≤B+fees.sum
    · exact ⟨paint false,(maps false).1,by simpa [best,h] using (maps false).2⟩
    · exact ⟨paint true,(maps true).1,by simpa [best,le_of_not_ge h] using (maps true).2⟩
  · rintro n ⟨g,v,rfl⟩; exact (price g v).1
  · intro g v; refine ⟨(price g v).2,?_⟩; rintro (⟨rfl,h⟩|⟨rfl,h⟩) <;>
      simp [best,h,(maps _).2]

end GapInk
