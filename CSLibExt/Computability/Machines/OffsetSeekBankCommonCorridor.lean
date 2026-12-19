/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Ordered tape seeks with separate launch and landing fees -/

@[expose] public section
namespace SeekGrid
open Finset

/-- **A tape seek measures absolute travel plus separate launch and landing fees.**
Coordinates are integral and may coincide. The additive fees are unrestricted.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes give
addressed tape cells. The two-bank bill is local. Defined here. -/
def bill {I J : Type*} (x : I → ℤ) (y : J → ℤ) (a : I → ℤ) (b : J → ℤ) i j :=
  a i+b j+(max (x i) (y j)-min (x i) (y j))

/-- **Four corner bills remove the two unknown fee lists.**
The first launch and first landing are the reference sites. The contrast has
units of twice a cell length and is recorded without integer division.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape addresses. The reference-corner readout is local. Defined here. -/
def contrast {I J : Type*} (Y : I → J → ℤ) (i₀ : I) (j₀ : J) i j :=
  Y i j₀+Y i₀ j-Y i₀ j₀-Y i j

/-- **A centered seek records precisely the common portion of two increasing prefixes.**
Consequently only coordinates clipped to the overlap of the launch and landing
banks are observable. In particular the far row and far column of centered
readings determine every interior reading, even when the banks are disjoint.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The notes supply
motion along an ordered tape. The border reconstruction is local. Proved here. -/
theorem corridor {I J : Type*} (x : I → ℤ) (y : J → ℤ) (a : I → ℤ) (b : J → ℤ)
    (i₀ i₁ : I) (j₀ j₁ : J) (xx : ∀ i, x i₀ ≤ x i ∧ x i ≤ x i₁)
    (yy : ∀ j, y j₀ ≤ y j ∧ y j ≤ y j₁) :
    let C := contrast (bill x y a b) i₀ j₀
    (∀ i j, C i j = 2*max 0 (min (x i) (y j)-max (x i₀) (y j₀))) ∧
      ∀ i j, C i j = min (C i j₁) (C i₁ j) := by
  intro C; have formula i j : C i j=2*max 0 (min (x i) (y j)-max (x i₀) (y j₀)) := by
    have h:=xx i; have k:=yy j; dsimp [C,contrast,bill]; omega
  refine ⟨formula,?_⟩; intro i j; simp only [formula]; have h:=xx i; have k:=yy j; omega

/-- **Partial centered seek reports are realizable exactly at their least monotone envelopes.**
Given finitely many reports, for each launch row collect the greatest observed half-contrast
whose launch is no later, and do the same for landing columns. Both envelopes must vanish
at the initial sites. Their minimum at each reported pair must be exactly its
stated half-contrast. These tests suffice for actual ordered integer addresses,
not only a completion of a matrix inequality. In the construction the envelopes
themselves are coordinates. Missing rows, zero travel and empty data are allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered tape addresses. The partial reconstruction test is local. Proved here. -/
theorem partialGrid {I J K : Type*} [LinearOrder I] [LinearOrder J] [Fintype K]
    (i₀ : I) (j₀ : J) (bottomI : ∀ i, i₀ ≤ i) (bottomJ : ∀ j, j₀ ≤ j)
    (row : K → I) (col : K → J) (v : K → Nat) :
    let X := fun i => univ.sup (fun k => if row k ≤ i then v k else 0)
    let Y := fun j => univ.sup (fun k => if col k ≤ j then v k else 0)
    (∃ x : I → ℤ, ∃ y : J → ℤ, ∃ a : I → ℤ, ∃ b : J → ℤ, Monotone x ∧ Monotone y ∧
      ∀ k, contrast (bill x y a b) i₀ j₀ (row k) (col k) = 2*(v k : ℤ)) ↔
      X i₀ = 0 ∧ Y j₀ = 0 ∧ ∀ k, min (X (row k)) (Y (col k)) = v k := by
  intro X Y
  have mx : Monotone X := by
    intro i j le; apply Finset.sup_le; intro k _; have h:=le_sup (f:=fun t =>
      if row t≤j then v t else 0) (mem_univ k); dsimp [X]; split_ifs at * <;> grind
  have my : Monotone Y := by
    intro i j le; apply Finset.sup_le; intro k _; have h:=le_sup (f:=fun t =>
      if col t≤j then v t else 0) (mem_univ k); dsimp [Y]; split_ifs at * <;> grind
  constructor
  · rintro ⟨x,y,a,b,hx,hy,read⟩
    let start:=max (x i₀) (y j₀)
    let A:=fun i => (max 0 (x i-start)).toNat; let B:=fun j => (max 0 (y j-start)).toNat
    have law k : v k=min (A (row k)) (B (col k)) := by
      have l:=hx (bottomI (row k)); have r:=hy (bottomJ (col k)); have eq:=read k
      dsimp [contrast,bill] at eq; dsimp [A,B,start]; omega
    have xa i : X i≤A i := by
      apply Finset.sup_le; intro k _; split_ifs with h
      · have key:=law k; have le:=hx h; dsimp [A] at *; omega
      · exact Nat.zero_le _
    have yb j : Y j≤B j := by
      apply Finset.sup_le; intro k _; split_ifs with h
      · have key:=law k; have le:=hy h; dsimp [B] at *; omega
      · exact Nat.zero_le _
    have ox:=xa i₀; have oy:=yb j₀; dsimp [A,B,start] at ox oy
    refine ⟨by omega,by omega,?_⟩; intro k
    have lower i : v i≤X (row i) := by
      simpa using (le_sup (f:=fun t => if row t≤row i then v t else 0) (mem_univ i))
    have lower' i : v i≤Y (col i) := by
      simpa using (le_sup (f:=fun t => if col t≤col i then v t else 0) (mem_univ i))
    have l:=lower k; have r:=lower' k; have a':=xa (row k); have b':=yb (col k); have :=law k; omega
  · rintro ⟨x0,y0,read⟩; refine ⟨fun i => X i,fun j => Y j,0,0,?_,?_,?_⟩
    · exact fun _ _ h => Int.ofNat_le.mpr (mx h)
    · exact fun _ _ h => Int.ofNat_le.mpr (my h)
    · intro k; dsimp [contrast,bill]; rw [x0,y0]; have :=read k; omega

end SeekGrid
