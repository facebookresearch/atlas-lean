/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.BorderedDomino
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic

/-! # Tests for bordered domino systems

A one-tile system that allows everything has a solution on every rectangle. On a single cell,
which is a corner of the rectangle, a solution is a tile allowed on all four borders. The
horizontal relation is read from left to right and the vertical one from bottom to top, so a
solution need not stay one when it is mirrored. An empty border set allows no solution.
-/

namespace CSLibExtTest.Computability.Decidability.BorderedDomino

open Cslib.Decidability.BorderedDomino

/-- With one tile, every pair matching and every border allowing it, the constant assignment is a
solution on every rectangle. -/
example (w h : ℕ+) :
    IsSolution (fun _ _ : Unit => True) (fun _ _ => True) Set.univ Set.univ Set.univ Set.univ
      w h (fun _ => ()) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ => ⟨trivial, trivial⟩,
    fun _ => ⟨trivial, trivial⟩⟩

/-- On a `1 × 1` rectangle there are no adjacent pairs, and the only cell lies on all four
borders: an assignment is a solution exactly when its tile is allowed on each of them. -/
example {S : Type*} [Finite S] (H V : S → S → Prop) (R L U B : Set S)
    (τ : Fin 1 × Fin 1 → S) :
    IsSolution H V R L U B 1 1 τ ↔ τ (0, 0) ∈ R ∧ τ (0, 0) ∈ L ∧ τ (0, 0) ∈ U ∧ τ (0, 0) ∈ B := by
  constructor
  · rintro ⟨-, -, hLR, hBU⟩
    exact ⟨(hLR 0).2, (hLR 0).1, (hBU 0).2, (hBU 0).1⟩
  · rintro ⟨hR, hL, hU, hB⟩
    have only (k : Fin ((1 : ℕ+) : ℕ)) : k = 0 :=
      Fin.ext (by have := k.isLt; simp only [PNat.val_ofNat] at this; show (k : ℕ) = 0; omega)
    refine ⟨fun i _ hi => ?_, fun _ j hj => ?_, fun j => ?_, fun i => ?_⟩
    · simp only [PNat.val_ofNat] at hi; omega
    · simp only [PNat.val_ofNat] at hj; omega
    · rw [only j]
      exact ⟨hL, hR⟩
    · rw [only i]
      exact ⟨hB, hU⟩

/-- The left tile `false` and the right tile `true` of a `2 × 1` rectangle. -/
private def leftToRight (p : Fin ((2 : ℕ+) : ℕ) × Fin ((1 : ℕ+) : ℕ)) : Bool :=
  decide ((p.1 : ℕ) = 1)

/-- The only matching horizontal pair is `false` followed by `true`, with `false` allowed on the
left border and `true` on the right one. -/
example :
    IsSolution (fun a b : Bool => a = false ∧ b = true) (fun _ _ => True) {true} {false}
      Set.univ Set.univ 2 1 leftToRight := by
  refine ⟨fun i j hi => ?_, fun _ j hj => ?_, fun j => ⟨rfl, rfl⟩,
    fun _ => ⟨trivial, trivial⟩⟩
  · simp only [PNat.val_ofNat] at hi
    obtain rfl : i = 0 := Fin.ext (by show (i : ℕ) = 0; omega)
    exact ⟨rfl, rfl⟩
  · simp only [PNat.val_ofNat] at hj; omega

/-- Read from right to left, the same rectangle has the pair `true` then `false`, which does not
match: the mirrored assignment is no solution, even with every border allowing every tile. -/
example :
    ¬ IsSolution (fun a b : Bool => a = false ∧ b = true) (fun _ _ => True) Set.univ Set.univ
      Set.univ Set.univ 2 1 (fun p => leftToRight (Fin.rev p.1, p.2)) := by
  rintro ⟨hH, -⟩
  exact Bool.noConfusion (hH 0 0 (by decide)).1

/-- The bottom tile `false` and the top tile `true` of a `1 × 2` rectangle. -/
private def bottomToTop (p : Fin ((1 : ℕ+) : ℕ) × Fin ((2 : ℕ+) : ℕ)) : Bool :=
  decide ((p.2 : ℕ) = 1)

/-- The only matching vertical pair is `false` below `true`, with `false` allowed on the bottom
border and `true` on the top one; turned upside down, the assignment is no solution. -/
example :
    IsSolution (fun _ _ => True) (fun a b : Bool => a = false ∧ b = true) Set.univ Set.univ
        {true} {false} 1 2 bottomToTop ∧
      ¬ IsSolution (fun _ _ => True) (fun a b : Bool => a = false ∧ b = true) Set.univ
        Set.univ Set.univ Set.univ 1 2 (fun p => bottomToTop (p.1, Fin.rev p.2)) := by
  refine ⟨⟨fun _ _ hi => ?_, fun i j hj => ?_,
    fun _ => ⟨trivial, trivial⟩, fun i => ⟨rfl, rfl⟩⟩, ?_⟩
  · simp only [PNat.val_ofNat] at hi; omega
  · simp only [PNat.val_ofNat] at hj
    obtain rfl : j = 0 := Fin.ext (by show (j : ℕ) = 0; omega)
    exact ⟨rfl, rfl⟩
  · rintro ⟨-, hV, -⟩
    exact Bool.noConfusion (hV 0 0 (by decide)).1

/-- A system whose left border allows no tile has no solution on any rectangle. -/
example {S : Type*} [Finite S] (H V : S → S → Prop) (R U B : Set S) (w h : ℕ+)
    (τ : Fin w × Fin h → S) : ¬ IsSolution H V R ∅ U B w h τ :=
  fun hτ => (hτ.2.2.1 ⟨0, h.pos⟩).1

end CSLibExtTest.Computability.Decidability.BorderedDomino
