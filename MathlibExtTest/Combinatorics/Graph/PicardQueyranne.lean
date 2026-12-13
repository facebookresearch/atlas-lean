/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.PicardQueyranne
import Mathlib.Data.Fin.VecNotation

open MathlibExt.Combinatorics.Graph.PicardQueyranne Finset
namespace PicardQueyranneTest

-- A unit flows along 0→3→2→1→7. Arc 2→1 has spare capacity. The resulting
-- free classes are {1,2}, {3}, {4}, with the first implying both others.
private abbrev V := Fin 8
private def route (x y : V) :=
  decide ((x, y) ∈ ({(0, 3), (3, 2), (2, 1), (1, 7)} : Finset (V × V)))
private def flow (x y : V) : ℕ := if route x y then 1 else 0
private def cap (x y : V) : ℕ := flow x y +
  if (x, y) ∈ ({(0, 5), (6, 7), (2, 1), (2, 4)} : Finset (V × V)) then 1 else 0
private abbrev r (x y : V) := flag cap flow x y = true
private theorem ok : checkFlow cap flow 0 7 = true := by decide +kernel
private def family : Finset (Finset V) :=
  {{0, 5}, {0, 3, 5}, {0, 4, 5}, {0, 3, 4, 5}, {0, 1, 2, 3, 4, 5}}
example : freeBlocks r 0 7 = {{1, 2}, {3}, {4}} ∧ candidates r 0 7 = family := by decide +kernel
example (S : Finset V) : Minimum (fun x y => (cap x y : ℝ)) 0 7 S ↔ S ∈ family := by
  rw [← checked_cuts cap flow 0 7 (by decide) ok]
  rw [show candidates r 0 7 = family by decide +kernel]
example : Nat.card {S : Finset V // Minimum (fun x y => (cap x y : ℝ)) 0 7 S} = 5 := by
  let e := Equiv.subtypeEquivRight (fun S => checked_cuts cap flow 0 7 (by decide) ok S)
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]; decide +kernel
-- 2→3 has no forward capacity: its implication is present solely because 3→2 carries flow.
example : cap 2 3 = 0 ∧ r 2 3 ∧ complete? r 0 7 {2} {3} = none := by decide +kernel
example : complete? r 0 7 {3} {4} = some {0, 3, 5} ∧
    complete? r 0 7 {1} ∅ = some {0, 1, 2, 3, 4, 5} := by decide +kernel
example : complete? r 0 7 {6} ∅ = none ∧ complete? r 0 7 ∅ {5} = none := by decide +kernel
example : checkFlow cap (fun _ _ => 0) 0 7 = false := by decide +kernel
-- Validating only the absence of a path would incorrectly accept an overcapacity flow.
example : checkFlow cap (fun x y => 2 * flow x y) 0 7 = false := by decide +kernel

-- Two maximum flows route differently on a diamond; the spare forward arc out of
-- the source changes, but both representations return the same labeled cuts.
private abbrev W := Fin 6
private def dcap (x y : W) : ℕ :=
  if (x, y) ∈ ({(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)} : Finset (W × W)) then 1 else 0
private def through (z x y : W) : ℕ :=
  if (x, y) ∈ ({(0, z), (z, 3), (3, 4)} : Finset (W × W)) then 1 else 0
example : checkFlow dcap (through 1) 0 4 = true ∧ checkFlow dcap (through 2) 0 4 = true ∧
    flag dcap (through 1) 0 1 ≠ flag dcap (through 2) 0 1 := by decide +kernel
example (i : W) (h : i = 1 ∨ i = 2) : candidates (fun x y => flag dcap (through i) x y = true) 0 4 =
    {{0, 1, 2, 3}, {0, 1, 2, 3, 5}} := by rcases h with rfl | rfl <;> decide +kernel

-- Arc IDs: distinct parallel arcs from 0 to 1, an antiparallel arc, a positive
-- loop, and a zero-capacity direct arc. The two different parallel splits both work.
private def src : Fin 6 → Fin 3 := ![0, 0, 1, 1, 1, 0]
private def dst : Fin 6 → Fin 3 := ![1, 1, 2, 0, 1, 2]
private def u : Fin 6 → ℕ := ![1, 2, 2, 1, 3, 0]
private def g : Fin 6 → ℕ := ![1, 1, 2, 0, 3, 0]
private def g' : Fin 6 → ℕ := ![0, 2, 2, 0, 3, 0]
example : checkArcFlow src dst 0 2 u g = true ∧ checkArcFlow src dst 0 2 u g' = true := by
  decide +kernel
example : candidates (fun x y => arcFlag src dst u g x y = true) 0 2 = {{0, 1}} := by decide +kernel
example : ArcMinimum src dst (fun e => (u e : ℝ)) 0 2 {0, 1} :=
  (checked_arc_cuts src dst 0 2 u g (by decide) (by decide +kernel) _).mp (by decide +kernel)
example : checkArcFlow src dst 0 2 u (fun e => if e = 2 then 1 else g e) = false := by
  decide +kernel

-- The zero flow on this network leaves a residual path from 0 to 7. The closure
-- query then has no answer even with no pins, although the network has five minimum cuts.
example : let z := fun x y : V => flag cap (fun _ _ => 0) x y = true
    candidates z 0 7 = ∅ ∧ complete? z 0 7 ∅ ∅ = none ∧ family.card = 5 := by decide +kernel

-- Keep the implication test on flexible vertices. Every minimum side containing
-- vertex 4 contains the source, although 4 cannot reach the source residually.
example : (∀ S ∈ family, (4 : V) ∈ S → 0 ∈ S) ∧ (0 : V) ∉ flood r {4} 8 := by decide +kernel

end PicardQueyranneTest
