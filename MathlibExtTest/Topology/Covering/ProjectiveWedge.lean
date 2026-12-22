/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.ProjectiveWedge
import Mathlib.Tactic

noncomputable section
open ProjectiveWedge Set Topology
namespace ProjectiveWedgeTest

-- The base is fixed throughout. A chosen point in its fibre specifies a marked cover.
example {E : Type*} [TopologicalSpace E] [ConnectedSpace E] {p : E → Base}
    (h : IsCoveringMap p) (e : p ⁻¹' {origin}) : ∃! c : Kind, Marked p e (subgroup c) :=
  classify_marked h e

example {E : Type*} [TopologicalSpace E] [ConnectedSpace E] {p : E → Base}
    (h : IsCoveringMap p) (n : ℕ) (hn : Nat.card (p ⁻¹' {origin}) = n) :
    ∃! c : Shape n, IsModel p (subgroup (code c)) := classify h n hn

-- The identity cover belongs to the unique one-sheet class.
example : IsModel (id : Base → Base) (subgroup (code (.first : Shape 1))) := by
  obtain ⟨c, hc, _⟩ := classify (p := id) (Homeomorph.refl Base).isCoveringMap 1 (by simp)
  cases c with
  | first => exact hc
  | second h => omega
  | cycle h => omega

example (n : ℕ) : Nat.card (Shape (2 * n + 1)) = 1 := by
  rw [class_count, ite_eq_right (by omega)]
example (n : ℕ) : Nat.card (Shape (2 * n + 2)) = 3 := by
  rw [class_count, ite_eq_left (by omega)]
example : Nat.card (Shape 0) = 3 := by
  rw [class_count, ite_eq_left (by decide)]

-- Two different end colours remain different over the identity, including in infinite degree.
example (n : ℕ) (h : 2 ∣ n) : ¬ IsModel (down (subgroup (code (.second h))))
    (subgroup (code (.first : Shape n))) := by rw [equivalent_iff]; intro e; cases e

example (c : Shape 0) (x : Base) : Infinite ((down (subgroup (code c))) ⁻¹' {x}) :=
  (infinite_iff c x).mpr rfl

-- Every six-step cycle closes; halfway around the six-cycle is not the initial junction.
example (i : ℤ) : junction (turns 3) i = junction (turns 3) (i + 6) := by
  rw [cycle_junctions]; exact ⟨1, by ring⟩

example (i : ℤ) : junction (turns 3) i ≠ junction (turns 3) (i + 3) := by
  rw [Ne, cycle_junctions]; omega

-- In degree four, offset one caps the pieces at -1 and 3, not the adjacent piece 0.
example : junction (mirrored 4 1) (-1) = junction (mirrored 4 1) 0 :=
  (folded_ends 4 1 (-1)).mpr (by decide)
example : junction (mirrored 4 1) 3 = junction (mirrored 4 1) 4 :=
  (folded_ends 4 1 3).mpr (by decide)
example : IsClosedEmbedding (piece (mirrored 4 1) 0) :=
  (piece_type _ _).1 (mt (folded_ends 4 1 0).mp (by decide))

-- An infinite ray has exactly one folded piece on the integer indexing line.
example (a i : ℤ) : junction (mirrored 0 (a : ZMod 0)) i =
    junction (mirrored 0 (a : ZMod 0)) (i + 1) ↔ i = -a := by
  refine (folded_ends 0 a i).trans ?_; change (0 : ℤ) ∣ i + a ↔ _; rw [zero_dvd_iff]; omega

example (m : ℕ) (i : ℤ) : IsClosedEmbedding (piece (turns m) i) :=
  (piece_type _ _).1 (cycle_no_ends m i)

example : SimplyConnectedSpace (Model (actionPair (DihedralGroup 0 ⧸ turns 0))) := trivial_model
example (H : Subgroup (DihedralGroup 0)) : IsCoveringMap (factor H) := factor_cover H

end ProjectiveWedgeTest
