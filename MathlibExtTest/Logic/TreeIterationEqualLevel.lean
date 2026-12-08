/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fintype.Basic
import MathlibExt.Logic.TreeIterationEqualLevel

/-! # Tests for definability of the clone predicate in weak tree iterations -/

namespace MathlibExtTest.Logic.TreeIterationEqualLevel

open MathlibExt.Logic.TreeIterationEqualLevelWanted
open TreeIteration

-- A word ending in a repeated letter is a clone.
private theorem clone_zero_one_one : Clone ([0, 1, 1] : List (Fin 2)) := ⟨[0], 1, rfl⟩

-- A word ending in two distinct letters is not a clone.
private theorem not_clone_one_zero : ¬Clone ([1, 0] : List (Fin 2)) := by
  rintro ⟨p, a, h⟩
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  subst hp
  simp only [List.nil_append] at h
  have ha : (1 : Fin 2) = a ∧ (0 : Fin 2) = a := by simpa using h
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  exact h10 (ha.1.trans ha.2.symm)

-- The word `[0, 1]` ends in `1`.
private theorem label_one_mid : BinaryLabel 1 [0, 1] :=
  ⟨[0], fun _ => 1, fun _ => rfl, fun _ => rfl⟩

-- The word `[0, 1, 1]` ends in `1`.
private theorem label_one_snoc : BinaryLabel 1 [0, 1, 1] :=
  ⟨[0, 1], fun _ => 1, fun _ => rfl, fun _ => rfl⟩

-- The binary alphabet names its elements.
private theorem namesElements_sig2 : NamesElements Sig2 Interp2 :=
  fun m => ⟨m, rfl, fun _ => Iff.rfl⟩

-- Forward direction of the `M₂` instance on a word ending in a repeated letter.
example : ∃ (m : Fin 2) (u : List (Fin 2)),
    BinaryLabel m u ∧ Child u [0, 1, 1] ∧ BinaryLabel m [0, 1, 1] :=
  ((clone_definable_of_namesElements.{0}).2 ([0, 1, 1] : List (Fin 2))).mp
    clone_zero_one_one

-- Backward direction: the label witnesses determine the clone.
example : Clone ([0, 1, 1] : List (Fin 2)) :=
  ((clone_definable_of_namesElements.{0}).2 ([0, 1, 1] : List (Fin 2))).mpr
    ⟨1, [0, 1], label_one_mid, ⟨1, rfl⟩, label_one_snoc⟩

-- Forward direction of the general statement at the binary alphabet.
example : ∃ (m : Fin 2) (u : List (Fin 2)) (i : Fin Sig2.k),
    Sig2.ar i = 1 ∧
    (∀ f : Fin (Sig2.ar i) → Fin 2, Interp2 i f ↔ ∀ j, f j = m) ∧
    LiftUnary Sig2 Interp2 i u ∧ Child u [0, 1, 1] ∧
      LiftUnary Sig2 Interp2 i [0, 1, 1] :=
  (clone_definable_of_namesElements.1 Sig2 (Fin 2) Interp2 namesElements_sig2
    ([0, 1, 1] : List (Fin 2))).mp clone_zero_one_one

-- Backward direction of the general statement at the binary alphabet.
example : Clone ([0, 1, 1] : List (Fin 2)) :=
  (clone_definable_of_namesElements.1 Sig2 (Fin 2) Interp2 namesElements_sig2
    ([0, 1, 1] : List (Fin 2))).mpr
    ⟨1, [0, 1], (1 : Fin 2), rfl, fun _ => Iff.rfl, label_one_mid, ⟨1, rfl⟩,
      label_one_snoc⟩

-- On a word with distinct final letters, no label witnesses exist.
example : ¬∃ (m : Fin 2) (u : List (Fin 2)),
    BinaryLabel m u ∧ Child u [1, 0] ∧ BinaryLabel m [1, 0] :=
  fun hex => not_clone_one_zero (((clone_definable_of_namesElements.{0}).2 _).mpr hex)

end MathlibExtTest.Logic.TreeIterationEqualLevel
