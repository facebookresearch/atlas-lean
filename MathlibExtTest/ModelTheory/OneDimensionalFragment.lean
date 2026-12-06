/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.ModelTheory.Semantics
import MathlibExt.ModelTheory.OneDimensionalFragment

namespace OneDimensionalFragmentTest

open FirstOrder FirstOrder.Language.Formula

private inductive Rel : ℕ → Type
  | unary : Rel 1
  | binary : Rel 2

private abbrev L : Language := ⟨fun _ ↦ Empty, Rel⟩

private def xy : Fin 2 → ℕ := ![0, 1]
private def yx : Fin 2 → ℕ := ![1, 0]
private def xz : Fin 2 → ℕ := ![0, 2]
private abbrev binary : L.Relations 2 := Rel.binary
private abbrev unary : L.Relations 1 := Rel.unary

private def uniformMatrix : L.Formula ℕ := relationAtom binary xy ⊓ relationAtom binary yx
private def mixedMatrix : L.Formula ℕ := relationAtom binary xy ⊓ relationAtom binary xz

-- Support is a set, so reversing the arguments does not violate uniformity.
private theorem isUniform : IsOneDimensionalMatrix true {0, 1} uniformMatrix :=
  .conj (.atom binary xy (by unfold HasUniformSupport; decide))
    (.atom binary yx (by unfold HasUniformSupport; decide))

example : IsOneDimensional true (existsBlock {1} uniformMatrix) :=
  .block {1} {0, 1} isUniform (by decide)

-- Distinct binary supports are allowed in a general matrix, which can bind both nonzero names.
example : IsOneDimensional false (existsBlock {1, 2} mixedMatrix) :=
  .block {1, 2} ∅
    (.conj (.atom binary xy (by unfold HasUniformSupport; decide))
      (.atom binary xz (by unfold HasUniformSupport; decide))) (by decide)

example : ¬ ∃ s : Finset ℕ, HasUniformSupport true s xy ∧ HasUniformSupport true s xz := by
  rintro ⟨s, hxy, hxz⟩
  have h : Finset.univ.image xy = Finset.univ.image xz :=
    (hxy rfl (by decide)).trans (hxz rfl (by decide)).symm
  exact (by decide : Finset.univ.image xy ≠ Finset.univ.image xz) h

-- Binding just one of three occurring variables would leave two free.
example : ¬ (mixedMatrix.freeVarFinset \ ({1} : Finset ℕ)).card ≤ 1 := by decide

-- An admitted unary formula can occur in the matrix without sharing the binary atom's support.
example : IsOneDimensionalMatrix true {0, 1}
    (relationAtom unary (fun _ ↦ 2) ⊓ relationAtom binary xy) :=
  .conj (.fragment (.unary unary 2)) (.atom binary xy (by unfold HasUniformSupport; decide))

private instance : L.Structure Bool where
  funMap f := Empty.elim f
  RelMap r xs := by
    cases r with
    | unary => exact xs 0 = true
    | binary => exact xs 0 = xs 1

private def formulaAtZero : L.Formula ℕ := relationAtom unary (fun _ ↦ 0)

-- The existential can change the specified variable but not a different free name.
example : (existsBlock {0} formulaAtZero).Realize (fun _ ↦ false) := by
  rw [existsBlock, ite_eq_right (by decide), realize_iExs]
  refine ⟨fun _ ↦ true, ?_⟩
  rw [realize_relabel]
  rfl

example : ¬ (existsBlock {1} formulaAtZero).Realize (fun _ ↦ false) := by
  intro h
  rw [existsBlock, ite_eq_right (by decide), realize_iExs] at h
  obtain ⟨_, h⟩ := h
  rw [realize_relabel] at h
  exact Bool.noConfusion (show false = true from h)

end OneDimensionalFragmentTest
