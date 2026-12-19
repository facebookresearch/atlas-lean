/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.DobrushinWithoutTransitiveSymmetry
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators ENNReal
open InformationTheory

/-- On `ZMod 2 × ZMod 3`, one channel `W` has its rows and its columns all permutations of a
common law with positive masses, its columns sum to one, and no entry-preserving pair of
permutations moves the input `(0,0)` to `(0,1)`, nor the output `(0,0)` to `(0,1)`. -/
example :
    let A := ZMod 2 × ZMod 3
    ∃ (p : PMF A) (W : A → PMF A),
      (∀ z, p z ≠ 0) ∧
      (∀ x, ∃ e : Equiv.Perm A, ∀ y, W x y = p (e y)) ∧
      (∀ y, ∃ e : Equiv.Perm A, ∀ x, W x y = p (e x)) ∧
      (∀ y, (∑ x, W x y) = 1) ∧
      (¬ ∃ f g : Equiv.Perm A, f (0, 0) = (0, 1) ∧ ∀ x y, W (f x) (g y) = W x y) ∧
      (¬ ∃ f g : Equiv.Perm A, g (0, 0) = (0, 1) ∧ ∀ x y, W (f x) (g y) = W x y) := by
  classical
  obtain ⟨p, W, _, hpos, hrow, hcol, hbreak⟩ :=
    dobrushin_without_transitive_symmetry (1 : ZMod 2) (1 : ZMod 3)
      (by decide) (by decide)
  refine ⟨p, W, hpos, hrow, hcol, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨e, he⟩ := hcol y
    calc
      (∑ x, W x y) = ∑ x, p (e x) := Finset.sum_congr rfl (fun x _ => he x)
      _ = ∑ x, p x := Equiv.sum_comp e _
      _ = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  · rintro ⟨f, g, hmove, hsym⟩
    exact (hbreak f g hsym).1 hmove
  · rintro ⟨f, g, hmove, hsym⟩
    exact (hbreak f g hsym).2 hmove
