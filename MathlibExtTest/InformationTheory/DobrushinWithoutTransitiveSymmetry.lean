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

example :
    let A := ZMod 2 × ZMod 3
    ∃ W : A → PMF A,
      (∀ y, (∑ x, W x y) = 1) ∧
      ¬ ∃ f g : Equiv.Perm A, f (0, 0) = (0, 1) ∧
        ∀ x y, W (f x) (g y) = W x y := by
  classical
  obtain ⟨p, W, _, _, _, hcol, hbreak⟩ :=
    dobrushin_without_transitive_symmetry (1 : ZMod 2) (1 : ZMod 3)
      (by decide) (by decide)
  refine ⟨W, ?_, ?_⟩
  · intro y
    obtain ⟨e, he⟩ := hcol y
    calc
      (∑ x, W x y) = ∑ x, p (e x) := Finset.sum_congr rfl (fun x _ => he x)
      _ = ∑ x, p x := Equiv.sum_comp e _
      _ = 1 := by simpa only [tsum_fintype] using p.tsum_coe
  · rintro ⟨f, g, hmove, hsym⟩
    exact (hbreak f g hsym).1 hmove
