/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import MathlibExt.NumberTheory.WeightOrthogonal

open MetaMathlibExt

private def rows (i : Fin 2) (j : Fin 6) : ZMod 2 :=
  if i = 0 then (if j ∈ ({0, 1, 4} : Finset (Fin 6)) then 1 else 0)
  else if j ∈ ({1, 2, 5} : Finset (Fin 6)) then 1 else 0

-- The first four coordinates meet each row in exactly two of its three ones.
example :
    let w : Fin 6 → ZMod 2 := fun j => if j.val < 4 then 1 else 0
    (Finset.univ.filter fun j => w j = 1).card = 4 ∧ ∀ i, ∑ j, w j * rows i j = 0 := by
  decide

example : ∃ w : Fin 6 → ZMod 2, (Finset.univ.filter fun j => w j = 1).card = 4 ∧
    ∀ i, ∑ j, w j * rows i j = 0 :=
  exists_weight_orthogonal (a := 2) (m := 4) (by decide) (by decide) rows

-- With no constraint rows and `m = 2`, the first coordinate axis has dimension one and
-- avoids weight two. The only two-dimensional subspace is the whole space, which does not.
example : IsGreatest {d : ℕ | ∃ W : Submodule (ZMod 2) (Fin 2 → ZMod 2),
    Module.finrank (ZMod 2) W = d ∧
      ∀ v ∈ W, (Finset.univ.filter fun j => v j = 1).card ≠ 2} 1 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · let E : ZMod 2 →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
      LinearMap.single (ZMod 2) (fun _ : Fin 2 => ZMod 2) 0
    have hinj : Function.Injective E := by
      intro x y h
      simpa [E] using congrFun h 0
    refine ⟨LinearMap.range E, (LinearMap.finrank_range_of_inj hinj).trans
      (Module.finrank_self _), ?_⟩
    rintro _ ⟨x, rfl⟩
    change (Finset.univ.filter fun j => (Pi.single (0 : Fin 2) x : Fin 2 → ZMod 2) j = 1).card ≠ 2
    revert x
    decide
  · rintro d ⟨W, rfl, hav⟩
    show Module.finrank (ZMod 2) W ≤ 1
    have hd := W.finrank_le
    rw [Module.finrank_fin_fun] at hd
    by_contra! h
    have hd' : Module.finrank (ZMod 2) W = 2 := by omega
    have htop := Submodule.eq_top_of_finrank_eq
      (hd'.trans (Module.finrank_fin_fun (ZMod 2)).symm)
    exact hav (fun _ => 1) (htop ▸ Submodule.mem_top) (by decide)

example : IsGreatest {d : ℕ | ∃ W : Submodule (ZMod 2) (Fin 6 → ZMod 2),
    Module.finrank (ZMod 2) W = d ∧
      ∀ v ∈ W, (Finset.univ.filter fun j => v j = 1).card ≠ 4} 3 :=
  max_finrank_avoiding_weight (a := 2) (m := 4) (by decide) (by decide)
