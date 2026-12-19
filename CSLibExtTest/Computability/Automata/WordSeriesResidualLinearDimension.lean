/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.WordSeriesResidualLinearDimension
public meta import CSLibExt.Computability.Automata.WordSeriesResidualLinearDimension

open WordRank
example : ∀ w : List Bool,(run (fun _ : Bool => (LinearMap.id : Rat →ₗ[Rat] Rat)) w) 3=3 := by
  intro w; induction w <;> simp_all [run]
example : row (fun w : List Unit => w.length) [()] [(),()]=3 := rfl
private def zeroWord (_ : List Bool) := (0:Rat)
example : FiniteDimensional Rat (Submodule.span Rat (Set.range (row zeroWord))) ∧
    Module.finrank Rat (Submodule.span Rat (Set.range (row zeroWord)))≤0 := by
  apply (minimum (fun _ : List Bool => (0:Rat)) 0).1; exact ⟨0,fun _ => 0,0,by simp⟩
