/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.CoendpointFinalColorings
public meta import CSLibExt.Computability.Automata.CoendpointFinalColorings

open CoendColor
example {A Q : Type*} [Finite Q] (M : NFA A Q) (w : List A) (empty : M.eval w=∅) :
    IsEmpty {b : Q → Bool // Safe M b} := (colorings M).2 ⟨w,empty⟩

private def both : NFA Unit Bool := ⟨fun _ _ => Set.univ,Set.univ,∅⟩
example (b : Bool → Bool) (safe : Safe both b) : b false=b true := by
  have h := ((NFA.flip_finals_iff both {q | b q=true}).1 safe []).2
  have hf : false ∈ both.eval [] := by trivial
  have ht : true ∈ both.eval [] := by trivial
  rcases h with sub|dis
  · exact (sub hf).trans (sub ht).symm
  · have p := Set.disjoint_left.mp dis hf; have q := Set.disjoint_left.mp dis ht
    change ¬b false=true at p; change ¬b true=true at q; grind
