/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.ReusedStartStar
public meta import CSLibExt.Computability.Automata.ReusedStartStar

open ReuseStar
private def edge (p : Bool) (w : List Bool) (q : Bool) := p=false ∧ w=[q]
example : Path (reset edge (· = true) false) false [false] false :=
  Path.snoc Path.nil (Or.inl ⟨rfl,rfl⟩ : reset edge (· = true) false false [false] false)
private theorem hasOne {w : List Bool} {q} (h : Path edge false w q) (f : q=true) : true ∈ w := by
  induction h with
  | nil => contradiction
  | snoc _ h _ => obtain ⟨_,rfl⟩ := h; simp [f]
example : ¬∃ xs : List (List Bool), (∀ x ∈ xs, Path edge false x true) ∧ xs.flatten=[false] := by
  rintro ⟨xs,ok,e⟩; cases xs with
  | nil => contradiction
  | cons x xs =>
    have h := hasOne (ok x (by simp)) rfl
    have : true ∈ (x::xs).flatten := List.mem_append_left _ h
    simp [e] at this
