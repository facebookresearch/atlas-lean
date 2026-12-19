/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.ContextFree.LengthRays
public meta import CSLibExt.Computability.Languages.ContextFree.LengthRays

open LengthRays
example {L : Language Bool} (h : L.IsContextFree) :
    ∃ p > 0, ∀ w ∈ L, p ≤ w.length → ∃ v ∈ L, w.length < v.length ∧ v.length ≤ w.length+p := by
  obtain ⟨p,hp,ok⟩ := windows h
  exact ⟨p,hp,fun w hw hl => ok w hw hl w.length (Nat.le_refl _)⟩
example {L : Language Bool} (h : L.IsContextFree) :
    ∃ p > 0, ∀ w ∈ L, p ≤ w.length → ∃ v ∈ L, w.length+100 < v.length := by
  obtain ⟨p,hp,ok⟩ := windows h; refine ⟨p,hp,?_⟩; intro w hw hl
  obtain ⟨v,hv,lt,_⟩ := ok w hw hl (w.length+100) (by omega); exact ⟨v,hv,lt⟩
