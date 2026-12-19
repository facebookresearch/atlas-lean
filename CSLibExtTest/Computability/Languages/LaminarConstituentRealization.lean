/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.LaminarConstituentRealization
public meta import CSLibExt.Computability.Languages.LaminarConstituentRealization

open SpanParse Parse
#guard spans (fork (tip 0) (fork (tip 1) (tip 2))) == {(0,3),(0,1),(1,3),(1,2),(2,3)}
example : ¬ Fits (1,4) (3,5) := by simp [Fits]
example : ¬∃ t : Parse 0 5,({(1,4),(3,5)} : Finset (Nat × Nat)) ⊆ spans t := by
  intro h; have p := ((realize 0 5 (by decide) _).1 h).2
  have bad := p (1,4) (by decide) (3,5) (by decide); simp [Fits] at bad
